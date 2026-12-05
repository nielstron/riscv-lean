"""Run the test cases of `envdiff cases` on Linux and print their observations as JSON.

Input (stdin): the cases JSON. Output (stdout): one result per case, in the format `envdiff check`
reads. For each case: wrap the machine code in a static riscv64 ELF (one PT_LOAD, R+X, at the
case's base address, entry at its start), build the initial tree in a fresh directory of a tmpfs,
run the program there under qemu-riscv64 as uid/gid 1000 with umask 022, the case's argv, an
empty environment and the case's stdin on a pipe, then record the tree, stdout, stderr and the exit status. Paths, names and contents are hex.

stdin is written in pieces of 1 to 16 bytes with pauses of up to 2 ms between them (the sizes
and pauses drawn from a generator seeded with the case name), so that the program's reads see
partial data, as the model's stream reads allow.

With `--native` (inside a riscv64 Linux, see `scripts/linuxvm`) the program runs directly on the
kernel instead of under qemu-riscv64.
"""
import hashlib, json, os, platform, random, stat, struct, subprocess, sys, threading, time

UID = GID = 1000
SANDBOX = '/sandbox'
QEMU = '/usr/bin/qemu-riscv64'
NATIVE = '--native' in sys.argv[1:]


def elf(code: bytes, base: int) -> bytes:
    off = 0x1000
    ehdr = struct.pack('<16sHHIQQQIHHHHHH', b'\x7fELF\x02\x01\x01' + bytes(9), 2, 243, 1,
                       base, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    phdr = struct.pack('<IIQQQQQQ', 1, 5, off, base, base, len(code), len(code), 0x1000)
    return (ehdr + phdr).ljust(off, b'\0') + code


def name(p):
    return [bytes.fromhex(n) for n in p]


def build(root, tree, links):
    linked = {tuple(p) for g in links for p in g[1:]}
    dirs = []
    for e in sorted(tree, key=lambda e: len(e['path'])):
        full = os.path.join(root, *[n.decode() for n in name(e['path'])])
        if e['kind'] == 'dir':
            if e['path']:
                os.mkdir(full)
            dirs.append((full, e['perm']))
        elif e['kind'] == 'file':
            if tuple(e['path']) in linked:
                continue
            with open(full, 'wb') as f:
                f.write(bytes.fromhex(e['data']))
            os.chmod(full, e['perm'])
        else:
            os.symlink(bytes.fromhex(e['target']), full.encode())
        os.lchown(full, UID, GID)
    for g in links:
        first = os.path.join(root, *[n.decode() for n in name(g[0])])
        for p in g[1:]:
            os.link(first, os.path.join(root, *[n.decode() for n in name(p)]))
    for full, perm in reversed(dirs):  # deepest first, so read-only parents come last
        os.chmod(full, perm)


def dump(root):
    entries, inodes = [], {}

    def walk(full, path):
        st = os.lstat(full)
        hexpath = [n.hex() for n in path]
        if stat.S_ISDIR(st.st_mode):
            entries.append({'path': hexpath, 'kind': 'dir', 'perm': stat.S_IMODE(st.st_mode)})
            for n in sorted(os.listdir(full.encode())):
                walk(os.path.join(full.encode(), n).decode(), path + [n])
        elif stat.S_ISREG(st.st_mode):
            with open(full, 'rb') as f:
                data = f.read()
            entries.append({'path': hexpath, 'kind': 'file', 'perm': stat.S_IMODE(st.st_mode),
                            'data': data.hex()})
            inodes.setdefault(st.st_ino, []).append(hexpath)
        elif stat.S_ISLNK(st.st_mode):
            entries.append({'path': hexpath, 'kind': 'symlink',
                            'target': os.readlink(full.encode()).hex()})
        else:
            raise SystemExit(f'{full}: unexpected file type {st.st_mode:o}')

    walk(root, [])
    return entries, [g for g in inodes.values() if len(g) > 1]


def drop():
    os.setgroups([])
    os.setgid(GID)
    os.setuid(UID)
    os.umask(0o022)


def run_piecewise(cmd, exe, cwd, data, seed):
    """Run `cmd` with `data` written to its stdin in small pieces with short pauses."""
    rng = random.Random(hashlib.sha256(seed.encode()).digest())
    p = subprocess.Popen(cmd, executable=exe, cwd=cwd, env={}, stdin=subprocess.PIPE,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=drop)
    out = {}

    def read(name, f):
        out[name] = f.read()

    def write():
        try:
            i = 0
            while i < len(data):
                n = rng.randint(1, 16)
                p.stdin.write(data[i:i + n]); p.stdin.flush()
                i += n
                time.sleep(rng.random() * 0.002)
        except BrokenPipeError:
            pass  # the program exited without reading everything
        finally:
            try:
                p.stdin.close()
            except BrokenPipeError:
                pass

    threads = [threading.Thread(target=read, args=('out', p.stdout)),
               threading.Thread(target=read, args=('err', p.stderr)),
               threading.Thread(target=write)]
    for t in threads:
        t.start()
    p.wait(timeout=300)
    for t in threads:
        t.join()
    return subprocess.CompletedProcess(cmd, p.returncode, out['out'], out['err'])


def run(case):
    prog = f'/progs/{case["name"]}'
    with open(prog, 'wb') as f:
        if 'elf' in case:
            f.write(bytes.fromhex(case['elf']))
        else:
            f.write(elf(bytes.fromhex(case['code']), case['base']))
    os.chmod(prog, 0o755)
    root = os.path.join(SANDBOX, case['name'])
    os.mkdir(root)
    os.chown(root, UID, GID)
    build(root, case['tree'], case['links'])
    argv = [bytes.fromhex(a) for a in case['argv']]
    if NATIVE:
        # `executable` is the program; the first argument is its argv[0]
        cmd, exe = (argv if argv else [prog.encode()]), prog
    else:
        # qemu -0 sets the guest's argv[0]; the environment is empty, as in the model
        cmd, exe = [QEMU] + (['-0', argv[0]] if argv else []) + [prog] + argv[1:], None
    p = run_piecewise(cmd, exe, root, bytes.fromhex(case['stdin']), case['name'])
    err, notes = p.stderr, []
    if p.returncode < 0:
        fin = {'signal': -p.returncode}
        # qemu reports a fatal guest signal on its own stderr; that line is not the program's
        lines = err.split(b'\n')
        kept = [l for l in lines if not l.startswith(b'qemu: uncaught target signal')]
        if len(kept) != len(lines):
            notes.append('removed qemu signal message from stderr')
        err = b'\n'.join(kept)
    else:
        fin = {'exit': p.returncode}
    entries, links = dump(root)
    return {'name': case['name'], 'tree': entries, 'links': links, 'out': p.stdout.hex(),
            'err': err.hex(), 'fin': fin, 'notes': notes}


def main():
    os.makedirs('/progs', exist_ok=True)
    cases = json.load(sys.stdin)
    if NATIVE:
        runner = f'native {platform.machine()}'
    else:
        runner = subprocess.run([QEMU, '--version'], capture_output=True, text=True).stdout.split('\n')[0]
    fstype = [l.split()[2] for l in open('/proc/mounts') if l.split()[1] == SANDBOX]
    print(f'# {runner}; kernel {platform.release()}; {SANDBOX} is {fstype}', file=sys.stderr)
    json.dump([run(c) for c in cases], sys.stdout, indent=1)


main()
