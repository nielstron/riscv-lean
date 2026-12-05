"""Boot the riscv64 guest with the cases JSON (stdin) and print its results (stdout).

The guest root is /guest plus the cases; it is packed as an initramfs and booted under
qemu-system-riscv64 (machine `virt`, OpenSBI). The guest's init runs `run.py --native` and prints
its stderr and stdout base64-encoded between `@@@` markers on the serial console.
"""
import base64, os, subprocess, sys


def main():
    cases = sys.stdin.buffer.read()
    t = f'/tmp/vm{os.getpid()}'
    root = os.path.join(t, 'root')
    os.makedirs(t)
    subprocess.run(['cp', '-a', '/guest', root], check=True)
    if True:
        with open(os.path.join(root, 'cases.json'), 'wb') as f:
            f.write(cases)
        initrd = os.path.join(t, 'initrd')
        subprocess.run(f'cd {root} && find . | cpio -o -H newc -R 0:0 --quiet | gzip -1 > {initrd}',
                       shell=True, check=True)
        cmd = ['qemu-system-riscv64', '-machine', 'virt', '-m', '2G', '-smp', '4', '-nographic',
               '-no-reboot', '-bios', 'default', '-kernel', '/vmlinux', '-initrd', initrd,
               '-append', 'console=ttyS0 quiet loglevel=0 rdinit=/init']
        p = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=3600)
    subprocess.run(['rm', '-rf', t], check=True)
    lines = p.stdout.decode('latin-1').replace('\r', '').split('\n')
    sec, parts, status = None, {'err': [], 'out': []}, None
    for l in lines:
        if l.startswith('@@@ status'):
            status = l.split()[2]
        elif l.startswith('@@@ '):
            sec = l[4:].strip()
        elif sec in parts:
            parts[sec].append(l.strip())
    if status is None:
        sys.stderr.write(p.stdout.decode('latin-1')[-4000:] + p.stderr.decode('latin-1')[-2000:])
        raise SystemExit('the guest did not report a result')
    sys.stderr.write(base64.b64decode(''.join(parts['err'])).decode())
    if status != '0':
        raise SystemExit(f'run.py failed in the guest (status {status})')
    sys.stdout.buffer.write(base64.b64decode(''.join(parts['out'])))


main()
