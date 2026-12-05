# The whole-program behavior model: status

Status on 2026-12-05. This file records three things:

1. what each part of the model is written from;
2. what is proved about it;
3. what it does not yet capture.

The model is `RISCV/User` (the hart) plus `RISCV/User/Env` (the environment: system calls, file
system, streams, memory, loader). A run is `runImage P wi c n` (`Env/Run.lean`):

- the ELF image `P` runs on the input `wi`: the initial tree, stdin and argv;
- the OS's choices are resolved by `c`;
- the run has `n` steps of fuel.

`Observe` projects the final world to an `Observation`: the file tree with contents, permissions,
hard-link sharing and symlink targets, plus stdout, stderr and how the run ended.

`Obligation B B'` says: on every input where every run of `B` terminates, every run of `B'`
terminates too, and every observation of `B'` is one of `B`'s.

## 1. What each part is written from

| Part | Files | Written from | Checked by |
|---|---|---|---|
| Instructions: RV64I, M, Zba, Zbb, Zbs, Zbkb | `RISCV/User/Exec.lean` (reuses `RISCV/Instructions.lean`) | the Sail RISC-V model | **proved equal to Sail**, per instruction |
| Instructions: A, F, D, C, Zicond, the three FP CSRs | `RISCV/User/*`, `SoftFloat/` | the unprivileged spec (20240411); `SoftFloat` follows Berkeley SoftFloat | tested against Spike and TestFloat; **not proved equal to Sail** |
| File system | `Env/Sibyl/*.lean` | a hand translation of SibylFS (Lem, commit 30675bc), Linux mode. Every definition carries a `-- SibylFS FILE:LINE` reference; `docs/PORT_MAP.md` lists them all: 498 definitions, 485 with a Lem line, 13 glue | the original SibylFS checker, built from source, against the port on all 21,093 scripts of the SibylFS suite in all four modes: same states after every step and same allowed results at every return, 0 differences. Real-Linux traces: 21,092 of 21,092 agree |
| SibylFS against today's Linux | `Env/Exclusions.lean` (E1–E7) | the suite run on Linux 6.12 (tmpfs and ext4) and checked by the original checker; every rejected trace was classified | one C test per exclusion (`Test/c/excl_*.c`), each run on Linux |
| System-call ABI: numbers, flag bits, errno values, `struct stat` and `dirent64` layout | `Env/LinuxAbi.lean` (generated), `Env/Abi.lean` | the UAPI headers of Linux 6.12.117, compiled by `scripts/abi/gen_abi.py`; nothing typed by hand | `LinuxAbiCheck.lean` (SibylFS's open flags equal the headers'); the Linux comparison (section 3) |
| `*at` calls bridged to SibylFS's path calls | `Env/Syscall.lean` (`fsCmd`, `atPath`) | the asm-generic syscall table; `AT_FDCWD` only | Linux comparison |
| stdin, stdout, stderr | `Env/Syscall.lean` | `pipe(7)`, `read(2)`, `write(2)` | `stream_read_any`; stdin fed to Linux in random pieces |
| `brk`, `mmap`, `munmap` | `Env/Syscall.lean` | `brk(2)`, `mmap(2)`; placement is ours (D6, D7 below) | `heap`, `unmapped` cases |
| `exit`, `getpid`, `gettid`, `set_tid_address`, `ioctl(TIOCGWINSZ)`, `fcntl` | `Env/Syscall.lean` | man pages; `fs/fcntl.c`, `kernel/pid.c` | Linux comparison (musl start-up and stdio use them) |
| Path length (`PATH_MAX`, `NAME_MAX`) | `Env/Abi.lean`, `Env/Exclusions.lean` | `fs/namei.c` (`getname_flags`) | `longpath.c`, `excl_longname.c` |
| Confinement (no escape from the starting directory) | `Env/Confine.lean` | ours (D1) | `escape` case |
| Loader: ELF segments, initial stack, auxv | `Env/Elf.lean`, `Env/Run.lean` | the ELF spec, `fs/binfmt_elf.c` | every C test program (musl static) runs the same on Linux and in the model |
| Run, `Observe`, `Obligation`, choices | `Env/Run.lean`, `Env/Choice.lean`, `Env/Basic.lean` | our definitions | soundness and completeness lemmas (section 2) |

### Decisions of our own

These are the places where neither SibylFS nor the headers nor the man pages say what to do.

| # | Decision | Kind |
|---|---|---|
| D1 | Paths are relative to the starting directory. Absolute paths, `..` above it, and dirfds other than `AT_FDCWD` end the run as `unsupported`. | narrows scope |
| D2 | One non-root user owns the initial tree; `umask 022`. | narrows scope |
| D3 | stdin is a pipe. Seeking, `fstat` or `pread` on it, writing to fd 0, and reading fds 1 and 2 are `unsupported`. | narrows scope |
| D4 | A write to stdout or stderr writes everything. | Linux's behavior when no signal arrives |
| D5 | Regular-file reads and writes are full. | SibylFS's own (`os_determinise`) |
| D6 | `brk` grows by at most 1 GiB; shrinking it is `unsupported`. | **invented**: Linux grows it until the next mapping |
| D7 | Anonymous `mmap`s are placed upward from `brkBase + 1 GiB`. | **invented**: Linux places them top-down |
| D8 | The process id is any positive number, chosen once. | superset of Linux |
| D9 | A memory access outside the mapped regions ends the run as `wildAccess`, not `SIGSEGV`. | narrows scope |
| D10 | No signals, time, randomness or `uname`; any call not listed is `unsupported`. | narrows scope |
| D11 | Exclusions E1–E7 end the run as `unsupported`. | narrows scope |
| D12 | A path with no NUL in its first `PATH_MAX` bytes fails with `ENAMETOOLONG`. | from `fs/namei.c` |

Only D6 and D7 choose a behavior Linux does not have. Both concern addresses, which never reach the
`Observation`.

## 2. What is proved

Every theorem below depends only on `propext`, `Quot.sound` and `Classical.choice`.

**The model resolves exactly what SibylFS allows** (`Env/Choice.lean`):

- `pick_sound` and `pick_complete`, `sibyl_sound` and `sibyl_complete`: a choice picks an allowed
  outcome, and every allowed outcome is picked by some choice.
- `outcomes_choice_independent` and `obligation_of_fixed`: if `B` does not depend on the choices,
  the obligation reduces to "every run of `B'` gives `B`'s one observation".

**Runs** (`Env/Lemmas.lean`, `Env/Steps.lean`, `Env/Memory.lean`, `Env/Frame.lean`):

- `runIO_mono`, `runIO_done_unique`, `observe_unique`: fuel only bounds a run.
- Step lemmas for `ecall`, `read`, `write` and loads and stores, used by the `env_step` tactic
  (`Env/Sym.lean`).

**System calls and the file system** (`Env/Files.lean`, `Env/Steps.lean`, `Env/Readdir.lean`,
`Env/Paths.lean`, `Env/PortLemmas.lean`):

| Lemma | Content |
|---|---|
| `write_coalesce` | two consecutive writes to one fd equal one write of the concatenation (stdout, stderr, a regular file, including `O_APPEND`) |
| `writev_as_writes` | `writev` equals the loop of writes |
| `read_rechunk` | two reads of a regular file into adjacent buffers equal one read |
| `stream_read_any` | every stdin read length from 1 to `min(count, available)` is reachable |
| `getdents_any_order` | every order of a directory listing is reachable (so `B'` may sort) |
| `rr_*`, `process_path_*` | path-resolution facts: plain names, empty components, `.`, `..`, files, directories |

**Example programs** (`Env/Example.lean`, `Env/ExampleMem.lean`, `Env/ExampleCat.lean`): obligations
proved for every input and every choice sequence.

- **`hi\n` printers:** one `write` versus two `write`s, and a version that copies the bytes through
  the stack first.
- **`cat`:** byte-at-a-time versus 64-byte reads, in both directions. This proof follows a loop with
  an invariant.

All of these are hand-written assembly of 10 to 20 instructions.

## 3. Evidence against Linux

`scripts/linuxdiff/` runs each program under `qemu-riscv64` 10.0.13 on Linux 6.12, on tmpfs and on
ext4. stdin is written in random pieces. The model must then:

- **match the result:** reach the same stdout, stderr, exit status and file tree under some
  resolution of its choices;
- **match the calls:** make the same system calls Linux made, with the same results, in the same
  order (the replay of `qemu -strace`).

Results:

- 39 cases compared on each file system: 19 written by hand and 20 random trees with random
  operations (`Test/EnvRandom.lean`). 0 failures.
- 9 more cases end as `unsupported` or `wildAccess` by design. They test the exclusions and
  confinement.
- `scripts/linuxvm/` runs the same check on a riscv64 kernel booted under `qemu-system-riscv64`:
  19 compared, 0 failed.
- A tamper test changed one recorded errno, and separately one recorded file descriptor. The
  replay reported each at that call.

## 4. Use in the benchmark

The benchmark (`Benchmark/`, see its README) poses whole-program tasks with this model:

- **Obligation:** `Obligation baseline submission`, where the two programs are written into the
  obligation file.
- **Checks:** the kernel checks the proof. Then a guard runs both programs on Linux and replays
  each run in the model (`envdiff check-file`), and gem5 times them.

Results on 2026-12-05:

- **`task0002`: `cksum` from sbase** (a real C program, musl, `gcc -O3`).
  - The model runs it and covers its Linux runs: stdin, files, missing files, an unreadable file,
    a directory argument, a bad option.
  - The `B' = B` submission is accepted.
  - An optimized version (CRC eight bytes at a time) passes the guard, but has no proof.
  - A wrong version is caught by the guard on a public input.
- **`task0003`: `cat`** (freestanding). The buffered version is accepted with a full proof.

## 5. What is still missing

### In what the model covers

- **Processes and concurrency:** `fork`, `clone`, `execve`, threads, futexes and signals. A run
  that needs any of them ends as `unsupported`.
- **Unmodeled calls:** `pipe`, sockets, file-backed `mmap`, `mremap`, locks, `chown`, `mknod`,
  `statx`, extended attributes, `getrandom`, clocks and `uname`.
- **Paths:** absolute paths (would need a chroot on the Linux side) and real dirfds (resolution
  relative to an open directory is not in SibylFS; it would be our own code).
- **Addresses (D6, D7):** `brk` and `mmap` placement are invented. Making them Linux's would change
  every proof that touches the heap.
- **Bad addresses (D9):** `wildAccess` instead of `SIGSEGV`. A program that relies on a fault
  cannot be expressed.
- **Atomics:** misaligned atomics end the run, as they do in the hart model. Whether qemu gives
  `SIGBUS` was not confirmed.

### In the evidence

- A, F, D and C are tested, not proved equal to Sail.
- The SibylFS port is checked mechanically against the original, but no human has reviewed it
  against the Lem source line by line.
- The Linux comparison does not see buffer contents that never reach the output, since qemu prints
  them as addresses. Address results (`brk`, `mmap`) are not compared.
- Directory entries changed during an open scan: what SibylFS allows was not studied.
- One kernel version (6.12) on two file systems.

### In the proof library

- **`dead_syscall` is not proved.** It would say that a call with no effect and an unused result
  can be dropped. Dropping a call that takes a choice shifts every later choice position, and
  `World.picks` records absolute positions. It needs a shift lemma over every system-call handler,
  or choices taken relative to each call.
- **Proofs exist only for small freestanding programs.** No proof yet covers a compiled C program
  with musl's start-up (auxv walk, TLS setup), stdio buffering and exit path; that is thousands of
  instructions with loops. Such proofs need per-function summaries of musl (stated once, proved
  once, reused by every task) or a relational proof that skips the code `B` and `B'` share. Neither
  exists.
- **No Tier-1 to Tier-3 lifting:** a lemma "replace one function by a Tier-1-equivalent one and the
  whole program is equivalent" does not hold as stated. Tier 1's `SameObservable` lets
  caller-saved registers differ, so it needs an ABI-discipline premise about the callers.
