import RISCV.User.Env.Basic

/-!
# Exclusions: where the SibylFS model and Linux disagree

The SibylFS translation is never patched. Where it allows something Linux does not do, or misses
something Linux does, the situation is *excluded*: the system-call layer checks the predicates
here **before** running the model, and a match ends the run as `unsupported`. Each entry describes
the deviation, the evidence, and why the predicate covers it. Predicates are kept narrow, so the
rest of the call stays modeled.

## E1. Renamed directories keep their old parent

* **SibylFS:** `dhops_mv` (`t_dir_heap.lem_cppo`) moves the directory entry but never updates the
  moved directory's `dhd_parent`; only `dhops_mkdir` sets it. Everything that reads parent pointers
  then sees the old parent: resolving `..`, the real path stored in every resolved name (used by
  `rename`'s subdirectory check and the permission checks), and the `rmdir`/`rename` core, which
  unlink the directory from the parent it records.
* **Linux:** `rename(2)` makes the new parent the directory's parent (POSIX `rename`).
* **Evidence:** `mkdir a; mkdir b; mkdir a/d; rename a/d b/d; mkdir b/d/../x` creates `a/x` in
  the model; on Linux 6.12 it creates `b/x` (test `stale`, `envdiff`).
* **Predicate:** a directory is *stale* if its recorded parent `(p, n)` does not have it as entry
  `n`. A directory is *tainted* if it or an ancestor along the recorded parent chain is stale.
  Excluded: resolving `..` out of a stale directory (checked during the path walk in
  `Confine.lean`), and `rmdir`/`rename` whose arguments name a tainted directory or an entry of one.
  Programs that rename directories but never use `..`, `rmdir` or `rename` below the moved
  directory stay modeled.

## E2. `open` with both `O_CREAT` and `O_DIRECTORY`

* **SibylFS:** on Linux, `fsop_open` creates a regular file when the path does not exist (the
  behaviour of the kernels SibylFS was validated against; it only special-cases macOS and FreeBSD).
* **Linux:** since 6.4, `build_open_flags` (`fs/open.c`) rejects the combination with `EINVAL`
  before resolving the path.
* **Evidence:** `open("x", O_CREAT|O_DIRECTORY|O_RDONLY, 0644)` returns a descriptor and creates
  `x` in the model, `EINVAL` on Linux 6.12 (test `c-edge`).
* **Predicate:** an `openat` whose flags contain both bits.

## E3. `rmdir` and `rename` of a path ending in `.` or `..`

* **SibylFS:** `fsop_rmdir_checks` and the `rename` checks have no rule for a final `.` or `..`
  component: such a path resolves to the directory it names, so `rmdir("d/.")` removes `d` and
  `rename("d/.", "x")` moves it. SibylFS's test suite contains no such call.
* **Linux / POSIX:** "If the path argument refers to a path whose final component is either dot
  or dot-dot, rmdir() shall fail" (POSIX `rmdir`, likewise `rename`); Linux returns `EINVAL` for
  `.` and `ENOTEMPTY` (rmdir) or `EBUSY` (rename) for `..`.
* **Evidence:** `rmdir(".")` gives `EEXIST`, `ENOTEMPTY` or `EBUSY` in the model and `EINVAL` on
  Linux 6.12; `rmdir("d/.")` succeeds in the model and gives `EINVAL` on Linux (test `c-edge`);
  the model's outcome sets were enumerated directly.
* **Predicate:** `rmdir`, or `rename` with either argument, whose last non-empty component is `.`
  or `..` (trailing slashes ignored).

## E4. `lseek` with `SEEK_END` on a directory

* **SibylFS:** `lseek(fd, 0, SEEK_END)` on a directory fails with `EOVERFLOW` (the directory's
  size is not modeled).
* **Linux:** depends on the file system: tmpfs (`dcache_dir_lseek`) fails with `EINVAL`, ext4
  succeeds, overlayfs returns 2^63-1.
* **Evidence:** SibylFS's test suite run on Linux 6.12 (`scripts/sibylcheck/runlinux.sh`):
  `file_descriptors/adhoc_lseek_tests` is rejected on tmpfs (`EINVAL`) and accepted on ext4; on
  overlayfs the call returns 9223372036854775807.
* **Predicate:** `lseek` with whence `SEEK_END` on a descriptor whose open file description refers
  to a directory.

## E5. The link count of the root directory and of removed directories

* **SibylFS:** the root directory starts with link count 1 (`default_st_nlink`; only `mkdir` adds
  the link of a new directory's own entry), and a removed directory keeps link count 1 (`rmdir`
  subtracts one).
* **Linux:** a directory has link count 2 plus its subdirectories, the root of the program's tree
  included; a removed directory has link count 0.
* **Evidence:** `mkdir/adhoc_mkdir_link_count` (`stat "/"`: 2 on Linux, 1 in the model) and
  `rmdir/adhoc_rmdir_cwd` (`stat "."` after removing the working directory: 0 on Linux, 1 in the
  model), on tmpfs and ext4.
* **Predicate:** a `stat`, `lstat` or `fstat` whose result is the root directory or a directory
  whose recorded parent does not contain it (`staleDir`: removed, or renamed, E1). It is checked
  on the model's result, before the result reaches the program; these calls change no state.

## E6. The owner of a symbolic link

* **SibylFS:** `dhops_symlink` never sets an owner, so every symbolic link is owned by uid and gid
  0 (`mkdir` and `open` with `O_CREAT` do set the creator as owner).
* **Linux:** a symbolic link is owned by the process that creates it.
* **Evidence:** `permissions/adhoc_create_owner`: a link created by user 1 has `st_uid` 1 on
  Linux and 0 in the model. The programs here run as uid 1000.
* **Predicate:** an `lstat` whose result is a symbolic link (checked on the result, as E5).

## E7. A name longer than `NAME_MAX`

* **SibylFS:** has no limit on the length of a name: the error `ENAMETOOLONG` is declared but never
  raised, so a long name is looked up like any other (and is usually not found: `ENOENT`).
* **Linux:** a path component longer than `NAME_MAX` (255) fails with `ENAMETOOLONG` when it is
  looked up (`fs/namei.c`), also when it comes from a symbolic link's target.
* **Evidence:** `Test/c/longpath.c`: `open` of a 256-byte name gives `ENAMETOOLONG` on Linux 6.12
  (tmpfs and ext4) and `ENOENT` in the model.
* **Predicate:** a path argument, or the target of a symbolic link being created, with a component
  longer than `NAME_MAX`.

# Process-level exclusions

Outside the file system, the model leaves out what depends on other processes, on time, or on
kernel state it does not track. Each is either an assumption about the environment (stated here)
or a situation that ends the run as `unsupported` before the model would claim anything.

## S1. Signals are never delivered

* **Linux:** a signal may arrive from another process or a terminal, from the process itself
  (`kill`, `alarm`, timers), from a write to a pipe without reader (`SIGPIPE`), or from a fault.
  An action that is a handler makes the process run it instead of the default action.
* **Model:** no signal is ever delivered (`Signals.lean`). `rt_sigaction`, `rt_sigprocmask` and
  `sigaltstack` keep and return the state as Linux does.
* **Why this is sound:** the program is the only process acting on its world (as for the file
  system), so no signal comes from outside: that is an assumption on the environment, like the
  absence of concurrent writers. The calls a program could use to signal itself are not modeled
  (`unsupported`). `SIGPIPE` cannot arise: stdout and stderr are pipes whose reader reads to the
  end. A fault (`ebreak`, illegal instruction, misaligned atomic) kills the process unless its
  action is a handler and the signal is not blocked (`force_sig_info_to_task` resets an ignored or
  blocked action to `SIG_DFL`); in that case the run ends as `unsupported (signalCode n)`
  (`World.fault`), as the model does not run handlers. Memory faults end the run as `wildAccess`.
* **Evidence:** `Test/c/faults.c` (`c-faults-*`: default, ignored and blocked `SIGTRAP` kill the
  process on Linux; a handler runs), `Test/c/signals.c`, `Test/c/sigflags.c`.

## S2. `ppoll` that would wait

* **Linux:** `ppoll` waits until an entry is ready, the timeout expires or a signal arrives, and
  writes the remaining time back into a nonzero timeout.
* **Model:** only calls whose result is known without waiting: no timeout or a zero one, with
  the standard streams polled for `POLLERR`/`POLLHUP` only (stdin's hang-up is a choice: its
  writer may close it at any time), and files and directories, which are always ready. A call
  with no ready entry and no zero timeout, a nonzero timeout, or a standard stream polled for data
  is unsupported.
* **Assumption:** `RLIMIT_NOFILE` is at least `nfds` when `nfds ≤ INR_OPEN_CUR` (1024, Linux's
  default); larger `nfds` is unsupported. (As the stack size, the model takes the default limits.)

## S3. `mprotect` of memory the model does not know

* **Linux:** `mprotect` fails with `ENOMEM` over a hole, and `EACCES` when a memory-deny-write-
  execute policy (inherited through `prctl(PR_SET_MDWE)`) or a security module refuses to make
  memory executable.
* **Model:** the regions of the model are mapped on Linux too, except the stack region, which
  Linux maps only as the stack grows. `mprotect` of a range not covered by the regions, meeting the
  stack region, or adding `PROT_EXEC` where it was not, is unsupported.

## S4. `sched_getaffinity` of another process

* `pid` other than 0 and the process's own id (once the program has learned it) is unsupported;
  a negative one is `ESRCH`.
-/

namespace RV64.User.Env

open Sibyl

def dhRoot : dh_dir_ref := dh_get_root ()

/-- E1: the recorded parent of `d` does not contain `d` under the recorded name. -/
def staleDir (s : dir_heap_state) (d : dh_dir_ref) : Bool :=
  match dhops_get_parent s d with
  | none => d != dhRoot
  | some (p, n) => dh_resolve s p n != some (.Dir_ref_entry d)

/-- E1: `d` or an ancestor along the recorded parent chain is stale. -/
def taintedDir (s : dir_heap_state) : Nat → dh_dir_ref → Bool
  | 0, _ => true
  | fuel + 1, d =>
    staleDir s d ||
      match dhops_get_parent s d with
      | none => false
      | some (p, _) => taintedDir s fuel p

/-- E1, for one resolved argument of `rmdir`/`rename`. -/
def resNameTainted (s : dir_heap_state) : res_name dh_dir_ref dh_file_ref → Bool
  | .RN_dir d _ => taintedDir s resolve_fuel d
  | .RN_file d _ _ _ => taintedDir s resolve_fuel d
  | .RN_none d _ _ => taintedDir s resolve_fuel d
  | .RN_error .. => false

/-- E5: `st` is the root directory or a directory its recorded parent does not contain. -/
def dirLinkCountOff (s : dir_heap_state) (st : ty_stats) : Bool :=
  st.st_kind == .S_IFDIR &&
    (let d := dh_dir_ref.Dir_ref st.st_ino
     d == dhRoot || staleDir s d)

/-- E7: a component of `p` longer than `NAME_MAX` -/
def longName (p : ByteSeq) : Bool := (p.splitOn 47).any (·.length > LinuxAbi.NAME_MAX)

/-- E3: the last non-empty component of `p` is `.` or `..`. -/
def finalDot (p : ByteSeq) : Bool :=
  match ((p.splitOn 47).filter (· != [])).getLast? with
  | some [46] | some [46, 46] => true
  | _ => false

end RV64.User.Env
