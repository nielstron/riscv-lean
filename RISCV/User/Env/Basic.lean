import RISCV.User.Exec
import RISCV.User.Env.LinuxAbi
import RISCV.User.Env.Sibyl.DirHeap

/-!
# The environment of a user-mode program

A program interacts with the world only through `ecall`. This module fixes what that world is:

* the file system, as the state of the SibylFS model (`Sibyl.dh_os_state`, Linux mode, one process);
* stdin (the remaining bytes of a pipe), and stdout/stderr (accumulated bytes);
* the address-space bookkeeping the kernel does for the program (`brk`, anonymous `mmap`, the mapped
  regions and their permissions);
* the signal state the program sets (actions, blocked mask, alternate stack), which is never used
  to deliver a signal (`Signals.lean`).

and what is *observed* of a finished run (`Observation`): the final file-system tree, stdout, stderr
and how the run ended. Registers, memory, timing and the sequence of system calls are not observed.

**Nondeterminism.** Wherever the specification allows several results (SibylFS returns a set of
outcomes; a pipe `read` may return fewer bytes than asked; inode numbers and timestamps are not
determined), the run consults a `Choices` stream. Quantifying over all streams gives every behaviour
the specification allows.
-/

namespace RV64.User.Env

open Sibyl

abbrev ByteSeq := List UInt8

/-- A choice stream. Each nondeterministic point consumes the next entry. A point with a finite
menu of allowed outcomes takes it modulo the menu length; a value point (an inode number, a
timestamp) uses it as the value. -/
structure Choices where
  next : Nat → Nat

/-- Signals the model can raise. -/
inductive Signal | SIGILL | SIGTRAP | SIGBUS | SIGSEGV
  deriving DecidableEq, Repr

/-- How a run ends. -/
inductive Finish
  /-- `exit`/`exit_group`; the low 8 bits of the status. -/
  | exit (code : UInt8)
  | signal (sig : Signal)
  /-- the program left the modeled scope: an unmodeled system call, argument, path or CSR. -/
  | unsupported (nr : Nat)
  /-- an access outside every known region, whose outcome on Linux depends on the address-space
  layout, which is not modeled. -/
  | wildAccess
  deriving DecidableEq, Repr

/-- A mapped region `[lo, hi)` with its permissions. -/
structure Region where
  lo : Nat
  hi : Nat
  r : Bool
  w : Bool
  x : Bool
  deriving DecidableEq, Repr

/-- top of the stack (exclusive) and its size (8 MiB, the default `RLIMIT_STACK`) -/
def stackTop : Nat := 2 ^ 38
def stackSize : Nat := 8 * 2 ^ 20

/-- the page size of Linux on RISC-V (`AT_PAGESZ`) -/
def pageSize : Nat := 4096

/-- Constants of the run that the harness fixes (identical for the programs being compared). -/
structure Config where
  /-- the uid/gid `stat` reports for files owned by the process (the model runs as uid/gid 1). -/
  uid : Nat := 1000
  gid : Nat := 1000
  /-- largest `brk` growth allowed, in bytes. -/
  brkLimit : Nat := 1 <<< 30
  /-- The signal state the process inherits through `execve` from whoever started it
  (`Signals.lean`): the signals whose disposition is `SIG_IGN` (bit `n - 1` for signal `n`;
  `execve` keeps ignored signals ignored and resets every other action to `SIG_DFL` with no flags
  and an empty mask, `flush_signal_handlers`), -/
  sigIgnored : Nat := 0
  /-- the blocked-signal mask (kept by `execve`), -/
  sigBlocked : Nat := 0
  /-- and the flags of the alternate signal stack (`execve` clears its address and size but not
  its flags, `begin_new_exec`). -/
  ssFlags : Nat := LinuxAbi.SS_DISABLE
  deriving Repr

/-- A signal action as `rt_sigaction` stores it: handler (`SIG_DFL`, `SIG_IGN` or an address),
flags, and the mask (one 64-bit word, bit `n - 1` for signal `n`). -/
structure SigAction where
  handler : Nat
  flags : Nat
  mask : Nat
  deriving DecidableEq, Repr

/-- The signal state the program has set (`Signals.lean`). No signal is ever delivered in the
model; the state is kept so that the calls return what Linux returns, and so that a fault the
program handles is not mistaken for the end of the run (`World.fault`). `none` and missing entries
mean: as inherited (`Config`). -/
structure SigState where
  /-- the actions set with `rt_sigaction`, by signal number, latest first -/
  actions : List (Nat × SigAction) := []
  /-- the blocked-signal mask -/
  blocked : Option Nat := none
  /-- the alternate signal stack: `(ss_sp, ss_size, ss_flags)` -/
  altstack : Option (Nat × Nat × Nat) := none
  deriving Repr

structure World where
  /-- the SibylFS state: directory heap, open file descriptions, fd table, cwd, umask, ids. -/
  os : dh_os_state
  /-- remaining stdin (a pipe) -/
  stdin : ByteSeq
  out : ByteSeq
  err : ByteSeq
  /-- directory handles that back `getdents64` on an fd -/
  dirs : List (Nat × ty_dh) := []
  brkBase : Nat
  brkCur : Nat
  mmapNext : Nat
  regions : List Region
  /-- the process id, once chosen (`getpid`, `set_tid_address`) -/
  pid : Option Nat := none
  /-- diagnostic, never observed: each menu choice made so far, as (position in the choice stream,
  menu size, length of `out`, length of `err`), latest first. Used to search the choices. -/
  picks : List (Nat × Nat × Nat × Nat) := []
  cfg : Config := {}
  /-- signal actions, mask and alternate stack, where the program changed them -/
  sig : SigState := {}

/-! ## Observing the file system -/

abbrev Path := List name

inductive Entry
  | file (bytes : ByteSeq) (perm : Nat)
  | dir (perm : Nat)
  | symlink (target : ByteSeq)
  deriving DecidableEq, Repr

/-- The file-system tree under the program's root: every reachable path (relative to the root,
the root itself is `[]`) with its entry, and the hard-link partition: each group lists the paths
that name the same file (groups of size ≥ 2 only). Lists are sorted, so equal trees give equal
views. -/
structure FsView where
  entries : List (Path × Entry)
  links : List (List Path)
  deriving DecidableEq, Repr

/-- What an observer sees of a finished run. -/
structure Observation where
  fs : FsView
  out : ByteSeq
  err : ByteSeq
  fin : Finish
  deriving DecidableEq, Repr

/-- The external input of a run. `initTree` is created owned by the process user; its link groups
name paths whose first element is created and the rest hard-linked to it. -/
structure WorldInput where
  initTree : FsView := ⟨[([], .dir 0o755)], []⟩
  stdin : ByteSeq := []
  argv : List ByteSeq := []
  cfg : Config := {}

/-- The arguments the program sees: Linux replaces an empty `argv` by one empty string
(`fs/exec.c`, `do_execveat_common`). -/
def WorldInput.effectiveArgv (wi : WorldInput) : List ByteSeq :=
  if wi.argv = [] then [[]] else wi.argv

/-- Arguments `execve` accepts (`fs/exec.c`), with an empty environment: no argument contains a
NUL byte or is longer than `MAX_ARG_STRLEN` (32 pages, `linux/binfmts.h`), and the strings and
the argument pointers fit in the limit of `bprm_stack_limits`: the larger of `ARG_MAX` and the
smaller of `_STK_LIM / 4 * 3` and a quarter of the stack limit. Elsewhere `execve` fails with
`E2BIG` and the program never runs. -/
def WorldInput.Valid (wi : WorldInput) : Prop :=
  let argv := wi.effectiveArgv
  let limit := Nat.max (Nat.min (LinuxAbi._STK_LIM / 4 * 3) (stackSize / 4)) LinuxAbi.ARG_MAX
  (∀ a ∈ argv, 0 ∉ a ∧ a.length + 1 ≤ 32 * pageSize) ∧
    8 * argv.length < limit ∧
    (argv.map (·.length + 1)).sum ≤ limit - 8 * argv.length

end RV64.User.Env
