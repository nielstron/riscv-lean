import RISCV.User.Env.Abi

/-!
# Signals: actions, the blocked mask and the alternate stack

The model never delivers a signal. It keeps the signal state a program sets, so that
`rt_sigaction`, `rt_sigprocmask` and `sigaltstack` return what Linux returns (Linux 6.12,
`kernel/signal.c`), and so that a fault is not taken for the end of the run when the program
would handle it (`World.fault`).

**What is inherited.** `execve` resets every signal action to `SIG_DFL` except the ignored ones,
with no flags and an empty mask (`flush_signal_handlers(current, 0)`); it keeps the blocked mask,
and clears the address and size of the alternate stack but not its flags (`begin_new_exec`). The
three inherited values are part of the input (`Config.sigIgnored`, `sigBlocked`, `ssFlags`, which
an obligation quantifies over); they are read where the program has not changed them.

**Why no signal is delivered** (exclusion S1, `Exclusions.lean`):

* Signals from other processes (`kill`, a terminal) are outside the model, as is everything another
  process does.
* The process cannot signal itself: `kill`, `tgkill`, `raise`'s system calls, `alarm`, timers are
  not modeled (they end the run as `unsupported`).
* `SIGPIPE` cannot arise: stdout and stderr are pipes whose reader reads everything until the
  program exits, and writes to files never raise it.
* Synchronous faults (`SIGILL`, `SIGTRAP`, `SIGBUS` from the run loop) kill the process when its
  action is `SIG_DFL`, or when the signal is ignored or blocked: Linux then resets the action to
  `SIG_DFL` and unblocks it (`force_sig_info_to_task`). Otherwise the program's handler would run,
  which the model does not follow: the run ends as `unsupported (signalCode n)` (`World.fault`).
  Memory faults end the run as `wildAccess` whatever the actions are.

**Hardware.** The model's machine is RV64GC (`AT_HWCAP`), without the vector extension, so the
signal frame is `rt_sigframe_size` bytes (`get_rt_frame_size`, `arch/riscv/kernel/signal.c`), which
is less than `MINSIGSTKSZ` (`rt_sigframe_lt_minsigstksz`): an alternate stack is too small exactly
when it is smaller than `MINSIGSTKSZ` (`do_sigaltstack`, `sigaltstack_size_valid`).

Buffers are checked against the mapped regions as in every other call: a buffer outside them ends
the run as `wildAccess` (where Linux would return `EFAULT`).
-/

namespace RV64.User.Env

open LinuxAbi

/-- the bit of signal `n` in a signal set (`sigmask`) -/
def sigBit (n : Nat) : Nat := 2 ^ (n - 1)

/-- `SIGKILL` and `SIGSTOP`, which cannot be caught, blocked or ignored -/
def sigUnblockable : Nat := sigBit SIGKILL ||| sigBit SIGSTOP

/-- `UAPI_SA_FLAGS` (`include/linux/signal_types.h`): the flags `do_sigaction` keeps. riscv has no
`SA_RESTORER` (checked by the ABI probe), so there is no architecture flag. -/
def uapiSaFlags : Nat :=
  SA_NOCLDSTOP ||| SA_NOCLDWAIT ||| SA_SIGINFO ||| SA_ONSTACK ||| SA_RESTART ||| SA_NODEFER |||
    SA_RESETHAND ||| SA_EXPOSE_TAGBITS

/-- `x` without the bits of `m` -/
def clearBits (x m : Nat) : Nat := x ^^^ (x &&& m)

/-- the signal frame fits in the smallest alternate stack Linux accepts -/
theorem rt_sigframe_lt_minsigstksz : rt_sigframe_size < MINSIGSTKSZ := by decide

def Signal.number : Signal → Nat
  | .SIGILL => LinuxAbi.SIGILL | .SIGTRAP => LinuxAbi.SIGTRAP | .SIGBUS => LinuxAbi.SIGBUS
  | .SIGSEGV => LinuxAbi.SIGSEGV

/-- `unsupported` code of a run that would enter the program's handler of signal `n` (system-call
numbers stay below `0x10000`, external CSRs are `0x10000 + csr`) -/
def signalCode (n : Nat) : Nat := 0x20000 + n

namespace World

/-- the action of signal `n`: as set by the program, or as inherited -/
def action (w : World) (n : Nat) : SigAction :=
  match w.sig.actions.lookup n with
  | some a => a
  | none =>
    let ign := w.cfg.sigIgnored &&& clearBits (sigBit n) sigUnblockable != 0
    ⟨if ign then SIG_IGN else SIG_DFL, 0, 0⟩

/-- the blocked-signal mask -/
def blocked (w : World) : Nat :=
  w.sig.blocked.getD (clearBits (w.cfg.sigBlocked % 2 ^ 64) sigUnblockable)

/-- the alternate signal stack `(ss_sp, ss_size, ss_flags)` -/
def altstack (w : World) : Nat × Nat × Nat :=
  w.sig.altstack.getD (0, 0, w.cfg.ssFlags % 2 ^ 32)

/-- A fault raising `sig` would run the program's handler: its action is a handler (neither
`SIG_DFL` nor `SIG_IGN`) and it is not blocked (`force_sig_info_to_task`). -/
def handles (w : World) (sig : Signal) : Bool :=
  let n := sig.number
  let h := (w.action n).handler
  h != SIG_DFL && h != SIG_IGN && w.blocked &&& sigBit n == 0

/-- How a run ends when the hardware raises `sig`: killed by it, unless the program's handler
would run (not modeled). -/
def fault (w : World) (sig : Signal) : Finish :=
  if w.handles sig then .unsupported (signalCode sig.number) else .signal sig

end World

namespace SysM

/-- an `int` argument: the low 32 bits, signed -/
def argI32 (i : Nat) : SysM Int := return ((← arg i).setWidth 32).toInt

/-- the `n`-byte little-endian number at `a` -/
def readLE (a n : Nat) : SysM Nat := do
  let bs ← readBytes a n
  return bs.foldr (fun b acc => acc * 256 + b.toNat) 0

def modifySig (f : SigState → SigState) : SysM Unit := modifyWorld fun w => { w with sig := f w.sig }

end SysM

namespace Sys

open SysM

/-- `struct sigaction` as `rt_sigaction` copies it out (riscv: no `sa_restorer`, no padding) -/
def encodeSigaction (a : SigAction) : ByteSeq :=
  [(sigaction_sa_handler_off, sigaction_sa_handler_size, (a.handler : Int)),
   (sigaction_sa_flags_off, sigaction_sa_flags_size, a.flags),
   (sigaction_sa_mask_off, sigaction_sa_mask_size, a.mask)].foldl
    (fun buf (o, n, v) => put buf o n v) (List.replicate sigaction_size 0)

/-- `rt_sigaction(sig, act, oact, sigsetsize)` (`kernel/signal.c`, `do_sigaction`). The new
action is stored with the flags outside `UAPI_SA_FLAGS` and `SIGKILL`/`SIGSTOP` in the mask
cleared; the old one is returned with its flags masked the same way. -/
def rtSigaction (nr : Nat) (sig : Int) (act oact size : Nat) : SysM Unit := do
  if size ≠ sigset_t_size then retErr nr .EINVAL else
  let new ← if act = 0 then pure none else do
    checkAccess (·.r) act sigaction_size
    pure (some (SigAction.mk (← readLE (act + sigaction_sa_handler_off) sigaction_sa_handler_size)
      (← readLE (act + sigaction_sa_flags_off) sigaction_sa_flags_size)
      (← readLE (act + sigaction_sa_mask_off) sigaction_sa_mask_size)))
  if sig < 1 ∨ sig > _NSIG ∨ (new.isSome ∧ (sig = SIGKILL ∨ sig = SIGSTOP)) then
    retErr nr .EINVAL
  else
  let n := sig.toNat
  let old := (← world).action n
  if let some a := new then
    let a := { a with flags := a.flags &&& uapiSaFlags, mask := clearBits a.mask sigUnblockable }
    modifySig fun s => { s with actions := (n, a) :: s.actions.filter (·.1 != n) }
  if oact ≠ 0 then writeBytes oact (encodeSigaction { old with flags := old.flags &&& uapiSaFlags })
  ret 0

/-- `rt_sigprocmask(how, nset, oset, sigsetsize)` (`kernel/signal.c`): `SIGKILL` and `SIGSTOP`
are never blocked; `oset` receives the mask from before the call. -/
def rtSigprocmask (nr : Nat) (how : Int) (nset oset size : Nat) : SysM Unit := do
  if size ≠ sigset_t_size then retErr nr .EINVAL else
  let old := (← world).blocked
  if nset ≠ 0 then
    let set := clearBits (← readLE nset sigset_t_size) sigUnblockable
    let new? : Option Nat :=
      if how = SIG_BLOCK then some (old ||| set)
      else if how = SIG_UNBLOCK then some (clearBits old set)
      else if how = SIG_SETMASK then some set
      else none
    match new? with
    | none => retErr nr .EINVAL; return
    | some new => modifySig fun s => { s with blocked := some new }
  if oset ≠ 0 then writeBytes oset (le sigset_t_size old)
  ret 0

/-- `stack_t` as `sigaltstack` copies it out (zeroed first, so the padding after `ss_flags` is 0) -/
def encodeStack (sp size flags : Nat) : ByteSeq :=
  [(sigaltstack_ss_sp_off, sigaltstack_ss_sp_size, (sp : Int)),
   (sigaltstack_ss_flags_off, sigaltstack_ss_flags_size, flags),
   (sigaltstack_ss_size_off, sigaltstack_ss_size_size, size)].foldl
    (fun buf (o, n, v) => put buf o n v) (List.replicate stack_t_size 0)

/-- `sigaltstack(uss, uoss)` (`kernel/signal.c`, `do_sigaltstack`), with the stack pointer of the
`ecall` as the current one. `uoss` gets the stack from before the call, and only on success. -/
def sigaltstack (nr uss uoss : Nat) : SysM Unit := do
  let (csp, csize, cflags) := (← world).altstack
  let sp := ((← get).m.getX 2).toNat
  -- `on_sig_stack(sp)`; the model never runs a handler, but the program may move `sp` there itself
  let onStack := cflags &&& SS_AUTODISARM = 0 ∧ sp > csp ∧ sp - csp ≤ csize
  let oflags := (if csize = 0 then SS_DISABLE else if onStack then SS_ONSTACK else 0) |||
    (cflags &&& SS_AUTODISARM)
  if uss ≠ 0 then
    checkAccess (·.r) uss stack_t_size
    let nsp ← readLE (uss + sigaltstack_ss_sp_off) sigaltstack_ss_sp_size
    let nflags ← readLE (uss + sigaltstack_ss_flags_off) sigaltstack_ss_flags_size
    let nsize ← readLE (uss + sigaltstack_ss_size_off) sigaltstack_ss_size_size
    if onStack then retErr nr .EPERM; return
    let mode := clearBits nflags SS_AUTODISARM
    unless mode = SS_DISABLE ∨ mode = SS_ONSTACK ∨ mode = 0 do retErr nr .EINVAL; return
    -- nothing changes if the same stack is set again
    unless csp = nsp ∧ csize = nsize ∧ cflags = nflags do
      if mode = SS_DISABLE then modifySig fun s => { s with altstack := some (0, 0, nflags) }
      else if nsize < MINSIGSTKSZ ∨ nsize ≤ rt_sigframe_size then retErr nr .ENOMEM; return
      else modifySig fun s => { s with altstack := some (nsp, nsize, nflags) }
  if uoss ≠ 0 then writeBytes uoss (encodeStack csp csize oflags)
  ret 0

end Sys

end RV64.User.Env
