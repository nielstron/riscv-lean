import RelSysCore

/-!
# The system calls that keep the regions commute with the swap

Each helper of `Syscall.lean` and `Abi.lean`, and then each handler, is unfolded and taken apart
by `comm` down to the primitives of `SysCore.lean`.
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env SysM Sibyl

variable {Pt : Patch} {b' : BitVec 64 → BitVec 8} {rs : List Region}

theorem comm_os : CommAt Pt b' rs os := by unfold os; comm
theorem comm_setOs (o : dh_os_state) : CommAt Pt b' rs (setOs o) := by unfold setOs; comm
theorem comm_isStream (fd : Nat) : CommAt Pt b' rs (isStream fd) := by unfold isStream; comm
theorem comm_argInt (i : Nat) : CommAt Pt b' rs (argInt i) := by unfold argInt; comm
theorem comm_argNat (i : Nat) : CommAt Pt b' rs (argNat i) := by unfold argNat; comm
theorem comm_argFd (i : Nat) : CommAt Pt b' rs (argFd i) := by unfold argFd; comm
theorem comm_retErr (nr : Nat) (e : error) : CommAt Pt b' rs (retErr nr e) := by unfold retErr; comm
theorem comm_sibyl (nr : Nat) (cmd : ty_os_command) : CommAt Pt b' rs (sibyl nr cmd) := by
  unfold sibyl; comm
theorem comm_readU64 (a : Nat) : CommAt Pt b' rs (readU64 a) := by unfold readU64; comm

macro_rules | `(tactic| comm_ext) => `(tactic| first
  | with_reducible exact comm_os | with_reducible exact comm_setOs _
  | with_reducible exact comm_isStream _ | with_reducible exact comm_argInt _
  | with_reducible exact comm_argNat _ | with_reducible exact comm_argFd _
  | with_reducible exact comm_retErr _ _ | with_reducible exact comm_sibyl _ _
  | with_reducible exact comm_readU64 _)

theorem comm_retEv (nr : Nat) (ev : error_or_value ret_value) : CommAt Pt b' rs (retEv nr ev) := by
  unfold retEv; comm

theorem comm_readCString_go (a : Nat) :
    ∀ fuel i acc, CommAt Pt b' rs (readCString.go a fuel i acc) := by
  intro fuel
  induction fuel with
  | zero => intro i acc; unfold readCString.go; comm
  | succ n ih => intro i acc; unfold readCString.go; comm; all_goals exact ih _ _

theorem comm_readCString (a : Nat) : CommAt Pt b' rs (readCString a) := by
  unfold readCString; exact comm_readCString_go _ _ _ _

macro_rules | `(tactic| comm_ext) => `(tactic| first
  | with_reducible exact comm_retEv _ _ | with_reducible exact comm_readCString _)

theorem comm_atPath (nr i j : Nat) : CommAt Pt b' rs (atPath nr i j) := by unfold atPath; comm
theorem comm_fsCmd (nr : Nat) (cmd : ty_os_command) (paths : List ByteSeq) (rr : Bool) :
    CommAt Pt b' rs (fsCmd nr cmd paths rr) := by unfold fsCmd; comm
theorem comm_mapUid (nr : Nat) (u : uid) : CommAt Pt b' rs (mapUid nr u) := by unfold mapUid; comm
theorem comm_mapGid (nr : Nat) (g : gid) : CommAt Pt b' rs (mapGid nr g) := by unfold mapGid; comm

macro_rules | `(tactic| comm_ext) => `(tactic| first
  | with_reducible exact comm_atPath _ _ _ | with_reducible exact comm_fsCmd _ _ _ _
  | with_reducible exact comm_mapUid _ _ | with_reducible exact comm_mapGid _ _)

theorem comm_encodeStat (nr : Nat) (st : ty_stats) : CommAt Pt b' rs (encodeStat nr st) := by
  unfold encodeStat; comm

macro_rules | `(tactic| comm_ext) => `(tactic| with_reducible exact comm_encodeStat _ _)

theorem comm_read (nr : Nat) (fd : Int) (buf count : Nat) : CommAt Pt b' rs (Sys.read nr fd buf count) := by
  unfold Sys.read; comm
theorem comm_write (nr : Nat) (fd : Int) (bs : ByteSeq) : CommAt Pt b' rs (Sys.write nr fd bs) := by
  unfold Sys.write; comm
theorem comm_iovecs (nr iov cnt : Nat) : CommAt Pt b' rs (Sys.iovecs nr iov cnt) := by
  unfold Sys.iovecs; comm
theorem comm_getdents64 (nr : Nat) (fd : Int) (dirp count : Nat) :
    CommAt Pt b' rs (Sys.getdents64 nr fd dirp count) := by
  unfold Sys.getdents64; comm
theorem comm_fstat (nr : Nat) (fd : Int) (buf : Nat) : CommAt Pt b' rs (Sys.fstat nr fd buf) := by
  unfold Sys.fstat; comm
theorem comm_tid : CommAt Pt b' rs tid := by
  unfold tid; comm

macro_rules | `(tactic| comm_ext) => `(tactic| first
  | with_reducible exact comm_read _ _ _ _ | with_reducible exact comm_write _ _ _
  | with_reducible exact comm_iovecs _ _ _ | with_reducible exact comm_getdents64 _ _ _ _
  | with_reducible exact comm_fstat _ _ _ | with_reducible exact comm_tid)

end RV64.User.Env.Rel
