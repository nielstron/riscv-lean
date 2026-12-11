import CommonFs

/-!
# The system calls of a program, from the registers (shared)

Copied from task0009/chunked (`proof/Spec.lean`, its general part, and `proof/Sys.lean`):

* `retVal`, `CallR`, `callR`, `obs`: the value a path call returns, or the end of the run;
* `fsCmd_step`: a path call (`fsCmd` and `retEv`) takes the outcome `callR` gives for the choice
  at the current position;
* `CStr`, `readCString_eq`: a C string in memory;
* `doSyscall_openat`, `doSyscall_unlinkat`: `openat(AT_FDCWD, path, …)` and
  `unlinkat(AT_FDCWD, path, 0)` with the string `path` in memory (`CStr`);
* `doSyscall_read_file`, `doSyscall_read_dir`, `doSyscall_write_file`, `doSyscall_close`: `read`,
  `write` and `close` of an open descriptor, each with its one outcome and one choice consumed;
* `doSyscall_tid`: `set_tid_address`, which reads a choice when the world has no pid yet.
-/

namespace Benchmark.Common

open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SysM

/-- the value `retEv` returns for a SibylFS result, if it returns one -/
def retVal : error_or_value ret_value → Option Int
  | .Value .RV_none => some 0
  | .Value (.RV_num n) => some n
  | .Value (.RV_file_perm p) => some (dest_file_perm p).toNat
  | .Value _ => none
  | .Error e => (errnoOf e).map fun n => -(n : Int)

/-- the outcome of a path call: the run stops (unsupported) with the state `os`, or the call
returns `v` with `os` -/
inductive CallR
  | stop (os : dh_os_state)
  | ret (v : Int) (os : dh_os_state)

/-- the outcome of the call `cmd` on `path` that the choice `k` picks -/
def callR (os : dh_os_state) (cmd : ty_os_command) (path : ByteSeq) (k : Nat) : CallR :=
  if (escape os cmd path).isSome then .stop os else
  match callOut os cmd k with
  | none => .stop os
  | some (ev, os1) => match retVal ev with
    | some v => .ret v os1
    | none => .stop os1

/-- the observation of a run that ends in `os` with `f` (and writes nothing to the streams) -/
def obs (os : dh_os_state) (f : Finish) : Observation := ⟨view os, [], [], f⟩

/-- `pick` changes only the position and the (never observed) record of picks -/
theorem pick_eq {α : Type} {x : α} {xs : List α} {nr : Nat} {what : String} {c : Choices} {σ : Sys} :
    ∃ pk, pick (x :: xs) nr what c σ =
      (.ok (((x :: xs)[c.next σ.pos % (xs.length + 1)]?).getD x),
        { σ with pos := σ.pos + 1, w := { σ.w with picks := pk } }) := by
  unfold pick choice
  by_cases h : xs = [] <;>
    simp [h, bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, get,
      getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      pure, ReaderT.pure, ExceptT.pure, StateT.pure, Functor.map, StateT.map, read, readThe,
      MonadReaderOf.read, ReaderT.read, set, MonadStateOf.set, StateT.set, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet]
  · exact ⟨σ.w.picks, rfl⟩
  · exact ⟨_, rfl⟩

theorem retEv_some {nr : Nat} {ev : error_or_value ret_value} {v : Int} (h : retVal ev = some v)
    (c : Choices) (σ : Sys) : retEv nr ev c σ = ret v c σ := by
  rcases ev with e | rv
  · simp only [retEv, retErr]
    cases hm : errnoOf e with
    | none => simp [retVal, hm] at h
    | some m => simp only [retVal, hm] at h; cases h; rfl
  · cases rv <;> simp only [retVal, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem retEv_none {nr : Nat} {ev : error_or_value ret_value} (h : retVal ev = none)
    (c : Choices) (σ : Sys) : ∃ why, retEv nr ev c σ = (.error (.unsupported nr, why), σ) := by
  rcases ev with e | rv
  · simp only [retEv, retErr]
    cases hm : errnoOf e with
    | none => exact ⟨_, rfl⟩
    | some m => simp [retVal, hm] at h
  · cases rv <;> simp only [retVal, reduceCtorEq] at h <;> exact ⟨_, rfl⟩

/-- what a path call does: stop (unsupported) with the state `os`, or return `v` with `os`,
having read one choice -/
def CallStep (nr : Nat) (s : State) (w : World) (pos : Nat) (M : Mem) :
    CallR → Except (Finish × String) Unit × Sys → Prop
  | .stop os', r => ∃ why σ', r = (.error (.unsupported nr, why), σ') ∧ σ'.w.os = os' ∧
      σ'.w.out = w.out ∧ σ'.w.err = w.err
  | .ret v os', r => ∃ pk, r = (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 v) with pc := s.pc + 4 },
      { w with os := os', picks := pk }, pos + 1, M⟩)

theorem unsupported_run {α : Type} (nr : Nat) (why : String) (c : Choices) (σ : Sys) :
    (unsupported nr why : SysM α) c σ = (.error (.unsupported nr, why), σ) := rfl

/-- **A path call** -/
theorem fsCmd_step {nr : Nat} {cmd : ty_os_command} {path : ByteSeq} (hl : longName path = false)
    (s : State) (w : World) (pos : Nat) (M : Mem) (c : Choices) :
    CallStep nr s w pos M (callR w.os cmd path (c.next pos))
      ((fsCmd nr cmd [path] >>= retEv nr) c ⟨s, w, pos, M⟩) := by
  unfold fsCmd
  simp only [SysM.os, List.any_cons, List.any_nil, hl, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    List.forIn_cons, List.forIn_nil, Bool.false_and]
  rw [SysM.bind_run, SysM.bind_run, SysM.bind_run world, SysM.world_run]; dsimp only
  rw [SysM.pure_run]; dsimp only
  unfold callR
  cases he : escape w.os cmd path with
  | some why =>
    simp only [Option.isSome_some, if_true]
    exact ⟨why, ⟨s, w, pos, M⟩, rfl, rfl, rfl, rfl⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [SysM.bind_run, SysM.bind_run, SysM.pure_run]; dsimp only
    rw [SysM.pure_run]; dsimp only
    rw [sibyl_run]
    unfold callOut
    generalize σ0 : (⟨s, w, pos, M⟩ : Sys) = σ
    have hw : σ.w = w := by rw [← σ0]
    have hpos : σ.pos = pos := by rw [← σ0]
    rw [hw]
    cases hL : sibylOutcomes w.os cmd with
    | nil =>
      exact ⟨_, σ, rfl, by rw [hw], by rw [hw], by rw [hw]⟩
    | cons x xs =>
      obtain ⟨pk, hp⟩ := pick_eq (x := x) (xs := xs) (nr := nr) (what := "SibylFS") (c := c) (σ := σ)
      rw [hp]
      dsimp only
      rw [hpos]
      generalize ((x :: xs)[c.next pos % (xs.length + 1)]?).getD x = y
      rcases y with _ | ⟨ev, os1⟩
      · dsimp only
        exact ⟨_, _, rfl, by simp [hw], by simp [hw], by simp [hw]⟩
      · dsimp only
        cases hv : retVal ev with
        | some v =>
          dsimp only
          refine ⟨pk, ?_⟩
          rw [retEv_some hv, SysM.ret_run]
          subst σ0
          rfl
        | none =>
          dsimp only
          obtain ⟨why, e⟩ := retEv_none (nr := nr) hv c
            { σ with pos := σ.pos + 1, w := { σ.w with picks := pk, os := os1 } }
          rw [hpos] at e
          refine ⟨why, { σ with pos := pos + 1, w := { σ.w with picks := pk, os := os1 } }, ?_, rfl,
            by simp [hw], by simp [hw]⟩
          rw [← e]

/-! ## Strings -/

/-- the string `p` (no zero byte) and a zero byte are at `a`, readable -/
def CStr (w : World) (M : Mem) (a : Nat) (p : ByteSeq) : Prop :=
  (∀ b ∈ p, b ≠ 0) ∧ p.length < LinuxAbi.PATH_MAX ∧
  ∀ i < p.length + 1, SysM.inRegions w.regions (·.r) (a + i) 1 = true ∧
    (M.read (BitVec.ofNat 64 (a + i))).toNat.toUInt8 = (p ++ [0]).getD i 0

theorem readCString_go {σ : Sys} {c : Choices} {a : Nat} {p : ByteSeq} (h : CStr σ.w σ.mem a p) :
    ∀ n i fuel, i + n = p.length → n + 1 ≤ fuel →
      readCString.go a fuel i (p.take i).reverse c σ = (.ok (some p), σ) := by
  obtain ⟨hz, -, hb⟩ := h
  intro n
  induction n with
  | zero =>
    intro i fuel hi hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [readCString.go]
    obtain ⟨hr, hv⟩ := hb i (by omega)
    rw [SysM.bind_run, readBytes_ok hr]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    rw [hv, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp only [show i - p.length = 0 by omega, List.getElem?_cons_zero, Option.getD_some, if_true]
    rw [List.reverse_reverse, List.take_of_length_le (by omega)]
    rfl
  | succ n ih =>
    intro i fuel hi hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [readCString.go]
    obtain ⟨hr, hv⟩ := hb i (by omega)
    rw [SysM.bind_run, readBytes_ok hr]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    have hi' : i < p.length := by omega
    rw [hv, List.getD_eq_getElem?_getD, List.getElem?_append_left hi', List.getElem?_eq_getElem hi',
      Option.getD_some]
    have hne : [p[i]] ≠ [(0 : UInt8)] := by
      intro e; simp only [List.cons.injEq, and_true] at e; exact hz _ (List.getElem_mem hi') e
    simp only [hne, if_false]
    have e : [p[i]] ++ (p.take i).reverse = (p.take (i + 1)).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.reverse_append]; rfl
    rw [e]
    exact ih (i + 1) f (by omega) (by omega)

theorem readCString_eq {σ : Sys} {c : Choices} {a : Nat} {p : ByteSeq} (h : CStr σ.w σ.mem a p) :
    readCString a c σ = (.ok (some p), σ) := by
  unfold readCString
  have := readCString_go (c := c) h p.length 0 LinuxAbi.PATH_MAX (by omega) (by have := h.2.1; omega)
  simpa using this

/-! ## `openat` and `unlinkat` -/

/-- the `openat` handler, as SibylFS sees its arguments -/
theorem handler_openat :
    (handlers LinuxAbi.SYS_openat).lookup LinuxAbi.SYS_openat = some (do
      let some path ← atPath LinuxAbi.SYS_openat 0 1 | retErr LinuxAbi.SYS_openat .ENAMETOOLONG
      let flags0 := (← argNat 2) % 2 ^ 32
      let flags := flags0 ^^^ (flags0 &&& LinuxAbi.O_LARGEFILE)
      unless flags ||| openFlagsModeled = openFlagsModeled do
        unsupported LinuxAbi.SYS_openat s!"open flags {flags}"
      if flags &&& LinuxAbi.O_ACCMODE = LinuxAbi.O_ACCMODE then unsupported LinuxAbi.SYS_openat "access mode 3"
      if flags &&& LinuxAbi.O_CREAT != 0 && flags &&& LinuxAbi.O_DIRECTORY != 0 then
        unsupported LinuxAbi.SYS_openat "E2: O_CREAT with O_DIRECTORY"
      let modeArg ← argNat 3
      let mode := if flags &&& LinuxAbi.O_CREAT ≠ 0 then
        some (file_perm.File_perm (modeArg % 0o10000).toUInt32) else none
      retEv LinuxAbi.SYS_openat (← fsCmd LinuxAbi.SYS_openat (.OS_OPEN (cs path) flags.toUInt32 mode) [path])) := rfl

/-- the flags of an `openat` the handler accepts, and the command it makes -/
structure OpenArgs (fl0 md : Nat) (fl : UInt32) (mode : Option file_perm) : Prop where
  flags : ((fl0 % 2 ^ 32) ^^^ ((fl0 % 2 ^ 32) &&& LinuxAbi.O_LARGEFILE)).toUInt32 = fl
  modeled : ((fl0 % 2 ^ 32) ^^^ ((fl0 % 2 ^ 32) &&& LinuxAbi.O_LARGEFILE)) ||| openFlagsModeled = openFlagsModeled
  acc : ((fl0 % 2 ^ 32) ^^^ ((fl0 % 2 ^ 32) &&& LinuxAbi.O_LARGEFILE)) &&& LinuxAbi.O_ACCMODE ≠ LinuxAbi.O_ACCMODE
  dir : (((fl0 % 2 ^ 32) ^^^ ((fl0 % 2 ^ 32) &&& LinuxAbi.O_LARGEFILE)) &&& LinuxAbi.O_CREAT != 0 &&
    ((fl0 % 2 ^ 32) ^^^ ((fl0 % 2 ^ 32) &&& LinuxAbi.O_LARGEFILE)) &&& LinuxAbi.O_DIRECTORY != 0) = false
  mode : (if ((fl0 % 2 ^ 32) ^^^ ((fl0 % 2 ^ 32) &&& LinuxAbi.O_LARGEFILE)) &&& LinuxAbi.O_CREAT ≠ 0 then
    some (file_perm.File_perm (md % 0o10000).toUInt32) else none) = mode

theorem openArgs_in (md : Nat) : OpenArgs 0x8000 md 0 none :=
  ⟨by decide, by decide, by decide, by decide, by rw [if_neg (by decide)]⟩
theorem openArgs_out : OpenArgs 0x8241 0x1a4 0x241 (some (.File_perm 0o644)) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem doSyscall_openat {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem} {a fl0 md : Nat}
    {p : ByteSeq} {fl : UInt32} {mode : Option file_perm}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_openat) (h10 : ((s.getX 10).setWidth 32).toInt = -100)
    (h11 : (s.getX 11).toNat = a) (h12 : (s.getX 12).toNat = fl0) (h13 : (s.getX 13).toNat = md)
    (hstr : CStr w M a p) (hl : longName p = false) (ha : OpenArgs fl0 md fl mode) :
    CallStep LinuxAbi.SYS_openat s w pos M (callR w.os (.OS_OPEN (.CS_Some p) fl mode) p (c.next pos))
      (((doSyscall.run c).run).run ⟨s, w, pos, M⟩) := by
  rw [doSyscall_run h, handler_openat]
  simp only [ReaderT.run, StateT.run, ExceptT.run]
  unfold atPath
  rw [SysM.bind_run, SysM.bind_run, SysM.argFd_run]
  dsimp only
  rw [show BitVec.ofNat 5 (10 + 0) = 10 from rfl, h10, if_pos (show (-100 : Int) = LinuxAbi.AT_FDCWD from rfl)]
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, h11, readCString_eq (σ := ⟨s, w, pos, M⟩) hstr]
  dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 2) = 12 from rfl, h12]
  rw [if_pos ha.modeled, if_neg ha.acc]
  simp only [ha.dir, Bool.false_eq_true, if_false]
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 3) = 13 from rfl, h13, ha.mode, ha.flags]
  exact fsCmd_step hl s w pos M c

theorem handler_unlinkat :
    (handlers LinuxAbi.SYS_unlinkat).lookup LinuxAbi.SYS_unlinkat = some (do
      let some path ← atPath LinuxAbi.SYS_unlinkat 0 1 | retErr LinuxAbi.SYS_unlinkat .ENAMETOOLONG
      let flags ← argNat 2
      if flags = 0 then retEv LinuxAbi.SYS_unlinkat (← fsCmd LinuxAbi.SYS_unlinkat (.OS_UNLINK (cs path)) [path])
      else if flags = LinuxAbi.AT_REMOVEDIR then
        retEv LinuxAbi.SYS_unlinkat (← fsCmd LinuxAbi.SYS_unlinkat (.OS_RMDIR (cs path)) [path] (rmdirOrRename := true))
      else unsupported LinuxAbi.SYS_unlinkat "unlinkat flags") := rfl

theorem doSyscall_unlinkat {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem} {a : Nat}
    {p : ByteSeq}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_unlinkat) (h10 : ((s.getX 10).setWidth 32).toInt = -100)
    (h11 : (s.getX 11).toNat = a) (h12 : (s.getX 12).toNat = 0)
    (hstr : CStr w M a p) (hl : longName p = false) :
    CallStep LinuxAbi.SYS_unlinkat s w pos M (callR w.os (.OS_UNLINK (.CS_Some p)) p (c.next pos))
      (((doSyscall.run c).run).run ⟨s, w, pos, M⟩) := by
  rw [doSyscall_run h, handler_unlinkat]
  simp only [ReaderT.run, StateT.run, ExceptT.run]
  unfold atPath
  rw [SysM.bind_run, SysM.bind_run, SysM.argFd_run]
  dsimp only
  rw [show BitVec.ofNat 5 (10 + 0) = 10 from rfl, h10, if_pos (show (-100 : Int) = LinuxAbi.AT_FDCWD from rfl)]
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, h11, readCString_eq (σ := ⟨s, w, pos, M⟩) hstr]
  dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 2) = 12 from rfl, h12, if_pos rfl]
  exact fsCmd_step hl s w pos M c

/-! ## `read`, `write`, `close` -/

theorem read_handler {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_read) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      Sys.read LinuxAbi.SYS_read ((s.getX 10).setWidth 32).toInt (s.getX 11).toNat (s.getX 12).toNat c
        ⟨s, w, pos, M⟩ := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_read).lookup LinuxAbi.SYS_read =
      some (do Sys.read LinuxAbi.SYS_read (← argFd 0) (← argNat 1) (← argNat 2)) from rfl]
  show (argFd 0 >>= fun fd => argNat 1 >>= fun b => argNat 2 >>= fun k =>
    Sys.read LinuxAbi.SYS_read fd b k) c ⟨s, w, pos, M⟩ = _
  rw [SysM.bind_run, SysM.argFd_run]; dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rfl

/-- `read(fd, buf, count)` on a regular file open for reading: all that is available, up to
`count`, from the offset -/
theorem doSyscall_read_file {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {fd : Nat} {pps fid fst i} (h : (s.getX 17).toNat = LinuxAbi.SYS_read)
    (hfd : ((s.getX 10).setWidth 32).toInt = fd) (hst : w.isStream fd = false)
    (hof : OpenFile w.os pps fd fid fst i) (hr : Readable fst)
    (hw : SysM.inRegions w.regions (·.w) (s.getX 11).toNat
      (readBytesOf w.os fst i (s.getX 12).toNat).length = true) :
    let bs := readBytesOf w.os fst i (s.getX 12).toNat
    let M' := M.writeAll (s.getX 11).toNat bs
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ ({ s with mem := M'.read } : State).setX 10 (BitVec.ofInt 64 bs.length) with
                   pc := s.pc + 4 },
                { w with os := osRead w.os fid fst i (s.getX 12).toNat }, pos + 1, M'⟩) := by
  intro bs M'
  rw [read_handler h, hfd]
  exact read_run (σ := ⟨s, w, pos, M⟩) (nr := LinuxAbi.SYS_read) (fd := fd) hst hof hr hw

theorem errnoOf_EISDIR : errnoOf .EISDIR = some 21 := rfl

/-- `read(fd, buf, count)` on a directory: `EISDIR` -/
theorem doSyscall_read_dir {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {fd : Nat} {pps : PPS} {fds : fd_state} {fst : FST}
    {d : dh_dir_ref} (h : (s.getX 17).toNat = LinuxAbi.SYS_read) (hfd : ((s.getX 10).setWidth 32).toInt = fd)
    (hst : w.isStream fd = false)
    (hs : Solo w.os pps) (harch : w.os.oss_env.env_arch = .ARCH_LINUX)
    (hl : fmap_lookup pps.pps_fd_table (.FD fd) = some fds)
    (hfid : fmap_lookup w.os.oss_fid_table fds.fds_fid = some fst)
    (hent : fst.fids_entry = .Dir_ref_entry d) (hr : Readable' fst) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 (-21)) with pc := s.pc + 4 }, w, pos + 1, M⟩) := by
  rw [read_handler h, hfd]
  unfold Sys.read
  rw [SysM.bind_run, SysM.isStream_run]
  simp only [Int.toNat_natCast, hst, Bool.and_false, Bool.false_eq_true, if_false]
  rw [SysM.bind_run, sibyl_single (σ := ⟨s, w, pos, M⟩) (sibylOutcomes_read_dir hs harch hl hfid hent hr _)]
  dsimp only
  show retErr LinuxAbi.SYS_read .EISDIR c _ = _
  unfold retErr
  rw [errnoOf_EISDIR]
  dsimp only
  rw [SysM.ret_run]
  rfl

/-- `close(fd)` of an open fd, with no directory handle on it -/
theorem doSyscall_close {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {fd : Nat} {pps : PPS} {fds : fd_state}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_close) (hfd : ((s.getX 10).setWidth 32).toInt = fd)
    (hs : Solo w.os pps) (hl : fmap_lookup pps.pps_fd_table (.FD fd) = some fds) (hdirs : w.dirs = []) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 0) with pc := s.pc + 4 },
        { w with os := closeOs w.os pps fd }, pos + 1, M⟩) := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_close).lookup LinuxAbi.SYS_close =
      some (do
        let fd ← argFd 0
        if fd ≥ 0 then
          if let some dh := (← world).dirs.lookup fd.toNat then
            let _ ← sibyl LinuxAbi.SYS_close (.OS_CLOSEDIR dh)
            modifyWorld fun w => { w with dirs := w.dirs.filter (·.1 != fd.toNat) }
        retEv LinuxAbi.SYS_close (← sibyl LinuxAbi.SYS_close (.OS_CLOSE (.FD fd.toNat)))) from rfl]
  show (argFd 0 >>= fun fd => _) c ⟨s, w, pos, M⟩ = _
  rw [SysM.bind_run, SysM.argFd_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 0) = 10 from rfl, hfd]
  simp only [show ((fd : Int) ≥ 0) = True from by simp, if_true]
  rw [SysM.bind_run, SysM.world_run]; dsimp only
  rw [hdirs]
  simp only [List.lookup_nil, Int.toNat_natCast]
  rw [SysM.bind_run, sibyl_single (σ := ⟨s, w, pos, M⟩) (sibylOutcomes_close hs hl)]
  dsimp only
  show retEv LinuxAbi.SYS_close (.Value .RV_none) c _ = _
  simp only [retEv]
  rw [SysM.ret_run]
  cases w; cases hdirs; rfl

theorem write_handler {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_write) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (readBytes (s.getX 11).toNat (s.getX 12).toNat >>= fun bs =>
        Sys.write LinuxAbi.SYS_write ((s.getX 10).setWidth 32).toInt bs) c ⟨s, w, pos, M⟩ := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_write).lookup LinuxAbi.SYS_write =
      some (do Sys.write LinuxAbi.SYS_write (← argFd 0) (← readBytes (← argNat 1) (← argNat 2))) from rfl]
  show (argFd 0 >>= fun fd => (argNat 1 >>= fun b => argNat 2 >>= fun k => readBytes b k) >>= fun bs =>
    Sys.write LinuxAbi.SYS_write fd bs) c ⟨s, w, pos, M⟩ = _
  rw [SysM.bind_run, SysM.argFd_run]; dsimp only
  rw [SysM.bind_run, SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [SysM.bind_run]
  rfl

/-- `write(fd, buf, count)` to a regular file open for writing: all `count` bytes at `buf` -/
theorem doSyscall_write_file {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {fd : Nat} {pps fid fst i} (h : (s.getX 17).toNat = LinuxAbi.SYS_write)
    (hfd : ((s.getX 10).setWidth 32).toInt = fd) (hst : w.isStream fd = false)
    (hof : OpenFile w.os pps fd fid fst i) (hwr : Writable fst)
    (hr : SysM.inRegions w.regions (·.r) (s.getX 11).toNat (s.getX 12).toNat = true) :
    let bs := (List.range (s.getX 12).toNat).map fun j => (M.read (BitVec.ofNat 64 ((s.getX 11).toNat + j))).toNat.toUInt8
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 bs.length) with pc := s.pc + 4 },
                { w with os := osWrite w.os fid fst i bs }, pos + 1, M⟩) := by
  intro bs
  rw [write_handler h, SysM.bind_run, readBytes_ok (σ := ⟨s, w, pos, M⟩) hr]
  dsimp only
  rw [hfd]
  unfold Sys.write
  rw [SysM.bind_run, SysM.isStream_run]
  simp only [Int.toNat_natCast, hst, Bool.and_false, Bool.false_eq_true, if_false]
  rw [SysM.bind_run, sibyl_single (σ := ⟨s, w, pos, M⟩) (sibylOutcomes_write' hof hwr _)]
  simp only [retEv, SysM.ret_run]
  rfl

/-! ## `set_tid_address` -/

theorem doSyscall_tid {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address) (hp : w.pid = none) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 (1 + c.next pos % (2 ^ 31 - 1) : Nat)) with pc := s.pc + 4 },
        { w with pid := some (1 + c.next pos % (2 ^ 31 - 1)) }, pos + 1, M⟩) := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_set_tid_address).lookup LinuxAbi.SYS_set_tid_address =
      some (do SysM.ret (← tid)) from rfl]
  sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, tid, SysM.world_run, SysM.ret, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, SysM.choice_run, SysM.modifyWorld_run, read, MonadReader.read,
    ReaderT.read, set, MonadStateOf.set, StateT.set]
  simp [hp, ReaderT.pure, StateT.pure, StateT.map, StateT.modifyGet, ReaderT.bind, StateT.bind,
    SysM.choice_run, SysM.modifyWorld_run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.pure] <;> rfl

end Benchmark.Common
