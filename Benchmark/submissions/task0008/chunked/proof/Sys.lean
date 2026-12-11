import T8Port

/-!
# The system calls of the two programs, from the registers

`doSyscall` for `read(3, buf, count)` on a regular file (`doSyscall_read_file`) and on a directory
(`doSyscall_read_dir`), `close(3)` (`doSyscall_close`), and `openat(AT_FDCWD, "in", O_LARGEFILE)`
(`runIO_openat`), whose outcome is the one the choice stream picks among those SibylFS allows.
-/

namespace RV64.User.Env

open RV64.User SysM Sibyl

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

/-- `read(3, buf, count)` on a regular file open for reading: all that is available, up to
`count`, from the offset -/
theorem doSyscall_read_file {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {pps fid fst i} (h : (s.getX 17).toNat = LinuxAbi.SYS_read) (hfd : ((s.getX 10).setWidth 32).toInt = 3)
    (hof : OpenFile w.os pps 3 fid fst i) (hr : Readable fst)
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
  exact read_run (σ := ⟨s, w, pos, M⟩) (nr := LinuxAbi.SYS_read) (fd := 3) rfl hof hr hw

theorem errnoOf_EISDIR : errnoOf .EISDIR = some 21 := rfl

/-- `read(3, buf, count)` on a directory: `EISDIR` -/
theorem doSyscall_read_dir {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {pps : per_process_state dh_dir_ref} {fds : fd_state} {fst : fid_state dh_dir_ref dh_file_ref}
    {d : dh_dir_ref} (h : (s.getX 17).toNat = LinuxAbi.SYS_read) (hfd : ((s.getX 10).setWidth 32).toInt = 3)
    (hs : Solo w.os pps) (harch : w.os.oss_env.env_arch = .ARCH_LINUX)
    (hl : fmap_lookup pps.pps_fd_table (.FD 3) = some fds)
    (hfid : fmap_lookup w.os.oss_fid_table fds.fds_fid = some fst)
    (hent : fst.fids_entry = .Dir_ref_entry d) (hr : Readable fst) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 (-21)) with pc := s.pc + 4 }, w, pos + 1, M⟩) := by
  rw [read_handler h, hfd]
  unfold Sys.read
  rw [SysM.bind_run, SysM.isStream_run]
  simp only [show (3 : Int).toNat = 3 from rfl, show w.isStream 3 = false from rfl, Bool.and_false,
    Bool.false_eq_true, if_false]
  rw [SysM.bind_run, sibyl_single (σ := ⟨s, w, pos, M⟩) (sibylOutcomes_read_dir hs harch hl hfid hent hr _)]
  dsimp only
  show retErr LinuxAbi.SYS_read .EISDIR c _ = _
  unfold retErr
  rw [errnoOf_EISDIR]
  dsimp only
  rw [SysM.ret_run]
  rfl

/-- `close(3)` of an open fd, with no directory handle on it -/
theorem doSyscall_close {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {pps : per_process_state dh_dir_ref} {fds : fd_state}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_close) (hfd : ((s.getX 10).setWidth 32).toInt = 3)
    (hs : Solo w.os pps) (hl : fmap_lookup pps.pps_fd_table (.FD 3) = some fds) (hdirs : w.dirs = []) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 0) with pc := s.pc + 4 },
        { w with os := { w.os with oss_pid_table :=
          ⟨[(pid1, { pps with pps_fd_table := fmap_remove pps.pps_fd_table (.FD 3) })]⟩ } },
        pos + 1, M⟩) := by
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
  simp only [show ((3 : Int) ≥ 0) = True from by simp, if_true]
  rw [SysM.bind_run, SysM.world_run]; dsimp only
  rw [hdirs]
  simp only [List.lookup_nil, show Int.toNat 3 = 3 from rfl]
  rw [SysM.bind_run, sibyl_single (σ := ⟨s, w, pos, M⟩) (sibylOutcomes_close hs hl)]
  dsimp only
  show retEv LinuxAbi.SYS_close (.Value .RV_none) c _ = _
  simp only [retEv]
  rw [SysM.ret_run]
  cases w; cases hdirs; rfl


/-! ## `openat(AT_FDCWD, "in", O_LARGEFILE)` -/

/-- the string at `a` is `in` -/
theorem readCString_in {σ : Sys} {c : Choices} {a : Nat}
    (hr : ∀ i < 3, SysM.inRegions σ.w.regions (·.r) (a + i) 1 = true)
    (h0 : (σ.mem.read (BitVec.ofNat 64 (a + 0))).toNat = 105)
    (h1 : (σ.mem.read (BitVec.ofNat 64 (a + 1))).toNat = 110)
    (h2 : (σ.mem.read (BitVec.ofNat 64 (a + 2))).toNat = 0) :
    readCString a c σ = (.ok (some inPath), σ) := by
  unfold readCString
  have e3 : LinuxAbi.PATH_MAX = 4093 + 1 + 1 + 1 := rfl
  rw [e3, readCString.go]
  rw [SysM.bind_run, readBytes_ok (hr 0 (by omega))]
  simp only [List.range_one, List.map_cons, List.map_nil, h0]
  rw [if_neg (by decide), readCString.go]
  rw [SysM.bind_run, readBytes_ok (hr 1 (by omega))]
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.zero_add, Nat.add_zero, h1]
  rw [if_neg (by decide), readCString.go]
  rw [SysM.bind_run, readBytes_ok (hr 2 (by omega))]
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, show 0 + 1 + 1 = 2 from rfl, h2]
  rw [if_pos (by decide)]
  rfl


/-- the value `retEv` returns for a SibylFS result, if it returns one -/
def retVal : error_or_value ret_value → Option Int
  | .Value .RV_none => some 0
  | .Value (.RV_num n) => some n
  | .Value (.RV_file_perm p) => some (dest_file_perm p).toNat
  | .Value _ => none
  | .Error e => (errnoOf e).map fun n => -(n : Int)

/-- the outcome of the `open` that the choice `k` picks: the run stops (unsupported) with the file
system state `os'`, or the call returns `v` with `os'` -/
inductive OpenR
  | stop (os : dh_os_state)
  | ret (v : Int) (os : dh_os_state)

def openRes (os : dh_os_state) (k : Nat) : OpenR :=
  if (escape os openCmd inPath).isSome then .stop os else
  match sibylOutcomes os openCmd with
  | [] => .stop os
  | x :: xs =>
    match ((x :: xs)[k % (xs.length + 1)]?).getD x with
    | none => .stop os
    | some (ev, os1) => match retVal ev with
      | some v => .ret v os1
      | none => .stop os1

/-- what the `open` does with the choice `k` -/
def OpenStep (s : State) (w : World) (pos : Nat) (M : Mem) (k : Nat)
    (r : Except (Finish × String) Unit × Sys) : Prop :=
  match openRes w.os k with
  | .stop os' => ∃ why σ', r = (.error (.unsupported LinuxAbi.SYS_openat, why), σ') ∧ σ'.w.os = os' ∧
      σ'.w.out = w.out ∧ σ'.w.err = w.err
  | .ret v os' => ∃ pk, r = (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 v) with pc := s.pc + 4 },
      { w with os := os', picks := pk }, pos + 1, M⟩)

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

theorem doSyscall_openat {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem} {a : Nat}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_openat) (h10 : ((s.getX 10).setWidth 32).toInt = -100)
    (h11 : (s.getX 11).toNat = a) (h12 : (s.getX 12).toNat = 0x8000)
    (hr : ∀ i < 3, SysM.inRegions w.regions (·.r) (a + i) 1 = true)
    (h0 : (M.read (BitVec.ofNat 64 (a + 0))).toNat = 105)
    (h1 : (M.read (BitVec.ofNat 64 (a + 1))).toNat = 110)
    (h2 : (M.read (BitVec.ofNat 64 (a + 2))).toNat = 0) :
    OpenStep s w pos M (c.next pos) (((doSyscall.run c).run).run ⟨s, w, pos, M⟩) := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_openat).lookup LinuxAbi.SYS_openat = some (do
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
      retEv LinuxAbi.SYS_openat (← fsCmd LinuxAbi.SYS_openat (.OS_OPEN (cs path) flags.toUInt32 mode) [path])) from rfl]
  simp only [ReaderT.run, StateT.run, ExceptT.run]
  unfold atPath
  rw [SysM.bind_run, SysM.bind_run, SysM.argFd_run]
  dsimp only
  rw [show BitVec.ofNat 5 (10 + 0) = 10 from rfl, h10, if_pos (show (-100 : Int) = LinuxAbi.AT_FDCWD from rfl)]
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, h11, readCString_in (σ := ⟨s, w, pos, M⟩) hr h0 h1 h2]
  dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 2) = 12 from rfl, h12]
  rw [if_pos (by decide), if_neg (by decide), if_neg (by decide)]
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show (32768 % 2 ^ 32 ^^^ 32768 % 2 ^ 32 &&& LinuxAbi.O_LARGEFILE) = 0 by decide,
    if_neg (by decide), show (0 : Nat).toUInt32 = 0 from rfl]
  unfold fsCmd
  simp only [SysM.os, show [inPath].any longName = false by decide, List.forIn_cons, List.forIn_nil,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, cs]
  rw [SysM.bind_run, SysM.bind_run, SysM.bind_run world, SysM.world_run]; dsimp only
  rw [SysM.pure_run]; dsimp only
  rw [show ty_os_command.OS_OPEN (.CS_Some inPath) 0 none = openCmd from rfl]
  unfold OpenStep openRes
  cases he : escape w.os openCmd inPath with
  | some why =>
    simp only [Option.isSome_some, if_true]
    exact ⟨why, ⟨s, w, pos, M⟩, rfl, rfl, rfl, rfl⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [SysM.bind_run, SysM.bind_run, SysM.pure_run]; dsimp only
    rw [SysM.pure_run]; dsimp only
    rw [sibyl_run]
    generalize σ0 : (⟨s, w, pos, M⟩ : Sys) = σ
    have hw : σ.w = w := by rw [← σ0]
    rw [hw]
    cases hL : sibylOutcomes w.os openCmd with
    | nil =>
      exact ⟨_, σ, rfl, by rw [hw], by rw [hw], by rw [hw]⟩
    | cons x xs =>
      obtain ⟨pk, hp⟩ := pick_eq (x := x) (xs := xs) (nr := LinuxAbi.SYS_openat) (what := "SibylFS") (c := c) (σ := σ)
      rw [hp]
      dsimp only
      have hpos : σ.pos = pos := by rw [← σ0]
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
          obtain ⟨why, e⟩ := retEv_none (nr := LinuxAbi.SYS_openat) hv c
            { σ with pos := σ.pos + 1, w := { σ.w with picks := pk, os := os1 } }
          rw [hpos] at e
          refine ⟨why, { σ with pos := pos + 1, w := { σ.w with picks := pk, os := os1 } }, ?_, rfl,
            by simp [hw], by simp [hw]⟩
          rw [← e]

end RV64.User.Env
