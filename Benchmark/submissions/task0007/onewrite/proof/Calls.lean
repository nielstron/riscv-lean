import T7Fs

/-!
# The system calls of the two programs, in the model

`openat(AT_FDCWD, "out", O_WRONLY | O_CREAT | O_TRUNC | O_LARGEFILE, 0644)`, `write(3, …)` and
`close(3)`, evaluated in `SysM`.
-/

namespace Benchmark.Task0007
open RV64.User RV64.User.Env RV64.User.Env.Sibyl SysM

open Sys LinuxAbi in
def openH : SysM Unit := do
    let some path ← atPath SYS_openat 0 1 | retErr SYS_openat .ENAMETOOLONG
    let flags0 := (← argNat 2) % 2 ^ 32
    let flags := flags0 ^^^ (flags0 &&& O_LARGEFILE)
    unless flags ||| openFlagsModeled = openFlagsModeled do unsupported SYS_openat s!"open flags {flags}"
    if flags &&& O_ACCMODE = O_ACCMODE then unsupported SYS_openat "access mode 3"
    if flags &&& O_CREAT != 0 && flags &&& O_DIRECTORY != 0 then unsupported SYS_openat "E2: O_CREAT with O_DIRECTORY"
    let modeArg ← argNat 3
    let mode := if flags &&& O_CREAT ≠ 0 then some (file_perm.File_perm (modeArg % 0o10000).toUInt32) else none
    retEv SYS_openat (← fsCmd SYS_openat (.OS_OPEN (cs path) flags.toUInt32 mode) [path])

theorem openH_eq : (handlers LinuxAbi.SYS_openat).lookup LinuxAbi.SYS_openat = some openH := rfl

theorem openH_run (c : Choices) (σ : Sys) (h10 : σ.m.getX 10 = BitVec.ofInt 64 (-100))
    (h11 : σ.m.getX 11 = 66048) (h12 : σ.m.getX 12 = 0x8241) (h13 : σ.m.getX 13 = 0x1a4)
    (hpath : readCString 66048 c σ = (.ok (some outPath), σ)) :
    openH c σ = (fsCmd LinuxAbi.SYS_openat openCmd [outPath] >>= retEv LinuxAbi.SYS_openat) c σ := by
  unfold openH atPath
  have e10 : (BitVec.setWidth 32 (σ.m.getX (BitVec.ofNat 5 (10 + 0)))).toInt = LinuxAbi.AT_FDCWD := by
    rw [show BitVec.ofNat 5 (10 + 0) = 10 from rfl, h10]; decide
  simp only [bind_run, argFd_run, argNat_run, e10, ↓reduceIte, pure_run]
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, h11, show BitVec.toNat (66048 : BitVec 64) = 66048 from rfl, hpath]
  dsimp only
  rw [bind_run, argNat_run, show BitVec.ofNat 5 (10 + 2) = 12 from rfl, h12]
  dsimp only
  rw [if_pos (by decide), if_neg (by decide), if_neg (by decide)]
  rw [bind_run, argNat_run, show BitVec.ofNat 5 (10 + 3) = 13 from rfl, h13]
  dsimp only
  rw [bind_run]
  have hc : ty_os_command.OS_OPEN (cs outPath)
      (BitVec.toNat (33345 : BitVec 64) % 2 ^ 32 ^^^ BitVec.toNat (33345 : BitVec 64) % 2 ^ 32 &&& LinuxAbi.O_LARGEFILE).toUInt32
      (if (BitVec.toNat (33345 : BitVec 64) % 2 ^ 32 ^^^ BitVec.toNat (33345 : BitVec 64) % 2 ^ 32 &&& LinuxAbi.O_LARGEFILE) &&&
          LinuxAbi.O_CREAT ≠ 0 then some (file_perm.File_perm (BitVec.toNat (420 : BitVec 64) % 4096).toUInt32)
        else none) = openCmd := by
    rw [if_pos (by decide)]; rfl
  rw [hc]

theorem fsCmd_run (c : Choices) (σ : Sys) :
    fsCmd LinuxAbi.SYS_openat openCmd [outPath] false c σ =
      match escape σ.w.os openCmd outPath with
      | some why => (.error (.unsupported LinuxAbi.SYS_openat, why), σ)
      | none => sibyl LinuxAbi.SYS_openat openCmd c σ := by
  unfold fsCmd
  have hl : [outPath].any longName = false := by decide
  simp only [bind_run, SysM.os, world_run, hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.forIn_cons, List.forIn_nil]
  rw [pure_run]
  dsimp only
  cases escape σ.w.os openCmd outPath with
  | some why => rfl
  | none => rfl

theorem pick_cons {α : Type} (x : α) (xs : List α) (nr : Nat) (what : String) (c : Choices) (σ : Sys) :
    ∃ pk, pick (x :: xs) nr what c σ =
      (.ok (((x :: xs)[c.next σ.pos % (xs.length + 1)]?).getD x),
        { σ with pos := σ.pos + 1, w := { σ.w with picks := pk } }) := by
  unfold pick choice
  by_cases h : xs = [] <;>
    simp [h, bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, get,
      getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      pure, ReaderT.pure, ExceptT.pure, StateT.pure, Functor.map, StateT.map, read, readThe,
      MonadReaderOf.read, ReaderT.read, set, MonadStateOf.set, StateT.set, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet] <;>
    exact ⟨_, rfl⟩

/-- what the `openat` of the programs does, on the file system `os`, with choice `k` -/
inductive ORes
  /-- the run ends, unsupported, with this file system -/
  | unsup (os : dh_os_state)
  /-- `-errno` -/
  | err (n : Nat) (os : dh_os_state)
  /-- fd 3 -/
  | ok (os : dh_os_state)

def openRes (os : dh_os_state) (k : Nat) : ORes :=
  match escape os openCmd outPath with
  | some _ => .unsup os
  | none => match sibylOutcomes os openCmd with
    | [] => .unsup os
    | x :: xs => match ((x :: xs)[k % (xs.length + 1)]?).getD x with
      | none => .unsup os
      | some (.Error e, os1) => match errnoOf e with
        | some n => .err n os1
        | none => .unsup os1
      | some (.Value _, os1) => .ok os1

theorem errno_bound {e : error} {n : Nat} (h : errnoOf e = some n) : 0 < n ∧ n < 4096 := by
  cases e <;> simp only [errnoOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> decide

theorem openat_run {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem} (T : dir_heap_state)
    (h17 : (s.getX 17).toNat = LinuxAbi.SYS_openat) (h10 : s.getX 10 = BitVec.ofInt 64 (-100))
    (h11 : s.getX 11 = 66048) (h12 : s.getX 12 = 0x8241) (h13 : s.getX 13 = 0x1a4)
    (hpath : readCString 66048 c ⟨s, w, pos, M⟩ = (.ok (some outPath), ⟨s, w, pos, M⟩))
    (hos : w.os = os0 T) :
    match openRes w.os (c.next pos) with
    | .unsup os' => ∃ σ' why, ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
        (.error (.unsupported LinuxAbi.SYS_openat, why), σ') ∧ σ'.w.os = os' ∧ σ'.w.out = w.out ∧
        σ'.w.err = w.err
    | .err n os1 => (0 < n ∧ n < 4096) ∧ ∃ pk, ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
        (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 (-(n : Int))) with pc := s.pc + 4 },
          { w with os := os1, picks := pk }, pos + 1, M⟩)
    | .ok os1 => (∃ i, OpenFile os1 { ppsC with pps_pid_run_state := .RUNNING } 3 (.FID 1) (fstN i) i) ∧
        ∃ pk, ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
        (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 3) with pc := s.pc + 4 },
          { w with os := os1, picks := pk }, pos + 1, M⟩) := by
  rw [doSyscall_run h17, openH_eq]
  show match openRes w.os (c.next pos) with
    | .unsup os' => ∃ σ' why, openH c ⟨s, w, pos, M⟩ = _ ∧ _
    | .err n os1 => _ ∧ ∃ pk, openH c ⟨s, w, pos, M⟩ = _
    | .ok os1 => _ ∧ ∃ pk, openH c ⟨s, w, pos, M⟩ = _
  rw [openH_run c _ h10 h11 h12 h13 hpath, bind_run, fsCmd_run]
  unfold openRes
  dsimp only
  cases he : escape w.os openCmd outPath with
  | some why => exact ⟨_, why, rfl, rfl, rfl, rfl⟩
  | none =>
    dsimp only
    rw [sibyl_run]
    dsimp only
    cases hL : sibylOutcomes w.os openCmd with
    | nil => exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    | cons x xs =>
      obtain ⟨pk, hp⟩ := pick_cons x xs LinuxAbi.SYS_openat "SibylFS" c ⟨s, w, pos, M⟩
      rw [hp]
      dsimp only
      have hmem : ((x :: xs)[c.next pos % (xs.length + 1)]?).getD x ∈ sibylOutcomes w.os openCmd := by
        rw [hL]
        have : c.next pos % (xs.length + 1) < (x :: xs).length := Nat.mod_lt _ (by simp)
        rw [List.getElem?_eq_getElem this, Option.getD_some]
        exact List.getElem_mem this
      generalize ((x :: xs)[c.next pos % (xs.length + 1)]?).getD x = y at hmem ⊢
      rcases y with _ | ⟨ev, os1⟩
      · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
      · cases ev with
        | Error e =>
          dsimp only
          cases hn : errnoOf e with
          | some n =>
            refine ⟨errno_bound hn, pk, ?_⟩
            simp only [retEv, retErr, hn, ret_run]
          | none =>
            simp only [retEv, retErr, hn]
            exact ⟨_, _, rfl, rfl, rfl, rfl⟩
        | Value v =>
          rw [hos] at hmem
          obtain ⟨rfl, hof⟩ := open_value T v os1 hmem
          refine ⟨hof, pk, ?_⟩
          simp only [retEv, ret_run]
          rfl

/-! ## The path -/

def outZ : List UInt8 := [111, 117, 116, 0]

theorem readCString_out (c : Choices) (σ : Sys)
    (hr : ∀ i < 4, SysM.inRegions σ.w.regions (·.r) (66048 + i) 1 = true)
    (hb : ∀ i (h : i < 4), (σ.mem.read (BitVec.ofNat 64 (66048 + i))).toNat.toUInt8 = outZ[i]) :
    readCString 66048 c σ = (.ok (some outPath), σ) := by
  unfold readCString
  rw [show LinuxAbi.PATH_MAX = 4092 + 1 + 1 + 1 + 1 from rfl]
  have step : ∀ (fuel i : Nat) (acc : ByteSeq) (hi : i < 4),
      readCString.go 66048 (fuel + 1) i acc c σ =
        if [outZ[i]] = [0] then (.ok (some (([outZ[i]] ++ acc).reverse.dropLast)), σ)
        else readCString.go 66048 fuel (i + 1) ([outZ[i]] ++ acc) c σ := by
    intro fuel i acc hi
    rw [readCString.go, bind_run, readBytes_ok (hr i hi)]
    dsimp only
    rw [show (List.range 1).map (fun j => (σ.mem.read (BitVec.ofNat 64 (66048 + i + j))).toNat.toUInt8) =
      [outZ[i]] from by simp [← hb i hi]]
    split
    · rename_i hz
      simp only [List.cons.injEq, and_true] at hz
      simp [pure_run, hz]
    · rfl
  rw [step _ 0 [] (by decide), if_neg (by decide), step _ 1 _ (by decide), if_neg (by decide),
    step _ 2 _ (by decide), if_neg (by decide), step _ 3 _ (by decide), if_pos (by decide)]
  rfl

/-! ## `write(3, buf, len)` and `close(3)` -/

theorem doSyscall_write_file {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_write) (hfd : ((s.getX 10).setWidth 32).toInt = 3)
    (hT : WriteTarget w 3)
    (hr : SysM.inRegions w.regions (·.r) (s.getX 11).toNat (s.getX 12).toNat = true)
    (hM : s.mem = M.read) :
    ∃ p, ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 (s.getX 12).toNat) with pc := s.pc + 4 },
        wWrite w 3 ((List.range (s.getX 12).toNat).map fun i =>
            (s.mem (BitVec.ofNat 64 ((s.getX 11).toNat + i))).toNat.toUInt8), p, M⟩) := by
  rw [hM, doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_write).lookup LinuxAbi.SYS_write =
      some (do Sys.write LinuxAbi.SYS_write (← argFd 0) (← readBytes (← argNat 1) (← argNat 2))) from rfl]
  sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, argFd, argNat, arg]
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, show BitVec.ofNat 5 (10 + 2) = 12 from rfl,
    show BitVec.ofNat 5 (10 + 0) = 10 from rfl, readBytes_ok (σ := ⟨s, w, pos, M⟩) hr]
  dsimp only
  rw [hfd]
  obtain ⟨p, hp⟩ := write_run (σ := ⟨s, w, pos, M⟩) (nr := LinuxAbi.SYS_write) (c := c)
    (bs := (List.range (s.getX 12).toNat).map fun i => (M.read (BitVec.ofNat 64 ((s.getX 11).toNat + i))).toNat.toUInt8) hT
  refine ⟨p, ?_⟩
  rw [show ((3 : Nat) : Int) = 3 from rfl] at hp
  rw [hp]
  simp

theorem doSyscall_close3 {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem} {os' : dh_os_state}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_close) (hfd : ((s.getX 10).setWidth 32).toInt = 3)
    (hd : w.dirs.lookup 3 = none)
    (hc : sibylOutcomes w.os (.OS_CLOSE (.FD 3)) = [some (.Value .RV_none, os')]) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 0) with pc := s.pc + 4 }, { w with os := os' }, pos + 1, M⟩) := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_close).lookup LinuxAbi.SYS_close = some (do
      let fd ← argFd 0
      if fd ≥ 0 then
        if let some dh := (← world).dirs.lookup fd.toNat then
          let _ ← sibyl LinuxAbi.SYS_close (.OS_CLOSEDIR dh)
          modifyWorld fun w => { w with dirs := w.dirs.filter (·.1 != fd.toNat) }
      retEv LinuxAbi.SYS_close (← sibyl LinuxAbi.SYS_close (.OS_CLOSE (.FD fd.toNat)))) from rfl]
  show (do
      let fd ← argFd 0
      if fd ≥ 0 then
        if let some dh := (← world).dirs.lookup fd.toNat then
          let _ ← sibyl LinuxAbi.SYS_close (.OS_CLOSEDIR dh)
          modifyWorld fun w => { w with dirs := w.dirs.filter (·.1 != fd.toNat) }
      retEv LinuxAbi.SYS_close (← sibyl LinuxAbi.SYS_close (.OS_CLOSE (.FD fd.toNat))) : SysM Unit) c ⟨s, w, pos, M⟩ = _
  rw [bind_run, argFd_run]
  dsimp only
  rw [show BitVec.ofNat 5 (10 + 0) = 10 from rfl, hfd]
  rw [if_pos (by decide)]
  simp only [bind_run, world_run]
  rw [show (3 : Int).toNat = 3 from rfl, hd]
  simp only [pure_run]
  rw [bind_run, sibyl_single (σ := ⟨s, w, pos, M⟩) hc]
  simp only [retEv, ret_run]

end Benchmark.Task0007
