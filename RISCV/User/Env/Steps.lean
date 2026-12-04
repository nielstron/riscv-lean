import RISCV.User.Env.Frame

/-!
# Running a program step by step

Equations that advance `runIO` by one instruction or one system call, for proofs about particular
programs: an ordinary instruction (`runIO_ok`; `runIO_ok_noAccess` when it has no data access, so
the memory table stays as it is), a system call that returns (`runIO_ecall`) and one
that ends the run (`runIO_ecall_done`); and the effect of the system calls `write` to standard
output (`doSyscall_write_stdout`) and `exit` (`doSyscall_exit`).
-/

namespace RV64.User.Env

open RV64.User SysM

theorem runIO_ok {n : Nat} {s s' : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (hw : wild w.regions s = none) (hs : step s = .ok s') (hM : s.mem = M.read) :
    runIO (n + 1) s w c pos M = runIO n s' w c pos (record s s' M) := by
  have e : ({ s' with mem := (record s s' M).read } : State) = s' := by
    rw [record_read hs hM]
  simp only [runIO, hw, hs]
  rw [e]

theorem record_noAccess {s s' : State} {M : Mem} {i : Instr} {len : BitVec 64}
    (hf : fetch s = some (i, len)) (hacc : dataAccesses s i = []) : record s s' M = M := by
  unfold record; rw [hf]; simp [hacc]

/-- An instruction without data accesses: the memory table stays as it is. -/
theorem runIO_ok_noAccess {n : Nat} {s s' : State} {w : World} {c : Choices} {pos : Nat}
    {M : Mem} {i : Instr} {len : BitVec 64}
    (hw : wild w.regions s = none) (hs : step s = .ok s') (hM : s.mem = M.read)
    (hf : fetch s = some (i, len)) (hacc : dataAccesses s i = []) :
    runIO (n + 1) s w c pos M = runIO n s' w c pos M ∧ s'.mem = M.read := by
  have e := record_noAccess (s' := s') (M := M) hf hacc
  refine ⟨?_, ?_⟩
  · rw [runIO_ok hw hs hM, e]
  · rw [← record_read hs hM, e]

theorem runIO_ecall {n : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {sys : Sys} (hw : wild w.regions s = none) (hs : step s = .error .ecall)
    (hsys : ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ = (.ok (), sys)) :
    runIO (n + 1) s w c pos M = runIO n sys.m sys.w c sys.pos sys.mem := by
  simp only [runIO, hw, hs, hsys]

theorem runIO_ecall_done {n : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {sys : Sys} {f : Finish} {why : String} (hw : wild w.regions s = none)
    (hs : step s = .error .ecall)
    (hsys : ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ = (.error (f, why), sys)) :
    runIO (n + 1) s w c pos M = .done sys.w f why := by
  simp only [runIO, hw, hs, hsys]

/-! ## System calls -/

/-- unfold the system-call monad (`ReaderT` over `ExceptT` over `StateM`) -/
syntax "sysm_unfold" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| sysm_unfold [$ls,*]) =>
    `(tactic| simp only [$ls,*, bind, ReaderT.bind, StateT.bind, ExceptT.bind,
      ExceptT.bindCont, ExceptT.mk, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, pure, ReaderT.pure, ExceptT.pure, StateT.pure,
      Functor.map, StateT.map])

theorem doSyscall_run {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem} {nr : Nat}
    (h : (s.getX 17).toNat = nr) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      ((((match (handlers nr).lookup nr with
        | some h => h
        | none => unsupported nr "system call not modeled") : SysM Unit).run c).run).run
        ⟨s, w, pos, M⟩ := by
  subst h; rfl

theorem doSyscall_exit {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_exit) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.error (.exit ((s.getX 10).toNat % 256).toUInt8, "exit"), ⟨s, w, pos, M⟩) := by
  rw [doSyscall_run h]
  rfl

theorem readBytes_ok {σ : Sys} {c : Choices} {a n : Nat}
    (hr : SysM.inRegions σ.w.regions (·.r) a n = true) :
    readBytes a n c σ =
      (.ok ((List.range n).map fun i => (σ.mem.read (BitVec.ofNat 64 (a + i))).toNat.toUInt8), σ) := by
  sysm_unfold [readBytes, checkAccess, world]
  simp [hr]; rfl

theorem write_stdout {σ : Sys} {c : Choices} {nr : Nat} {bs : ByteSeq} (hs : σ.w.isStream 1 = true) :
    Sys.write nr 1 bs c σ =
      (.ok (), { σ with w := { σ.w with out := σ.w.out ++ bs },
                        m := { σ.m.setX 10 (BitVec.ofInt 64 bs.length) with pc := σ.m.pc + 4 } }) := by
  sysm_unfold [Sys.write, isStream, world]
  simp [hs]
  rfl

theorem doSyscall_write_stdout {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_write) (hfd : ((s.getX 10).setWidth 32).toInt = 1)
    (hstream : w.isStream 1 = true)
    (hr : SysM.inRegions w.regions (·.r) (s.getX 11).toNat (s.getX 12).toNat = true)
    (hM : s.mem = M.read) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 (s.getX 12).toNat) with pc := s.pc + 4 },
        { w with out := w.out ++ (List.range (s.getX 12).toNat).map fun i =>
            (s.mem (BitVec.ofNat 64 ((s.getX 11).toNat + i))).toNat.toUInt8 }, pos, M⟩) := by
  rw [hM, doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_write).lookup LinuxAbi.SYS_write =
      some (do Sys.write LinuxAbi.SYS_write (← argFd 0) (← readBytes (← argNat 1) (← argNat 2))) from rfl]
  sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, argFd, argNat, arg]
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, show BitVec.ofNat 5 (10 + 2) = 12 from rfl,
    show BitVec.ofNat 5 (10 + 0) = 10 from rfl, readBytes_ok (σ := ⟨s, w, pos, M⟩) hr]
  dsimp only
  rw [hfd, write_stdout (σ := ⟨s, w, pos, M⟩) hstream]
  simp

end RV64.User.Env
