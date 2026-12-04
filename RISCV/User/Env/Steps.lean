import RISCV.User.Call
import RISCV.User.Env.Frame

/-!
# Running a program step by step

Equations that advance `runIO` by one instruction or one system call, for proofs about particular
programs: an ordinary instruction (`runIO_ok`; `runIO_ok_noAccess` when it has no data access, so
the memory table stays as it is), a system call that returns (`runIO_ecall`) and one
that ends the run (`runIO_ecall_done`); and the effect of the system calls `write` to standard
output and standard error (`doSyscall_write_stdout`, `doSyscall_write_stderr`), `read` from
standard input (`doSyscall_read_stdin`, `read_stdin_eof`; every read length is possible,
`stream_read_any`) and `exit` (`doSyscall_exit`). Writes to a stream append, so consecutive writes
are seen as one write of their concatenation.
-/

namespace RV64.User.Env

open RV64.User SysM Sibyl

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

theorem write_stderr {σ : Sys} {c : Choices} {nr : Nat} {bs : ByteSeq} (hs : σ.w.isStream 2 = true) :
    Sys.write nr 2 bs c σ =
      (.ok (), { σ with w := { σ.w with err := σ.w.err ++ bs },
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

theorem doSyscall_write_stderr {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_write) (hfd : ((s.getX 10).setWidth 32).toInt = 2)
    (hstream : w.isStream 2 = true)
    (hr : SysM.inRegions w.regions (·.r) (s.getX 11).toNat (s.getX 12).toNat = true)
    (hM : s.mem = M.read) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 (s.getX 12).toNat) with pc := s.pc + 4 },
        { w with err := w.err ++ (List.range (s.getX 12).toNat).map fun i =>
            (s.mem (BitVec.ofNat 64 ((s.getX 11).toNat + i))).toNat.toUInt8 }, pos, M⟩) := by
  rw [hM, doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_write).lookup LinuxAbi.SYS_write =
      some (do Sys.write LinuxAbi.SYS_write (← argFd 0) (← readBytes (← argNat 1) (← argNat 2))) from rfl]
  sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, argFd, argNat, arg]
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, show BitVec.ofNat 5 (10 + 2) = 12 from rfl,
    show BitVec.ofNat 5 (10 + 0) = 10 from rfl, readBytes_ok (σ := ⟨s, w, pos, M⟩) hr]
  dsimp only
  rw [hfd, write_stderr (σ := ⟨s, w, pos, M⟩) hstream]
  simp

/-! ## Evaluating system-call code

`SysM` code runs as a function of the choice stream and the system-call state; these equations
evaluate it one primitive at a time. -/

namespace SysM

theorem bind_run {α β : Type} (x : SysM α) (f : α → SysM β) (c : Choices) (σ : Sys) :
    (x >>= f) c σ = match x c σ with
      | (.ok a, σ') => f a c σ'
      | (.error e, σ') => (.error e, σ') := by
  sysm_unfold [ReaderT.run]
  rcases x c σ with ⟨_ | _, _⟩ <;> rfl
theorem pure_run {α : Type} (a : α) (c : Choices) (σ : Sys) : (pure a : SysM α) c σ = (.ok a, σ) := rfl
theorem world_run (c : Choices) (σ : Sys) : world c σ = (.ok σ.w, σ) := rfl
theorem isStream_run (fd : Nat) (c : Choices) (σ : Sys) : isStream fd c σ = (.ok (σ.w.isStream fd), σ) := rfl
theorem choice_run (c : Choices) (σ : Sys) :
    choice c σ = (.ok (c.next σ.pos), { σ with pos := σ.pos + 1 }) := rfl
theorem modifyWorld_run (f : World → World) (c : Choices) (σ : Sys) :
    modifyWorld f c σ = (.ok (), { σ with w := f σ.w }) := rfl
theorem ret_run (v : Int) (c : Choices) (σ : Sys) :
    ret v c σ = (.ok (), { σ with m := { σ.m.setX 10 (BitVec.ofInt 64 v) with pc := σ.m.pc + 4 } }) := rfl
theorem checkAccess_run {perm : Region → Bool} {a n : Nat} (c : Choices) (σ : Sys)
    (h : SysM.inRegions σ.w.regions perm a n = true) : checkAccess perm a n c σ = (.ok (), σ) := by
  unfold checkAccess; rw [bind_run, world_run]; simp only [h]; rfl
theorem writeBytes_run {a : Nat} {bs : ByteSeq} (c : Choices) (σ : Sys)
    (h : SysM.inRegions σ.w.regions (·.w) a bs.length = true) :
    writeBytes a bs c σ =
      (.ok (), let M := (bs.zipIdx).foldl (fun M (b, i) => M.write (a + i) b) σ.mem
               { σ with mem := M, m := { σ.m with mem := M.read } }) := by
  unfold writeBytes; rw [bind_run, checkAccess_run c σ h]; rfl
theorem argFd_run (i : Nat) (c : Choices) (σ : Sys) :
    argFd i c σ = (.ok ((σ.m.getX (BitVec.ofNat 5 (10 + i))).setWidth 32).toInt, σ) := rfl
theorem argNat_run (i : Nat) (c : Choices) (σ : Sys) :
    argNat i c σ = (.ok (σ.m.getX (BitVec.ofNat 5 (10 + i))).toNat, σ) := rfl

end SysM

/-! ## Reading standard input -/

/-- the memory table after writing `bs` at `a` -/
def Mem.writeAll (M : Mem) (a : Nat) (bs : ByteSeq) : Mem :=
  (bs.zipIdx).foldl (fun M (b, i) => M.write (a + i) b) M

theorem read_stdin {σ : Sys} {c : Choices} {nr buf count : Nat} (hs : σ.w.isStream 0 = true)
    (hc : count ≠ 0) (ha : σ.w.stdin ≠ [])
    (hr : SysM.inRegions σ.w.regions (·.w) buf
      (c.next σ.pos % Nat.min count σ.w.stdin.length + 1) = true) :
    let n := c.next σ.pos % Nat.min count σ.w.stdin.length + 1
    let M' := σ.mem.writeAll buf (σ.w.stdin.take n)
    Sys.read nr 0 buf count c σ =
      (.ok (), { σ with mem := M', pos := σ.pos + 1,
                        w := { σ.w with stdin := σ.w.stdin.drop n },
                        m := { ({ σ.m with mem := M'.read } : State).setX 10 (BitVec.ofInt 64 n) with
                               pc := σ.m.pc + 4 } }) := by
  intro n M'
  have hl : (σ.w.stdin.take n).length = n := by
    have hpos := List.length_pos_iff.mpr ha
    have hm : 0 < Nat.min count σ.w.stdin.length ∧ Nat.min count σ.w.stdin.length ≤ σ.w.stdin.length := by
      simp only [Nat.min_def]; split <;> omega
    have := Nat.mod_lt (c.next σ.pos) hm.1
    simp only [List.length_take, n]; omega
  unfold Sys.read
  rw [bind_run, isStream_run]; dsimp only
  simp only [Int.toNat_zero, hs, decide_true, Bool.true_and, ↓reduceIte, Int.le_refl, ne_eq,
    not_true_eq_false]
  rw [bind_run, world_run]; dsimp only
  simp only [hc, decide_false, Bool.false_or, List.length_eq_zero_iff, ha, ↓reduceIte,
    Bool.false_eq_true]
  rw [bind_run, choice_run]; dsimp only
  rw [bind_run, writeBytes_run]
  rotate_left
  · show inRegions σ.w.regions (·.w) buf (List.take n σ.w.stdin).length = true
    rw [hl]; exact hr
  dsimp only
  rw [bind_run, modifyWorld_run]; dsimp only
  rw [ret_run]
  rfl

/-- At the end of standard input, or for a read of 0 bytes, `read` returns 0 and reads no
choice. -/
theorem read_stdin_eof {σ : Sys} {c : Choices} {nr buf count : Nat} (hs : σ.w.isStream 0 = true)
    (h : count = 0 ∨ σ.w.stdin = []) :
    Sys.read nr 0 buf count c σ =
      (.ok (), { σ with m := { σ.m.setX 10 (BitVec.ofInt 64 0) with pc := σ.m.pc + 4 } }) := by
  unfold Sys.read
  rw [bind_run, isStream_run]; dsimp only
  simp only [Int.toNat_zero, hs, decide_true, Bool.true_and, ↓reduceIte, Int.le_refl, ne_eq,
    not_true_eq_false]
  rw [bind_run, world_run]; dsimp only
  have : (decide (count = 0) || decide (σ.w.stdin.length = 0)) = true := by
    rcases h with h | h <;> simp [h]
  rw [if_pos this, ret_run]

/-- Every read length is possible: for `0 < n ≤ min count (available bytes)`, the choice value
`n - 1` makes `read` return `n` (with `read_stdin`). -/
theorem stream_read_any {count avail n : Nat} (h0 : 0 < n) (hn : n ≤ Nat.min count avail) :
    (n - 1) % Nat.min count avail + 1 = n := by
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- `read(0, buf, count)` from the registers, when standard input has bytes left. -/
theorem doSyscall_read_stdin {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_read) (hfd : ((s.getX 10).setWidth 32).toInt = 0)
    (hs : w.isStream 0 = true) (hc : (s.getX 12).toNat ≠ 0) (ha : w.stdin ≠ [])
    (hr : SysM.inRegions w.regions (·.w) (s.getX 11).toNat
      (c.next pos % Nat.min (s.getX 12).toNat w.stdin.length + 1) = true) :
    let n := c.next pos % Nat.min (s.getX 12).toNat w.stdin.length + 1
    let M' := M.writeAll (s.getX 11).toNat (w.stdin.take n)
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ ({ s with mem := M'.read } : State).setX 10 (BitVec.ofInt 64 n) with
                   pc := s.pc + 4 },
                { w with stdin := w.stdin.drop n }, pos + 1, M'⟩) := by
  intro n M'
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_read).lookup LinuxAbi.SYS_read =
      some (do Sys.read LinuxAbi.SYS_read (← argFd 0) (← argNat 1) (← argNat 2)) from rfl]
  show (argFd 0 >>= fun fd => argNat 1 >>= fun b => argNat 2 >>= fun k =>
    Sys.read LinuxAbi.SYS_read fd b k) c ⟨s, w, pos, M⟩ = _
  rw [SysM.bind_run, SysM.argFd_run]; dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 1) = 11 from rfl, show BitVec.ofNat 5 (10 + 2) = 12 from rfl,
    show BitVec.ofNat 5 (10 + 0) = 10 from rfl, hfd]
  exact read_stdin (σ := ⟨s, w, pos, M⟩) hs hc ha hr

/-- A `write` to standard output in a run, with the address and the count known: the output is
read from the memory table. -/
theorem runIO_write_stdout {n : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {a : BitVec 64} {k : Nat} (hw : wild w.regions s = none) (hs : step s = .error .ecall)
    (h : (s.getX 17).toNat = LinuxAbi.SYS_write) (hfd : ((s.getX 10).setWidth 32).toInt = 1)
    (h11 : s.getX 11 = a) (h12 : s.getX 12 = BitVec.ofNat 64 k) (hk : k < 2 ^ 64)
    (hstream : w.isStream 1 = true)
    (hr : SysM.inRegions w.regions (·.r) a.toNat k = true) (hM : s.mem = M.read) :
    runIO (n + 1) s w c pos M =
      runIO n { s.setX 10 (BitVec.ofInt 64 k) with pc := s.pc + 4 }
        { w with out := w.out ++ (List.range k).map fun i =>
            (M.read (BitVec.ofNat 64 (a.toNat + i))).toNat.toUInt8 } c pos M := by
  have hr' : SysM.inRegions w.regions (·.r) (s.getX 11).toNat (s.getX 12).toNat = true := by
    rw [h11, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact hr
  rw [runIO_ecall hw hs (doSyscall_write_stdout h hfd hstream hr' hM)]
  simp only [h11, h12, hM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- `read(0, buf, count)` from the registers, at the end of standard input. -/
theorem doSyscall_read_stdin_eof {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_read) (hfd : ((s.getX 10).setWidth 32).toInt = 0)
    (hs : w.isStream 0 = true) (he : w.stdin = []) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 0) with pc := s.pc + 4 }, w, pos, M⟩) := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_read).lookup LinuxAbi.SYS_read =
      some (do Sys.read LinuxAbi.SYS_read (← argFd 0) (← argNat 1) (← argNat 2)) from rfl]
  show (argFd 0 >>= fun fd => argNat 1 >>= fun b => argNat 2 >>= fun k =>
    Sys.read LinuxAbi.SYS_read fd b k) c ⟨s, w, pos, M⟩ = _
  rw [SysM.bind_run, SysM.argFd_run]; dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [SysM.bind_run, SysM.argNat_run]; dsimp only
  rw [show BitVec.ofNat 5 (10 + 0) = 10 from rfl, hfd]
  exact read_stdin_eof (σ := ⟨s, w, pos, M⟩) hs (.inr he)

/-- A `read` from standard input in a run, with the address and the count known, before its end:
the run goes on with some number `m` of bytes read, `0 < m ≤ count`, written to the buffer. -/
theorem runIO_read_stdin {F : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {r : RunResult} {a : BitVec 64} {k : Nat} (hw : wild w.regions s = none)
    (hs : step s = .error .ecall)
    (h : (s.getX 17).toNat = LinuxAbi.SYS_read) (hfd : ((s.getX 10).setWidth 32).toInt = 0)
    (h11 : s.getX 11 = a) (h12 : s.getX 12 = BitVec.ofNat 64 k) (hk0 : 0 < k) (hk : k < 2 ^ 64)
    (h0 : w.isStream 0 = true) (ha : w.stdin ≠ [])
    (hr : SysM.inRegions w.regions (·.w) a.toNat k = true)
    (hmono : ∀ m ≤ k, SysM.inRegions w.regions (·.w) a.toNat k = true →
      SysM.inRegions w.regions (·.w) a.toNat m = true)
    (cont : ∀ (m : Nat) (s' : State), 0 < m → m ≤ k → m ≤ w.stdin.length → s'.pc = s.pc + 4 →
      s'.getX 10 = BitVec.ofNat 64 m → (∀ q : BitVec 5, q ≠ 10 → s'.getX q = s.getX q) →
      s'.mem = (M.writeAll a.toNat (w.stdin.take m)).read →
      runIO F s' { w with stdin := w.stdin.drop m } c (pos + 1) (M.writeAll a.toNat (w.stdin.take m))
        = r) :
    runIO (F + 1) s w c pos M = r := by
  have hkk : (s.getX 12).toNat = k := by rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hlen : 0 < w.stdin.length := List.length_pos_iff.mpr ha
  have hmin : 0 < Nat.min k w.stdin.length := Nat.lt_min.mpr ⟨hk0, hlen⟩
  have hm := Nat.mod_lt (c.next pos) hmin
  have hle : c.next pos % Nat.min k w.stdin.length + 1 ≤ Nat.min k w.stdin.length := by omega
  have hr' : SysM.inRegions w.regions (·.w) (s.getX 11).toNat
      (c.next pos % Nat.min (s.getX 12).toNat w.stdin.length + 1) = true := by
    rw [hkk, h11]; exact hmono _ (Nat.le_trans hle (Nat.min_le_left _ _)) hr
  rw [runIO_ecall hw hs (doSyscall_read_stdin h hfd h0 (by omega) ha hr')]
  simp only [hkk, h11]
  apply cont
  · omega
  · exact Nat.le_trans hle (Nat.min_le_left _ _)
  · exact Nat.le_trans hle (Nat.min_le_right _ _)
  · rfl
  · rw [State.getX_mk_x, State.getX_setX_self _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    rw [Int.ofNat_mod_ofNat]
    generalize c.next pos % Nat.min k w.stdin.length = q
    omega
  · intro q hq
    rw [State.getX_mk_x, State.getX_setX_ne _ _ _ _ hq, State.getX_mk_x]
  · simp

end RV64.User.Env
