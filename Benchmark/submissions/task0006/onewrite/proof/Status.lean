import RISCV.User.Env.SymExec.BlockFilter
import RISCV.User.Env.Task

/-!
# Runs whose exit status is a function of standard input

Generic lemmas on top of the symbolic executor (`RISCV/User/Env/SymExec`), for programs that read
standard input and write to standard output and exit with what they compute from it (adapted
from the task0005 proof, where nothing is written):

* `Reaches.tidIO`: `set_tid_address`, keeping standard input;
* `exit_doneT`: `exit_group` with a status the executor holds as a term;
* `gam_atom`: the value of an atom is its definition's value;
* `ExitsWith img o f`: on every valid input and for every choice of the environment, `img` exits
  with status `f stdin`, having written `o stdin` to standard output and nothing to standard
  error, and leaving the file system as it was; `obligation_of_exitsWith`: two such programs with
  the same `o` and `f` may replace each other.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- `set_tid_address` changes neither standard input nor the file system. -/
theorem doSyscall_tid_stdin {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address) :
    ∃ (p : Nat) (w' : World) (pos' : Nat),
      ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
        (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 p) with pc := s.pc + 4 }, w', pos', M⟩) ∧
      w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧ w'.regions = w.regions ∧
      w'.stdin = w.stdin := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_set_tid_address).lookup LinuxAbi.SYS_set_tid_address =
      some (do SysM.ret (← tid)) from rfl]
  cases hp : w.pid with
  | some p =>
    refine ⟨p, w, pos, ?_, rfl, rfl, rfl, rfl, rfl⟩
    sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, tid, SysM.world_run, SysM.ret, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet]
    simp [hp, ReaderT.pure, StateT.pure, StateT.map, StateT.modifyGet, ReaderT.bind, StateT.bind,
      SysM.choice_run, SysM.modifyWorld_run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.pure] <;> rfl
  | none =>
    refine ⟨1 + c.next pos % (2 ^ 31 - 1), { w with pid := some (1 + c.next pos % (2 ^ 31 - 1)) },
      pos + 1, ?_, rfl, rfl, rfl, rfl, rfl⟩
    sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, tid, SysM.world_run, SysM.ret, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, SysM.choice_run, SysM.modifyWorld_run, read, MonadReader.read,
      ReaderT.read, set, MonadStateOf.set, StateT.set]
    simp [hp, ReaderT.pure, StateT.pure, StateT.map, StateT.modifyGet, ReaderT.bind, StateT.bind,
      SysM.choice_run, SysM.modifyWorld_run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.pure] <;> rfl

/-- `set_tid_address`: `a0` gets the thread id, a new variable; standard input stays. -/
theorem Reaches.tidIO {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address))
    (hav : ss.avoids [(ss.vi.length, Term.const 0)] = true) (hwf : ss.afterCall.wf = true) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧
      w'.stdin = w.stdin ∧ ∃ ρ', Sym P ρ' ss.afterCall s' w' M') := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  obtain ⟨p, w', pos', hsys, hos, hout, herr, hreg, hin⟩ :=
    doSyscall_tid_stdin (c := c) (pos := pos) (w := w) (M := M) e17
  refine ⟨1, _, w', pos', M, fun fuel => runIO_ecall hw hst hsys, hos, hout, herr, hin,
    _, by rw [hreg]; exact hrs,
    hrel.fresh (BitVec.ofInt 64 p) (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf, ?_⟩
  show (s.setX 10 (BitVec.ofInt 64 p)).mem = _
  unfold State.setX; split <;> exact hM

/-- `exit_group` with the status the executor holds in `a0`, whatever term it is. -/
theorem exit_doneT {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)) (fuel : Nat) :
    runIO (fuel + 1) s w c pos M =
      .done w (.exit (((ss.reg 10).eval (ss.Γ ρ)).toNat % 256).toUInt8) "exit_group" := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_exit_group := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = (ss.reg 10).eval (ss.Γ ρ) := hrel.regs 10
  rw [runIO_ecall_done hw hst (doSyscall_exit_group (c := c) (pos := pos) (w := w) (M := M) e17), e10]

/-- The value of atom `j` is the value of its definition. -/
theorem gam_atom (ρ : Env) {defs : List Def} {j : Nat} {d : Def} (hd : defs[j]? = some d)
    (hw : d.wf j = true) : gam ρ (vals ρ defs) (.atom j) = d.eval (gam ρ (vals ρ defs)) ρ.mem := by
  have hj : j < defs.length := by
    rcases Nat.lt_or_ge j defs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hd; cases hd
  have hg : Grows (defs.take (j + 1)) defs := ⟨defs.drop (j + 1), (List.take_append_drop _ _).symm⟩
  obtain ⟨zs, hz⟩ := vals_grows ρ hg
  have ht : defs.take (j + 1) = defs.take j ++ [d] := by
    rw [List.take_succ, hd]; rfl
  rw [ht, vals_append] at hz
  have hl : (vals ρ (defs.take j)).length = j := by
    rw [vals_length, List.length_take]; omega
  show (vals ρ defs).getD j 0 = _
  rw [hz, List.append_assoc, Def.eval_append ρ _ _ (by rw [hl]; exact hw)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hl]

/-- A fact recorded in a related state holds. -/
theorem SymIO.fact {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State} {w : World}
    {M : Mem} (h : SymIO P ρ ss ipos s w M) {f : Fact} (hf : f ∈ ss.facts) :
    evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res :=
  h.1.2.1.facts f hf

/-- runs of the executor chained, for a state related without input -/
theorem Sym.path {c : Choices} {P : Prog} {ρ : Env} {a b : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ a s w M) (hp : SymPath P a b) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ Sym P ρ b s' w' M') := by
  induction hp generalizing s M with
  | refl => exact Reaches.refl ⟨rfl, rfl, h⟩
  | step hr _ ih =>
    refine (Reaches.sym (c := c) (pos := pos) h hr).trans ?_
    rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
    exact ih h1

end RV64.User.Env.SymExec

namespace RV64.User.Env

/-- On every valid input and for every choice of the environment, `img` exits with status
`f stdin`, having written `o stdin` to standard output and nothing to standard error, and leaving
the file system as it was. -/
def ExitsWith (img : Image) (o : ByteSeq → ByteSeq) (f : ByteSeq → UInt8) : Prop :=
  ∀ wi, wi.Valid → ∀ c, ∃ k wd, runImage img wi c k = .done wd (.exit (f wi.stdin)) "exit_group" ∧
    wd.os = (initWorld img wi).os ∧ wd.out = o wi.stdin ∧ wd.err = []

theorem initWorld_os_img (A B : Image) (wi : WorldInput) : (initWorld A wi).os = (initWorld B wi).os :=
  rfl

/-- Two programs that write the same function of their input and exit with the same function of
it may replace each other. -/
theorem obligation_of_exitsWith {B B' : Image} {o : ByteSeq → ByteSeq} {f : ByteSeq → UInt8}
    (hB : ExitsWith B o f) (hB' : ExitsWith B' o f) : Obligation B B' := by
  apply obligation_of_fixed
  intro wi hv _
  refine ⟨⟨view (initWorld B wi).os, o wi.stdin, [], .exit (f wi.stdin)⟩, ?_, fun c => ?_⟩
  · obtain ⟨k, wd, e, hos, hout, herr⟩ := hB wi hv ⟨fun _ => 0⟩
    exact ⟨⟨fun _ => 0⟩, k, by rw [e]; simp only [Observe, hos, hout, herr]⟩
  · obtain ⟨k, wd, e, hos, hout, herr⟩ := hB' wi hv c
    refine ⟨k, ?_⟩
    rw [e]; simp only [Observe, hos, hout, herr, initWorld_os_img B' B]

end RV64.User.Env
