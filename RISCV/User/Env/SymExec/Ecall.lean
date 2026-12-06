import RISCV.User.Env.SymExec.Reset

/-!
# System calls and whole runs

* `symStep_ecall`: where the executor stops at an `ecall`, the machine traps there.
* `Rel.fresh`: a register gets a value the symbolic state does not know (a system call's result),
  held by a new variable.
* `doSyscall_tid`, `doSyscall_exit_group`: the system calls of a program that only exits.
* `Reaches`: a run from one state to states with a property, in a number of steps that does not
  depend on the fuel, so that runs chain.
-/

namespace RV64.User.Env.SymExec

open RV64.User

variable {P : Prog} {ρ : Env} {ss : SState} {s : State}

theorem symStep_ecall {rs : List Region} (h : Rel P ρ ss s) (hrs : rs = P.regions)
    (hs : symStep P ss = .ecall) : wild rs s = none ∧ step s = .error .ecall := by
  subst hrs
  unfold symStep at hs
  split at hs
  · cases hs
  · rename_i i len hfetch
    split at hs
    · cases hs
    · rename_i hreg
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hreg
      have ⟨hf, hlen⟩ := fetchSym_sound h hfetch
      split at hs
      · refine ⟨wild_none_of hf hlen (by rw [h.pc]; exact hreg.1) (by rw [h.pc]; exact hreg.2)
          (by simp [dataAccesses]), ?_⟩
        rw [step_of_fetch hf]; rfl
      · split at hs
        · split at hs <;> cases hs
        · cases hs

/-! ## A fresh variable -/

/-- every term of `ss` (and of its definitions) avoids the variables of `F` -/
def SState.avoids (ss : SState) (F : List (Nat × Term)) : Bool :=
  ss.defs.all (·.avoids F) && ss.regs.all (·.avoids F) &&
  ss.mem.all (fun w => w.addr.avoids F && w.val.avoids F && match w.blk with
    | none => true
    | some (l, o) => l.avoids F && o.avoids F && F.all (·.1 < inBase)) &&
  ss.facts.all (fun f => f.a.avoids F && f.b.avoids F) && ss.al.all (·.avoids F) &&
  ss.rf.all (·.1.avoids F)

/-- the state after a system call that sets `a0` to a value held by variable `ss.vi.length` -/
def SState.afterCall (ss : SState) : SState :=
  { ss.setReg 10 (Term.ofRef (.var ss.vi.length)) with
    pc := ss.pc + 4, vi := ss.vi ++ [⟨0, 2 ^ 64 - 1, 1⟩] }

theorem lookupF_single (v i : Nat) (x : BitVec 64) :
    lookupF [(v, Term.const x)] i = if i = v then some (Term.const x) else none := by
  unfold lookupF
  by_cases h : i = v
  · subst h; simp [List.lookup]
  · have : (i == v) = false := by simp [h]
    simp [List.lookup, this, h]

theorem lookupF_single_isNone (v i : Nat) (u : Term) : (lookupF [(v, u)] i).isNone = !(i == v) := by
  unfold lookupF
  by_cases h : i = v
  · subst h; simp [List.lookup]
  · have : (i == v) = false := by simp [h]
    simp [List.lookup, this]

theorem SState.avoids_single (ss : SState) (v : Nat) (u u' : Term) :
    ss.avoids [(v, u)] = ss.avoids [(v, u')] := by
  simp only [SState.avoids, Term.avoids, Def.avoids, lookupF_single_isNone, List.all_cons, List.all_nil]

theorem Term.eval_avoids' {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {ρ : Env} {t : Term}
    {defs : List Def} (hd : defs.all (·.avoids F) = true) (h : t.avoids F = true) :
    t.eval (gam (ρ.subst F Γ) (vals (ρ.subst F Γ) defs)) = t.eval (gam ρ (vals ρ defs)) := by
  rw [vals_avoids hd]; exact Term.eval_avoids h _

theorem Rel.fresh (h : Rel P ρ ss s) (x : BitVec 64) (hav : ss.avoids [(ss.vi.length, Term.const x)] = true)
    (hwf : ss.afterCall.wf = true) :
    Rel P (ρ.subst [(ss.vi.length, Term.const x)] (ss.Γ ρ)) ss.afterCall { s.setX 10 x with pc := s.pc + 4 } := by
  simp only [SState.avoids, Bool.and_eq_true, List.all_eq_true] at hav
  obtain ⟨⟨⟨⟨⟨hd, hr⟩, hm⟩, hf⟩, ha⟩, hrf⟩ := hav
  replace hd : ss.defs.all (·.avoids [(ss.vi.length, Term.const x)]) = true := List.all_eq_true.mpr hd
  have hdefs : ss.afterCall.defs = ss.defs := by unfold SState.afterCall; exact SState.setReg_defs _ _ _
  have ev : ∀ t : Term, t.avoids [(ss.vi.length, Term.const x)] = true →
      t.eval (ss.afterCall.Γ (ρ.subst [(ss.vi.length, Term.const x)] (ss.Γ ρ))) = t.eval (ss.Γ ρ) := by
    intro t ht
    simp only [SState.Γ, hdefs]
    exact Term.eval_avoids' hd ht
  have hv : ∀ Γ, (ρ.subst [(ss.vi.length, Term.const x)] Γ).var ss.vi.length = x := by
    intro Γ; simp [Env.subst, lookupF_single]
  refine ⟨hwf, ?_, h.known, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v hi
    simp only [SState.afterCall, SState.setReg_vi] at hi
    by_cases e : i = ss.vi.length
    · subst e
      simp at hi
      subst hi
      rw [hv]
      exact ⟨Nat.zero_le _, by show x.toNat ≤ 2 ^ 64 - 1; have := x.isLt; omega, Nat.mod_one _⟩
    · have hi' : ss.vi[i]? = some v := by
        rcases Nat.lt_or_ge i ss.vi.length with h' | h'
        · rwa [List.getElem?_append_left h'] at hi
        · rw [List.getElem?_append_right h'] at hi
          have : i - ss.vi.length ≠ 0 := by omega
          simp [List.getElem?_cons, this] at hi
      have hvar : (ρ.subst [(ss.vi.length, Term.const x)] (ss.Γ ρ)).var i = ρ.var i := by
        simp [Env.subst, lookupF_single, e]
      rw [hvar]
      exact h.env i v hi'
  · simp [SState.afterCall, h.pc]
  · intro r
    simp only [SState.afterCall]
    by_cases r0 : r = 0
    · subst r0; simp [State.getX, SState.reg]
    by_cases r10 : r = 10
    · subst r10
      simp only [SState.reg, SState.setReg]
      simp only [show ¬((10 : BitVec 5) = 0) from by decide, if_false]
      show (s.setX 10 x).getX 10 = _
      rw [State.getX_setX_self s 10 x (by decide)]
      have hl := (SState.wf_parts h.wf).len
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set, hl,
        show (10 : BitVec 5).toNat < 32 from by decide, if_true, Option.getD_some]
      simp [Term.eval_ofRef, SState.Γ, gam, hv]
    · have e1 : (({ s.setX 10 x with pc := s.pc + 4 } : State)).getX r = s.getX r := by
        show (s.setX 10 x).getX r = s.getX r
        exact State.getX_setX_ne s 10 r x r10
      rw [e1, h.regs r]
      have e2 : ({ ss.setReg 10 (Term.ofRef (.var ss.vi.length)) with
          pc := ss.pc + 4, vi := ss.vi ++ [⟨0, 2 ^ 64 - 1, 1⟩] } : SState).reg r = ss.reg r := by
        simp only [SState.reg, SState.setReg, r0, if_false]
        simp only [show ¬((10 : BitVec 5) = 0) from by decide, if_false]
        have : ¬ (10 = r.toNat) := fun e => r10 (BitVec.eq_of_toNat_eq (by simpa using e.symm))
        simp [List.getD_eq_getElem?_getD, List.getElem?_set, this]
      rw [e2]
      symm
      apply ev
      by_cases r0' : r = 0
      · exact absurd r0' r0
      simp only [SState.reg, r0, if_false, List.getD_eq_getElem?_getD]
      cases e : ss.regs[r.toNat]? with
      | none => rfl
      | some t => exact hr t (List.mem_of_getElem? e)
  · show s.mem = _
    rw [h.mem]
    have : ss.afterCall.mem = ss.mem := by unfold SState.afterCall; exact SState.setReg_mem _ _ _
    rw [this]
    have key : ∀ ws : List Wr, (∀ w ∈ ws, (w.addr.avoids [(ss.vi.length, Term.const x)] = true ∧
        w.val.avoids [(ss.vi.length, Term.const x)] = true) ∧ (match w.blk with
          | none => true
          | some (l, o) => l.avoids [(ss.vi.length, Term.const x)] && o.avoids [(ss.vi.length, Term.const x)] &&
              [(ss.vi.length, Term.const x)].all (·.1 < inBase)) = true) →
        evalMem (ss.afterCall.Γ (ρ.subst [(ss.vi.length, Term.const x)] (ss.Γ ρ))) ρ.mem ws =
          evalMem (ss.Γ ρ) ρ.mem ws := by
      intro ws
      induction ws with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hw
        have h1 := hw w (List.mem_cons_self ..)
        rw [evalMem_cons', evalMem_cons', ih (fun w' h' => hw w' (List.mem_cons_of_mem _ h'))]
        have h2 := h1.2
        apply Wr.layer_eq (w := w) (w' := w) _ (ev _ h1.1.1) rfl (ev _ h1.1.2)
        · cases e : w.blk with
          | none => trivial
          | some p =>
            rw [e] at h2
            simp only [Bool.and_eq_true] at h2
            exact ⟨ev _ h2.1.1, ev _ h2.1.2⟩
        · intro hs i
          cases e : w.blk with
          | none => rw [e] at hs; cases hs
          | some p =>
            rw [e] at h2
            simp only [Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq] at h2
            simp only [inByte8, SState.Γ, gam, Env.subst, lookupF_single]
            rw [if_neg (by omega)]
    exact (key ss.mem hm).symm
  · intro f hfa
    have : ss.afterCall.facts = ss.facts := by unfold SState.afterCall; exact SState.setReg_facts _ _ _
    rw [this] at hfa
    have := hf f hfa
    rw [ev _ this.1, ev _ this.2]
    exact h.facts f hfa
  · intro t ht
    have : ss.afterCall.al = ss.al := by unfold SState.afterCall; exact SState.setReg_al _ _ _
    rw [this] at ht
    rw [ev _ (ha t ht)]
    exact h.al t ht
  · intro f hfa
    have : ss.afterCall.rf = ss.rf := by unfold SState.afterCall; exact SState.setReg_rf _ _ _
    rw [this] at hfa
    rw [ev _ (hrf f hfa)]
    exact h.rf f hfa

/-! ## The system calls of a program that only exits -/

theorem doSyscall_tid {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address) :
    ∃ (p : Nat) (w' : World) (pos' : Nat),
      ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
        (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 p) with pc := s.pc + 4 }, w', pos', M⟩) ∧
      w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧ w'.regions = w.regions := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_set_tid_address).lookup LinuxAbi.SYS_set_tid_address =
      some (do SysM.ret (← tid)) from rfl]
  cases hp : w.pid with
  | some p =>
    refine ⟨p, w, pos, ?_, rfl, rfl, rfl, rfl⟩
    sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, tid, SysM.world_run, SysM.ret, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet]
    simp [hp, ReaderT.pure, StateT.pure, StateT.map, StateT.modifyGet, ReaderT.bind, StateT.bind,
      SysM.choice_run, SysM.modifyWorld_run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.pure] <;> rfl
  | none =>
    refine ⟨1 + c.next pos % (2 ^ 31 - 1), { w with pid := some (1 + c.next pos % (2 ^ 31 - 1)) },
      pos + 1, ?_, rfl, rfl, rfl, rfl⟩
    sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, tid, SysM.world_run, SysM.ret, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, SysM.choice_run, SysM.modifyWorld_run, read, MonadReader.read,
      ReaderT.read, set, MonadStateOf.set, StateT.set]
    simp [hp, ReaderT.pure, StateT.pure, StateT.map, StateT.modifyGet, ReaderT.bind, StateT.bind,
      SysM.choice_run, SysM.modifyWorld_run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.pure] <;> rfl

theorem doSyscall_exit_group {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_exit_group) :
    ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
      (.error (.exit ((s.getX 10).toNat % 256).toUInt8, "exit_group"), ⟨s, w, pos, M⟩) := by
  rw [doSyscall_run h]
  rfl

/-! ## Runs that chain -/

/-- From `s` (with world `w`, choice position `pos` and memory table `M`), the machine reaches a
state with property `Q`, in a number of steps that does not depend on the fuel. -/
def Reaches (c : Choices) (s : State) (w : World) (pos : Nat) (M : Mem)
    (Q : State → World → Nat → Mem → Prop) : Prop :=
  ∃ n s' w' pos' M', (∀ fuel, runIO (fuel + n) s w c pos M = runIO fuel s' w' c pos' M') ∧ Q s' w' pos' M'

theorem Reaches.refl {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem}
    {Q : State → World → Nat → Mem → Prop} (h : Q s w pos M) : Reaches c s w pos M Q :=
  ⟨0, s, w, pos, M, fun _ => rfl, h⟩

theorem Reaches.trans {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem}
    {Q R : State → World → Nat → Mem → Prop} (h1 : Reaches c s w pos M Q)
    (h2 : ∀ s' w' pos' M', Q s' w' pos' M' → Reaches c s' w' pos' M' R) : Reaches c s w pos M R := by
  obtain ⟨n1, s1, w1, p1, M1, e1, q1⟩ := h1
  obtain ⟨n2, s2, w2, p2, M2, e2, q2⟩ := h2 s1 w1 p1 M1 q1
  refine ⟨n1 + n2, s2, w2, p2, M2, fun fuel => ?_, q2⟩
  rw [show fuel + (n1 + n2) = (fuel + n2) + n1 by omega, e1, e2]

theorem Reaches.mono {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem}
    {Q R : State → World → Nat → Mem → Prop} (h : Reaches c s w pos M Q)
    (hQR : ∀ s' w' pos' M', Q s' w' pos' M' → R s' w' pos' M') : Reaches c s w pos M R := by
  obtain ⟨n, s1, w1, p1, M1, e, q⟩ := h
  exact ⟨n, s1, w1, p1, M1, e, hQR _ _ _ _ q⟩

/-- A symbolic state: related, with the memory table read as the state's memory and the world's
regions those of the program. -/
def Sym (P : Prog) (ρ : Env) (ss : SState) (s : State) (w : World) (M : Mem) : Prop :=
  w.regions = P.regions ∧ Rel P ρ ss s ∧ s.mem = M.read

theorem Reaches.sym {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) {k n : Nat} {ss' : SState} {why : Option String}
    (hr : symRun P k ss = (n, ss', why)) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ Sym P ρ ss' s' w' M') := by
  obtain ⟨hrs, hrel, hM⟩ := h
  obtain ⟨s', M', e, hrel', hM'⟩ := symRun_ok (c := c) (pos := pos) hrs k ss s M n ss' why hrel hM hr
  exact ⟨n, s', w, pos, M', e, rfl, rfl, hrs, hrel', hM'⟩

/-- `set_tid_address`: `a0` gets the thread id, a new variable. -/
theorem Reaches.tid {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address))
    (hav : ss.avoids [(ss.vi.length, Term.const 0)] = true) (hwf : ss.afterCall.wf = true) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧
      ∃ ρ', Sym P ρ' ss.afterCall s' w' M') := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  obtain ⟨p, w', pos', hsys, hos, hout, herr, hreg⟩ := doSyscall_tid (c := c) (pos := pos) (w := w) (M := M) e17
  refine ⟨1, _, w', pos', M, fun fuel => runIO_ecall hw hst hsys, hos, hout, herr,
    _, by rw [hreg]; exact hrs, hrel.fresh (BitVec.ofInt 64 p) (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf, ?_⟩
  show (s.setX 10 (BitVec.ofInt 64 p)).mem = _
  unfold State.setX; split <;> exact hM

/-- `exit_group` with a known status. -/
theorem exit_done {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)) {k : BitVec 64}
    (h10 : ss.reg 10 = Term.const k) (fuel : Nat) :
    runIO (fuel + 1) s w c pos M = .done w (.exit (k.toNat % 256).toUInt8) "exit_group" := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_exit_group := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = k := by rw [hrel.regs, h10, Term.eval_const]
  rw [runIO_ecall_done hw hst (doSyscall_exit_group (c := c) (pos := pos) (w := w) (M := M) e17), e10]

end RV64.User.Env.SymExec
