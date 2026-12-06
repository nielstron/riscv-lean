import RISCV.User.Env.SymExec.OpSound
import RISCV.User.Env.Steps

/-!
# A symbolic step is a machine step

`symStep_ok`: if `Rel P ρ ss s` and `symStep P ss = .ok ss'`, then the machine's guard finds no
wild access at `s`, `step s` succeeds, and its result is related to `ss'`. `symRun_ok` iterates
it into an equation between `runIO` runs, of the shape the summaries of `Steps.lean` use.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-! ## Registers and the growth of the definitions -/

@[simp] theorem SState.setReg_defs (ss : SState) (r : BitVec 5) (t : Term) : (ss.setReg r t).defs = ss.defs := by
  unfold SState.setReg; split <;> rfl
@[simp] theorem SState.setReg_mem (ss : SState) (r : BitVec 5) (t : Term) : (ss.setReg r t).mem = ss.mem := by
  unfold SState.setReg; split <;> rfl
@[simp] theorem SState.setReg_vi (ss : SState) (r : BitVec 5) (t : Term) : (ss.setReg r t).vi = ss.vi := by
  unfold SState.setReg; split <;> rfl
@[simp] theorem SState.setReg_facts (ss : SState) (r : BitVec 5) (t : Term) : (ss.setReg r t).facts = ss.facts := by
  unfold SState.setReg; split <;> rfl
@[simp] theorem SState.setReg_al (ss : SState) (r : BitVec 5) (t : Term) : (ss.setReg r t).al = ss.al := by
  unfold SState.setReg; split <;> rfl
@[simp] theorem SState.setReg_rf (ss : SState) (r : BitVec 5) (t : Term) : (ss.setReg r t).rf = ss.rf := by
  unfold SState.setReg; split <;> rfl

theorem regs_setReg {Γ : Ref → BitVec 64} {s : State} {ss : SState} (hl : ss.regs.length = 32)
    (hr : ∀ r, s.getX r = (ss.reg r).eval Γ) (rd : BitVec 5) (t : Term) (v : BitVec 64)
    (hv : t.eval Γ = v) : ∀ r, (s.setX rd v).getX r = ((ss.setReg rd t).reg r).eval Γ := by
  intro r
  rw [State.getX_setX]
  unfold SState.setReg SState.reg
  by_cases h0 : r = 0
  · simp [h0]
  · by_cases hrd : rd = 0
    · subst hrd; simp only [h0, if_false, if_true]
      have := hr r; unfold SState.reg at this; simp only [h0, if_false] at this; exact this
    · simp only [h0, hrd, if_false]
      by_cases e : r = rd
      · subst e
        simp only [if_true]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by have := r.isLt; omega)]
        simp [hv]
      · simp only [e, if_false]
        have hne : rd.toNat ≠ r.toNat := fun x => e (BitVec.eq_of_toNat_eq x).symm
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
        have := hr r; unfold SState.reg at this; simp only [h0, if_false] at this; exact this

section
variable {P : Prog} {ρ : Env} {ss : SState} {s : State}

theorem Rel.eval_old (_h : Rel P ρ ss s) {d' : List Def} (hg : Grows ss.defs d') {t : Term}
    (ht : t.wf ss.defs.length) : t.eval (gam ρ (vals ρ d')) = t.eval (ss.Γ ρ) :=
  Term.eval_grows ρ hg ht

theorem Rel.regs_old (h : Rel P ρ ss s) {d' : List Def} (hg : Grows ss.defs d') :
    ∀ r, s.getX r = (ss.reg r).eval (gam ρ (vals ρ d')) := fun r => by
  rw [h.eval_old hg (SState.reg_wf h.wf r)]; exact h.regs r

theorem Rel.mem_old (h : Rel P ρ ss s) {d' : List Def} (hg : Grows ss.defs d') :
    s.mem = evalMem (gam ρ (vals ρ d')) ρ.mem ss.mem := by
  rw [evalMem_grows ρ hg ss.mem (SState.wf_parts h.wf).mem]; exact h.mem

/-- A related state, from the parts that change. -/
theorem Rel.next {ss' : SState} {s' : State} (h : Rel P ρ ss s) (hwf : ss'.wf = true)
    (hvi : ss'.vi = ss.vi) (hg : Grows ss.defs ss'.defs) (hfa : ss'.facts = ss.facts)
    (hal : ss'.al = ss.al) (hrf : ss'.rf = ss.rf) (hpc : s'.pc = ss'.pc)
    (hregs : ∀ r, s'.getX r = (ss'.reg r).eval (ss'.Γ ρ))
    (hmem : s'.mem = evalMem (ss'.Γ ρ) ρ.mem ss'.mem) : Rel P ρ ss' s' where
  wf := hwf
  env := hvi ▸ h.env
  known := h.known
  pc := hpc
  regs := hregs
  mem := hmem
  facts := fun f hf => by
    rw [hfa] at hf
    have hw := Fact.wf_parts ((SState.wf_parts h.wf).facts f hf)
    simp only [SState.Γ]
    rw [h.eval_old hg hw.1, h.eval_old hg hw.2]
    exact h.facts f hf
  al := fun t ht => by
    rw [hal] at ht
    simp only [SState.Γ]
    rw [h.eval_old hg ((SState.wf_parts h.wf).al t ht)]
    exact h.al t ht
  rf := fun f hf => by
    rw [hrf] at hf
    simp only [SState.Γ]
    rw [h.eval_old hg ((SState.wf_parts h.wf).rf f hf)]
    exact h.rf f hf

/-- The common case: register `rd` gets the value `v` of the term `t`, defined in `d'`. -/
theorem Rel.wr (h : Rel P ρ ss s) {rd : BitVec 5} {d' : List Def} {t : Term} {v : BitVec 64}
    (hr : ReadOk ρ ss.defs d' t v) (len : BitVec 64)
    (hwf : ({ ({ ss with defs := d' }.setReg rd t) with pc := ss.pc + len } : SState).wf = true) :
    Rel P ρ { ({ ss with defs := d' }.setReg rd t) with pc := ss.pc + len } ((s.setX rd v).next len) := by
  obtain ⟨hg, ht, hv⟩ := hr
  apply h.next hwf (by simp) (by simpa using hg) (by simp) (by simp) (by simp)
  · simp [h.pc]
  · intro r
    simp only [State.getX_next, SState.Γ, SState.setReg_defs]
    exact regs_setReg (ss := { ss with defs := d' }) (SState.wf_parts h.wf).len (h.regs_old hg) rd t v hv r
  · simp only [State.next_mem, State.setX_mem, SState.Γ, SState.setReg_defs, SState.setReg_mem]
    exact h.mem_old hg

end

/-! ## Data accesses -/

theorem wild_none_of {rs : List Region} {s : State} {i : Instr} {len : BitVec 64}
    (hf : fetch s = some (i, len))
    (hlen : len.toNat = (if (s.read16 s.pc).extractLsb' 0 2 = 3#2 then 4 else 2))
    (h2 : SysM.inRegions rs (·.x) s.pc.toNat 2 = true)
    (hl : SysM.inRegions rs (·.x) s.pc.toNat len.toNat = true)
    (hok : ∀ acc ∈ dataAccesses s i, SysM.inRegions rs acc.perm acc.addr acc.size = true) :
    wild rs s = none := by
  unfold wild
  simp only [h2, Bool.not_true, Bool.false_eq_true, if_false]
  rw [hlen] at hl
  simp only [hl, Bool.not_true, Bool.false_eq_true, if_false, hf]
  rw [List.findSome?_eq_none_iff]
  intro a ha
  simp [hok a ha]


/-! ## One instruction -/

theorem ReadOk.trans' {ρ : Env} {d0 d1 d2 : List Def} {t : Term} {v : BitVec 64} (g : Grows d0 d1)
    (h : ReadOk ρ d1 d2 t v) : ReadOk ρ d0 d2 t v := ⟨g.trans h.1, h.2.1, h.2.2⟩

section
variable {P : Prog} {ρ : Env} {ss : SState} {s : State}

theorem Rel.reg_eval (h : Rel P ρ ss s) (r : BitVec 5) : (ss.reg r).eval (gam ρ (vals ρ ss.defs)) = s.getX r :=
  (h.regs r).symm

theorem Rel.mem' (h : Rel P ρ ss s) : s.mem = evalMem (gam ρ (vals ρ ss.defs)) ρ.mem ss.mem := h.mem

theorem Rel.bounds (h : Rel P ρ ss s) : BoundsOk ss.vi ss.defs (gam ρ (vals ρ ss.defs)) :=
  boundsOk ρ ss.vi ss.defs h.env

/-- the address term of a load or store -/
theorem Rel.addr_eval (h : Rel P ρ ss s) (rs1 : BitVec 5) (imm : BitVec 12) :
    ((ss.reg rs1).addK (imm.signExtend 64)).eval (gam ρ (vals ρ ss.defs)) = s.getX rs1 + imm.signExtend 64 := by
  rw [Term.eval_addK, h.reg_eval]

theorem Rel.same {ss' : SState} {s' : State} (h : Rel P ρ ss s) (hwf : ss'.wf = true)
    (hvi : ss'.vi = ss.vi) (hd : ss'.defs = ss.defs) (hfa : ss'.facts = ss.facts)
    (hal : ss'.al = ss.al) (hrf : ss'.rf = ss.rf) (hpc : s'.pc = ss'.pc)
    (hregs : ∀ r, s'.getX r = (ss'.reg r).eval (ss.Γ ρ))
    (hmem : s'.mem = evalMem (ss.Γ ρ) ρ.mem ss'.mem) : Rel P ρ ss' s' :=
  h.next hwf hvi (by rw [hd]; exact Grows.refl _) hfa hal hrf hpc
    (by simp only [SState.Γ, hd]; exact hregs) (by simp only [SState.Γ, hd]; exact hmem)


theorem execSym_ok (h : Rel P ρ ss s) {i : Instr} {len : BitVec 64} {ss' : SState}
    (he : execSym P ss i len = .ok ss') (hwf : ss'.wf = true) :
    (∀ acc ∈ dataAccesses s i, SysM.inRegions P.regions acc.perm acc.addr acc.size = true) ∧
      ∃ s', exec i len s = .ok s' ∧ Rel P ρ ss' s' := by
  have hp := SState.wf_parts h.wf
  have hrw := SState.reg_wf h.wf
  cases i with
  | lui rd imm =>
    unfold execSym at he; dsimp only at he; cases he
    exact ⟨by simp [dataAccesses], _, rfl, h.wr (ReadOk.same (by simp) (by simp)) len hwf⟩
  | auipc rd imm =>
    unfold execSym at he; dsimp only at he; cases he
    exact ⟨by simp [dataAccesses], _, rfl, h.wr (ReadOk.same (by simp) (by simp [h.pc])) len hwf⟩
  | jal rd off =>
    unfold execSym at he; dsimp only at he; cases he
    refine ⟨by simp [dataAccesses], _, rfl, ?_⟩
    apply h.same hwf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [h.pc])
    · intro r
      simp only [State.getX_pc]
      rw [h.pc]
      exact regs_setReg hp.len h.regs rd _ _ (by simp) r
    · simp [h.mem]
  | jalr rd rs1 imm =>
    unfold execSym at he; dsimp only at he
    split at he
    · rename_i t ht
      cases he
      refine ⟨by simp [dataAccesses], _, rfl, ?_⟩
      have e := Term.eval_of_asConst ht (gam ρ (vals ρ ss.defs))
      rw [h.addr_eval] at e
      apply h.same hwf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [e])
      · intro r
        simp only [State.getX_pc]
        rw [h.pc]
        exact regs_setReg hp.len h.regs rd _ _ (by simp) r
      · simp [h.mem]
    · cases he
  | branch op rs1 rs2 off =>
    unfold execSym at he; dsimp only at he
    have hd := fun res (hres : decideBranch ss.vi ss.defs ss.facts op (ss.reg rs1) (ss.reg rs2) = some res) =>
      decideBranch_sound h.bounds h.facts hres
    split at he
    · rename_i hres
      cases he
      have := hd true hres
      rw [h.reg_eval, h.reg_eval] at this
      refine ⟨by simp [dataAccesses], _, by simp only [exec, this, if_true]; rfl, ?_⟩
      exact h.same hwf rfl rfl rfl rfl rfl (by simp [h.pc]) h.regs h.mem
    · rename_i hres
      cases he
      have := hd false hres
      rw [h.reg_eval, h.reg_eval] at this
      refine ⟨by simp [dataAccesses], _, by simp only [exec, this]; rfl, ?_⟩
      exact h.same hwf rfl rfl rfl rfl rfl (by simp [h.pc]) h.regs h.mem
    · cases he
  | load op rd rs1 imm =>
    unfold execSym at he; dsimp only at he
    split at he
    · cases he
    · rename_i hacc
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hacc
      have hreg := accessOk_sound h.bounds h.rf hacc
      rw [h.addr_eval] at hreg
      split at he
      · rename_i t d1 hread
        cases he
        refine ⟨by simp only [dataAccesses, List.mem_singleton, forall_eq]; exact hreg, _, rfl, ?_⟩
        have r1 := readSym_sound h.known h.env ss.mem _ (ldSize op) ss.defs d1 t hp.mem
          (Term.wf_addK _ (hrw rs1)) hread
        rw [h.addr_eval, ← h.mem'] at r1
        have r2 := loadT_ok (vi := ss.vi) h.env s op (s.getX rs1 + imm.signExtend 64) r1.2.1 r1.2.2
        exact h.wr (ReadOk.trans' r1.1 r2) len hwf
      · cases he
  | store op rs1 rs2 imm =>
    unfold execSym at he; dsimp only at he
    split at he
    · cases he
    · rename_i hacc
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hacc
      have hreg := accessOk_sound h.bounds h.rf hacc
      rw [h.addr_eval] at hreg
      cases he
      refine ⟨by simp only [dataAccesses, List.mem_singleton, forall_eq]; exact hreg, _, rfl, ?_⟩
      apply h.same hwf rfl rfl rfl rfl rfl (by simp [storeValue_pc, h.pc])
      · intro r; simp only [State.getX_next, storeValue_getX]; exact h.regs r
      · simp only [State.next_mem, store_eq, evalMem_cons, SState.Γ]
        rw [wbytes_prune _ _ _ _ _ _ (by cases op <;> decide), h.addr_eval, h.reg_eval, ← h.mem']
  | opImm o rd rs1 imm =>
    unfold execSym at he; dsimp only at he; cases he
    refine ⟨by simp [dataAccesses], _, rfl, ?_⟩
    have := opImmT_ok h.env h.al o imm (hrw rs1)
    rw [h.reg_eval] at this
    exact h.wr this len hwf
  | shiftImm o rd rs1 sh =>
    unfold execSym at he; dsimp only at he; cases he
    refine ⟨by simp [dataAccesses], _, rfl, ?_⟩
    have := shiftT_ok h.env o sh (hrw rs1)
    rw [h.reg_eval] at this
    exact h.wr this len hwf
  | shiftImmW o rd rs1 sh =>
    unfold execSym at he; dsimp only at he; cases he
    refine ⟨by simp [dataAccesses], _, rfl, ?_⟩
    have := allocS_ok (vi := ss.vi) (defs := ss.defs) h.env (d := .shW o sh (ss.reg rs1)) (by simp [Def.wf, Def.args, hrw rs1])
    simp only [Def.eval, h.reg_eval] at this
    exact h.wr this len hwf
  | op o rd rs1 rs2 =>
    unfold execSym at he; dsimp only at he; cases he
    refine ⟨by simp [dataAccesses], _, rfl, ?_⟩
    have := opT_ok h.env o (hrw rs1) (hrw rs2)
    rw [h.reg_eval, h.reg_eval] at this
    exact h.wr this len hwf
  | unary o rd rs1 =>
    unfold execSym at he; dsimp only at he; cases he
    refine ⟨by simp [dataAccesses], _, rfl, ?_⟩
    have := allocS_ok (vi := ss.vi) (defs := ss.defs) h.env (d := .un o (ss.reg rs1)) (by simp [Def.wf, Def.args, hrw rs1])
    simp only [Def.eval, h.reg_eval] at this
    exact h.wr this len hwf
  | fence =>
    unfold execSym at he; dsimp only at he; cases he
    exact ⟨by simp [dataAccesses], _, rfl, h.same hwf rfl rfl rfl rfl rfl (by simp [h.pc]) h.regs h.mem⟩
  | fencei =>
    unfold execSym at he; dsimp only at he; cases he
    exact ⟨by simp [dataAccesses], _, rfl, h.same hwf rfl rfl rfl rfl rfl (by simp [h.pc]) h.regs h.mem⟩
  | _ => unfold execSym at he; dsimp only at he; cases he

end


/-! ## The step and runs -/

theorem symStep_ok {P : Prog} {ρ : Env} {ss ss' : SState} {s : State} {rs : List Region}
    (h : Rel P ρ ss s) (hrs : rs = P.regions) (hs : symStep P ss = .ok ss') :
    wild rs s = none ∧ ∃ s', step s = .ok s' ∧ Rel P ρ ss' s' := by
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
      · cases hs
      · split at hs
        · rename_i ss1 he
          split at hs
          · rename_i hwf
            cases hs
            have ⟨hacc, s', hex, hrel⟩ := execSym_ok h he hwf
            refine ⟨wild_none_of hf hlen (by rw [h.pc]; exact hreg.1) (by rw [h.pc]; exact hreg.2) hacc,
              s', by rw [step_of_fetch hf]; exact hex, hrel⟩
          · cases hs
        · cases hs

theorem symRun_ok {P : Prog} {ρ : Env} {w : World} {c : Choices} {pos : Nat} (hrs : w.regions = P.regions) :
    ∀ (k : Nat) (ss : SState) (s : State) (M : Mem) (n : Nat) (ss' : SState) (why : Option String),
      Rel P ρ ss s → s.mem = M.read → symRun P k ss = (n, ss', why) →
      ∃ s' M', (∀ fuel, runIO (fuel + n) s w c pos M = runIO fuel s' w c pos M') ∧
        Rel P ρ ss' s' ∧ s'.mem = M'.read
  | 0, ss, s, M, n, ss', why, h, hM, hr => by
    simp only [symRun, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, -⟩ := hr
    exact ⟨s, M, fun _ => rfl, h, hM⟩
  | k + 1, ss, s, M, n, ss', why, h, hM, hr => by
    simp only [symRun] at hr
    split at hr
    · rename_i ss1 hs
      obtain ⟨hw, s1, hst, h1⟩ := symStep_ok h hrs hs
      have hM1 : s1.mem = (record s s1 M).read := (record_read hst hM).symm
      generalize hq : symRun P k ss1 = q at hr
      obtain ⟨n1, ss2, why2⟩ := q
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, -⟩ := hr
      obtain ⟨s', M', e, hrel, hm⟩ := symRun_ok hrs k ss1 s1 _ n1 ss2 why2 h1 hM1 hq
      refine ⟨s', M', fun fuel => ?_, hrel, hm⟩
      rw [show fuel + (n1 + 1) = (fuel + n1) + 1 by omega, runIO_ok hw hst hM]
      exact e fuel
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, -⟩ := hr
      exact ⟨s, M, fun _ => rfl, h, hM⟩
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, -⟩ := hr
      exact ⟨s, M, fun _ => rfl, h, hM⟩

end RV64.User.Env.SymExec
