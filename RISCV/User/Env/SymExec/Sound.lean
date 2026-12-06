import RISCV.User.Env.SymExec.Step

/-!
# Soundness of the symbolic step: the parts

`Rel P ρ ss s`: the machine state `s` is the symbolic state `ss` in the environment `ρ`. This file
proves that what the executor decides holds of every such `s`: the instruction it fetches
(`fetchSym_sound`), branch outcomes (`decideBranch_sound`) and access checks (`accessOk_sound`).
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- the values of the references in `ss`, given `ρ` -/
def SState.Γ (ρ : Env) (ss : SState) : Ref → BitVec 64 := gam ρ (vals ρ ss.defs)

structure Rel (P : Prog) (ρ : Env) (ss : SState) (s : State) : Prop where
  wf : ss.wf = true
  env : EnvOk ρ ss.vi
  known : Known P ρ.mem
  pc : s.pc = ss.pc
  regs : ∀ r, s.getX r = (ss.reg r).eval (ss.Γ ρ)
  mem : s.mem = evalMem (ss.Γ ρ) ρ.mem ss.mem
  facts : ∀ f ∈ ss.facts, evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res
  al : ∀ t ∈ ss.al, (t.eval (ss.Γ ρ)).toNat % 16 = 0
  rf : ∀ f ∈ ss.rf, f.2.1 ≤ (f.1.eval (ss.Γ ρ)).toNat ∧ (f.1.eval (ss.Γ ρ)).toNat ≤ f.2.2

/-! ## Well-formedness -/

structure WfParts (ss : SState) : Prop where
  len : ss.regs.length = 32
  regs : ∀ t ∈ ss.regs, t.wf ss.defs.length
  mem : ∀ w ∈ ss.mem, w.wf ss.defs.length
  facts : ∀ f ∈ ss.facts, f.wf ss.defs.length
  al : ∀ t ∈ ss.al, t.wf ss.defs.length
  rf : ∀ f ∈ ss.rf, f.1.wf ss.defs.length

theorem SState.wf_parts {ss : SState} (h : ss.wf = true) : WfParts ss := by
  simp only [SState.wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem SState.reg_wf {ss : SState} (h : ss.wf = true) (r : BitVec 5) : (ss.reg r).wf ss.defs.length := by
  have hp := SState.wf_parts h
  unfold SState.reg
  split
  · simp
  · rw [List.getD_eq_getElem?_getD]
    cases e : ss.regs[r.toNat]? with
    | none => simp
    | some t => exact hp.regs t (List.mem_of_getElem? e)

theorem Fact.wf_parts {N : Nat} {f : Fact} (h : f.wf N = true) : f.a.wf N ∧ f.b.wf N := by
  simp only [Fact.wf, Bool.and_eq_true] at h; exact h

/-! ## Constants in memory and the fetch -/

theorem readConst_sound {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s)
    {a c : BitVec 64} {n : Nat} (hc : readConst P ss a n = some c) : readLE s.mem a n = c := by
  have hp := SState.wf_parts h.wf
  unfold readConst at hc
  split at hc
  · rename_i t d' e
    have := readSym_sound h.known h.env ss.mem (Term.const a) n ss.defs d' t hp.mem (by simp) e
    rw [h.mem]
    have e2 := this.2.2
    rw [Term.eval_of_asConst hc, Term.eval_const] at e2
    exact e2.symm
  · cases hc

theorem setWidth_16_64 (x : BitVec 16) : (x.setWidth 64).setWidth 16 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem read16_of_const {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s)
    {a c : BitVec 64} (hc : readConst P ss a 2 = some c) : s.read16 a = c.setWidth 16 := by
  rw [← readConst_sound h hc, ← read16_eq, setWidth_16_64]

theorem fetchSym_sound {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s)
    {i : Instr} {len : BitVec 64} (hf : fetchSym P ss = some (i, len)) :
    fetch s = some (i, len) ∧
      len.toNat = (if (s.read16 s.pc).extractLsb' 0 2 = 3#2 then 4 else 2) := by
  unfold fetchSym at hf
  cases h1 : readConst P ss ss.pc 2 with
  | none => simp [h1] at hf
  | some c =>
    have e1 := read16_of_const h h1
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hf
    unfold fetch
    rw [h.pc, e1]
    simp only []
    by_cases ht : (c.setWidth 16).extractLsb' 0 2 = 3#2
    · simp only [ht, if_true, BitVec.ofNat_eq_ofNat] at hf ⊢
      cases h2 : readConst P ss (ss.pc + 2#64) 2 with
      | none => simp [h2] at hf
      | some c2 =>
        simp only [h2, Option.bind_some] at hf
        rw [read16_of_const h h2]
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hf
        obtain ⟨i', hi', rfl, rfl⟩ := hf
        simp [hi']
    · simp only [ht, if_false] at hf ⊢
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hf
      obtain ⟨i', hi', rfl, rfl⟩ := hf
      simp [hi']

/-! ## Branches -/

theorem decideBranch_sound {vi : List VarInfo} {defs : List Def} {facts : List Fact}
    {Γ : Ref → BitVec 64} (hb : BoundsOk vi defs Γ)
    (hf : ∀ f ∈ facts, evalBranch f.op (f.a.eval Γ) (f.b.eval Γ) = f.res)
    {op : BrOp} {a b : Term} {res : Bool} (h : decideBranch vi defs facts op a b = some res) :
    evalBranch op (a.eval Γ) (b.eval Γ) = res := by
  unfold decideBranch at h
  split at h
  · rename_i x y hx hy
    cases h; rw [Term.eval_of_asConst hx, Term.eval_of_asConst hy]
  split at h
  · rename_i f hfind
    cases h
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have := hf f (List.mem_of_find?_eq_some hfind)
    rw [h1, h2, h3] at this
    exact this
  -- the equality tests: `a - b` constant, or its range avoids the multiples of `2^64`
  have eqcase : ∀ (e : Bool), (match (a.sub b).asConst with
      | some k => some (if k = 0 then e else !e)
      | none =>
        if (termRange vi defs (a.sub b)).2 < ((termRange vi defs (a.sub b)).1 / 2 ^ 64 + 1) * 2 ^ 64 ∧
          (termRange vi defs (a.sub b)).1 / 2 ^ 64 * 2 ^ 64 < (termRange vi defs (a.sub b)).1
        then some (!e) else none) = some res →
      res = if a.eval Γ = b.eval Γ then e else !e := by
    intro e he
    split at he
    · rename_i k hk
      have ev := Term.eval_of_asConst hk Γ
      rw [Term.eval_sub] at ev
      cases he
      have : (a.eval Γ = b.eval Γ) ↔ k = 0 := by
        constructor
        · intro e'; rw [e', BitVec.sub_self] at ev; exact ev.symm
        · intro e'; subst e'; grind
      by_cases hk0 : k = 0 <;> simp_all
    · split at he
      · rename_i hr
        cases he
        have hR := termRange_sound hb (a.sub b)
        have ht := toNat_eval Γ (a.sub b)
        generalize termRange vi defs (a.sub b) = R at hR hr
        have hne : a.eval Γ ≠ b.eval Γ := by
          intro e
          rw [Term.eval_sub, e, BitVec.sub_self] at ht
          simp only [BitVec.toNat_zero, Int.natCast_zero] at ht
          have hlo := Int.ediv_mul_le R.1 (by decide : (2 : Int) ^ 64 ≠ 0)
          have q := Int.emod_def (Term.ival Γ (a.sub b)) (2 ^ 64)
          omega
        simp [hne]
      · cases he
  -- unsigned comparisons: both ranges in `[0, 2^64)` and apart
  have ltcase : ∀ (e : Bool), (if 0 ≤ (termRange vi defs a).1 ∧ (termRange vi defs a).2 < 2 ^ 64 ∧
        0 ≤ (termRange vi defs b).1 ∧ (termRange vi defs b).2 < 2 ^ 64 then
      if (termRange vi defs a).2 < (termRange vi defs b).1 then some e
      else if (termRange vi defs b).2 ≤ (termRange vi defs a).1 then some (!e) else none
      else none) = some res → res = if (a.eval Γ).toNat < (b.eval Γ).toNat then e else !e := by
    intro e he
    split at he
    · rename_i hr
      have hA := termRange_sound hb a
      have hB := termRange_sound hb b
      have ea := toNat_eval_of_range hA hr.1 (by omega)
      have eb := toNat_eval_of_range hB hr.2.2.1 (by omega)
      split at he
      · cases he
        have : (a.eval Γ).toNat < (b.eval Γ).toNat := by omega
        simp [this]
      · split at he
        · cases he
          have : ¬ (a.eval Γ).toNat < (b.eval Γ).toNat := by omega
          simp [this]
        · cases he
    · cases he
  cases op
  · have := eqcase true h; subst this; by_cases e : a.eval Γ = b.eval Γ <;> simp [evalBranch, e]
  · have := eqcase false h; subst this; by_cases e : a.eval Γ = b.eval Γ <;> simp [evalBranch, e]
  · cases h
  · cases h
  · have := ltcase true h; subst this
    by_cases e : (a.eval Γ).toNat < (b.eval Γ).toNat <;> simp [evalBranch, BitVec.ult, e]
  · have := ltcase false h; subst this
    by_cases e : (a.eval Γ).toNat < (b.eval Γ).toNat <;> simp [evalBranch, BitVec.ult, e]

/-! ## Access checks -/

theorem cover_of_range {rs : List Region} {perm : Region → Bool} {lo hi : Int} {n x : Nat}
    (h : regionsCover rs perm lo hi n = true) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    SysM.inRegions rs perm x n = true := inRegions_of_cover h h1 h2

theorem accessOk_sound {P : Prog} {vi : List VarInfo} {defs : List Def} {rf : List (Term × Nat × Nat)}
    {Γ : Ref → BitVec 64} (hb : BoundsOk vi defs Γ)
    (hrf : ∀ f ∈ rf, f.2.1 ≤ (f.1.eval Γ).toNat ∧ (f.1.eval Γ).toNat ≤ f.2.2)
    {perm : Region → Bool} {a : Term} {n : Nat}
    (h : accessOk P vi defs rf perm a n = true) : SysM.inRegions P.regions perm (a.eval Γ).toNat n = true := by
  unfold accessOk at h
  split at h
  · rename_i c hc; rw [Term.eval_of_asConst hc]; exact h
  · by_cases n0 : n = 0
    · simp [SysM.inRegions, n0]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · have hR := termRange_sound hb a
      have e := toNat_eval Γ a
      have h' := h
      simp only [regionsCover, Bool.and_eq_true, decide_eq_true_eq] at h'
      have h0 := h'.1.1.1
      have h1 := h'.1.1.2
      have e2 : ((a.eval Γ).toNat : Int) = a.ival Γ := by
        rw [e]; exact Int.emod_eq_of_lt (by omega) (by omega)
      exact inRegions_of_cover h (by omega) (by omega)
    · obtain ⟨f, hf, hk⟩ := List.any_eq_true.mp h
      split at hk
      · rename_i k hkc
        have ev := Term.eval_of_asConst hkc Γ
        rw [Term.eval_sub] at ev
        have ha : a.eval Γ = f.1.eval Γ + k := by rw [← ev]; grind
        have ⟨l1, l2⟩ := hrf f hf
        have hk' := hk
        simp only [regionsCover, Bool.and_eq_true, decide_eq_true_eq] at hk'
        have hnw : (f.1.eval Γ).toNat + k.toNat < 2 ^ 64 := by have := hk'.1.1.2; omega
        have hx : (a.eval Γ).toNat = (f.1.eval Γ).toNat + k.toNat := by
          rw [ha, BitVec.toNat_add, Nat.mod_eq_of_lt hnw]
        rw [hx]
        exact inRegions_of_cover hk (by push_cast; omega) (by push_cast; omega)
      · cases hk

end RV64.User.Env.SymExec
