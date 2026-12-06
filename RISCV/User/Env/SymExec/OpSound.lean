import RISCV.User.Env.SymExec.Sound

/-!
# Soundness of the executor's operations

Each of `opImmT`, `shiftT`, `opT` and `loadT` returns a term whose value is what the machine
computes (`ReadOk`, as for loads).
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-! ## Low four bits -/

theorem toNat_mod16_mul {c x : BitVec 64} (hc : c.toNat % 16 = 0) : (c * x).toNat % 16 = 0 := by
  rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  obtain ⟨q, hq⟩ : ∃ q, c.toNat = 16 * q := ⟨c.toNat / 16, by omega⟩
  rw [hq, Nat.mul_assoc, Nat.mul_mod_right]

theorem toNat_and15 (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

theorem evalTs_mod16 (Γ : Ref → BitVec 64) :
    ∀ ts : List (Ref × BitVec 64), (ts.all fun p => p.2 &&& 15#64 == 0) →
      (evalTs Γ ts).toNat % 16 = 0
  | [], _ => by simp [evalTs]
  | (r, c) :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hc : c.toNat % 16 = 0 := by rw [← toNat_and15, h.1]; rfl
    have h1 := toNat_mod16_mul (x := Γ r) hc
    have h2 := evalTs_mod16 Γ ts h.2
    simp only [evalTs, BitVec.toNat_add]
    omega

theorem coeffs16_sound (Γ : Ref → BitVec 64) {t : Term} (h : coeffs16 t = true) :
    (t.eval Γ).toNat % 16 = t.k.toNat % 16 := by
  have := evalTs_mod16 Γ t.ts h
  simp only [Term.eval, BitVec.toNat_add]
  omega

theorem residue_sound {Γ : Ref → BitVec 64} {al : List Term}
    (hal : ∀ u ∈ al, (u.eval Γ).toNat % 16 = 0) {t : Term} {r : BitVec 64}
    (h : residue al t = some r) : t.eval Γ &&& 15#64 = r := by
  unfold residue at h
  split at h
  · rename_i hc
    cases h
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and15, toNat_and15, coeffs16_sound Γ hc]
  · obtain ⟨u, hu, e⟩ := List.exists_of_findSome?_eq_some h
    have hu0 := hal u hu
    dsimp only at e
    split at e
    · rename_i hc
      cases e
      have := coeffs16_sound Γ hc
      simp only [Term.eval_sub, BitVec.toNat_sub] at this
      apply BitVec.eq_of_toNat_eq
      rw [toNat_and15, toNat_and15]
      have := (u.eval Γ).isLt
      omega
    · split at e
      · rename_i _ hc
        cases e
        have := coeffs16_sound Γ hc
        simp only [Term.eval_add, BitVec.toNat_add] at this
        apply BitVec.eq_of_toNat_eq
        rw [toNat_and15, toNat_and15]
        omega
      · cases e

/-! ## The operations -/

section
variable {ρ : Env} {vi : List VarInfo} {defs : List Def}

theorem ReadOk.same {defs : List Def} {t : Term} {v : BitVec 64} (ht : t.wf defs.length)
    (hv : t.eval (gam ρ (vals ρ defs)) = v) : ReadOk ρ defs defs t v :=
  ⟨Grows.refl _, ht, hv⟩

theorem allocS_ok (henv : EnvOk ρ vi) {d : Def} (hd : d.wf defs.length) :
    ReadOk ρ defs (allocS vi d defs).2 (allocS vi d defs).1 (d.eval (gam ρ (vals ρ defs)) ρ.mem) :=
  allocS_sound ρ henv (show allocS vi d defs = ((allocS vi d defs).1, (allocS vi d defs).2) from rfl) hd

theorem andi_low (v m r : BitVec 64) (hm : m &&& ~~~15#64 = 0) (hr : v &&& 15#64 = r) :
    v &&& m = r &&& m := by
  subst hr; bv_decide

theorem andi_align (v r : BitVec 64) (hr : v &&& 15#64 = r) : v &&& (-16#64) = v + -r := by
  subst hr; bv_decide

theorem opImmT_ok (henv : EnvOk ρ vi) {al : List Term}
    (hal : ∀ u ∈ al, (u.eval (gam ρ (vals ρ defs))).toNat % 16 = 0)
    (o : IOp) (imm : BitVec 12) {a : Term} (ha : a.wf defs.length) :
    ReadOk ρ defs (opImmT vi al o imm a defs).2 (opImmT vi al o imm a defs).1
      (evalOpImm o imm (a.eval (gam ρ (vals ρ defs)))) := by
  have hd : (Def.opImm o imm a).wf defs.length := by simp [Def.wf, Def.args, ha]
  have gen := allocS_ok henv hd
  simp only [Def.eval] at gen
  unfold opImmT
  split
  · exact ReadOk.same (Term.wf_addK _ ha) (by simp [evalOpImm, RV64.addi, BitVec.add_eq])
  · dsimp only
    split
    · rename_i r hr
      have hres := residue_sound hal hr
      split
      · rename_i hm
        exact ReadOk.same (by simp) (by
          simp only [Term.eval_const, evalOpImm, RV64.andi, BitVec.and_eq]
          exact (andi_low _ _ _ hm hres).symm)
      · split
        · rename_i _ hm
          exact ReadOk.same (Term.wf_addK _ ha) (by
            simp only [Term.eval_addK, evalOpImm, RV64.andi, BitVec.and_eq, hm]
            exact (andi_align _ _ hres).symm)
        · exact gen
    · exact gen
  · exact gen

theorem shiftT_ok (henv : EnvOk ρ vi) (o : ShOp) (sh : BitVec 6) {a : Term} (ha : a.wf defs.length) :
    ReadOk ρ defs (shiftT vi o sh a defs).2 (shiftT vi o sh a defs).1
      (evalShift o sh (a.eval (gam ρ (vals ρ defs)))) := by
  have hd : (Def.sh o sh a).wf defs.length := by simp [Def.wf, Def.args, ha]
  have gen := allocS_ok henv hd
  simp only [Def.eval] at gen
  unfold shiftT
  split
  · exact ReadOk.same (Term.wf_scale _ ha) (by
      simp only [Term.eval_scale, evalShift, RV64.slli, BitVec.shiftLeft_eq',
        BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm])
  · exact gen

theorem opT_ok (henv : EnvOk ρ vi) (o : ROp) {a b : Term} (ha : a.wf defs.length) (hb : b.wf defs.length) :
    ReadOk ρ defs (opT vi o a b defs).2 (opT vi o a b defs).1
      (evalOp o (a.eval (gam ρ (vals ρ defs))) (b.eval (gam ρ (vals ρ defs)))) := by
  have hd : (Def.op o a b).wf defs.length := by simp [Def.wf, Def.args, ha, hb]
  have gen := allocS_ok henv hd
  simp only [Def.eval] at gen
  unfold opT
  split
  · exact ReadOk.same (Term.wf_add ha hb) (by simp [evalOp, RV64.add])
  · exact ReadOk.same (Term.wf_sub ha hb) (by simp [evalOp, RV64.sub])
  · split
    · rename_i c _ hc
      exact ReadOk.same (Term.wf_scale _ hb) (by
        simp [evalOp, RV64.mul, Term.eval_of_asConst hc, BitVec.mul_comm])
    · rename_i c hc _
      exact ReadOk.same (Term.wf_scale _ ha) (by
        simp [evalOp, RV64.mul, Term.eval_of_asConst hc])
    · exact gen
  · exact gen

theorem setWidth_setWidth_64 {k : Nat} (hk : k ≤ 64) (x : BitVec k) : (x.setWidth 64).setWidth k = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem loadT_ok (henv : EnvOk ρ vi) (s : State) (op : LdOp) (addr : BitVec 64) {t : Term}
    (ht : t.wf defs.length) (hv : t.eval (gam ρ (vals ρ defs)) = readLE s.mem addr (ldSize op)) :
    ReadOk ρ defs (loadT vi op t defs).2 (loadT vi op t defs).1 (loadValue s op addr) := by
  have hd : ∀ k, (Def.sext k t).wf defs.length := fun k => by simp [Def.wf, Def.args, ht]
  unfold loadT
  cases op
  · have g := allocS_ok henv (hd 8)
    simp only [Def.eval, hv, ldSize, ← read8_eq, setWidth_setWidth_64 (by decide : 8 ≤ 64)] at g
    exact g
  · have g := allocS_ok henv (hd 16)
    simp only [Def.eval, hv, ldSize, ← read16_eq, setWidth_setWidth_64 (by decide : 16 ≤ 64)] at g
    exact g
  · have g := allocS_ok henv (hd 32)
    simp only [Def.eval, hv, ldSize, ← read32_eq, setWidth_setWidth_64 (by decide : 32 ≤ 64)] at g
    exact g
  · exact ReadOk.same ht (by rw [hv]; simp [loadValue, ldSize, read64_eq])
  · exact ReadOk.same ht (by rw [hv]; simp [loadValue, ldSize, read8_eq])
  · exact ReadOk.same ht (by rw [hv]; simp [loadValue, ldSize, read16_eq])
  · exact ReadOk.same ht (by rw [hv]; simp [loadValue, ldSize, read32_eq])

end

end RV64.User.Env.SymExec
