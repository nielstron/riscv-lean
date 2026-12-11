import T6Write

/-!
# Helpers for the submission's fill loop

* `Sym.addFact`: a branch outcome that holds, recorded in a state related without input;
* `Sym.rebase`: `Rel.rebase` for such a state (the regions are those of the restricted program);
* `eval_rebase`: a term over variables that a rebase leaves alone has the same value after it;
* `layer_byte1`: the memory under a one-byte store.
-/

namespace RV64.User.Env.SymExec

open RV64.User

theorem Sym.addFact {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) (f : Fact) (hwf : (addF ss f).wf = true)
    (hf : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res) :
    Sym P ρ (addF ss f) s w M :=
  ⟨h.1, h.2.1.addFact f hwf hf, h.2.2⟩

theorem Sym.rebase {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) {ro : List (Nat × Nat)} {ssT : SState} {F : List (Nat × Term)} (k : Nat)
    (hok : rebaseOk P ro ss ssT F = true)
    (henv : ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0)
    (hrf : ∀ f ∈ ssT.rf, f.2.1 ≤ ((f.1.subst F).eval (ss.Γ ρ)).toNat ∧
      ((f.1.subst F).eval (ss.Γ ρ)).toNat ≤ f.2.2) :
    Sym (P.restrict ro) (ρ.rebase F (ss.Γ ρ) k s.mem) ssT s w M :=
  ⟨h.1, h.2.1.rebase k hok henv hrf, h.2.2⟩

/-- the term names only variables below `inBase` that `F` leaves alone -/
def Term.keeps (F : List (Nat × Term)) (t : Term) : Bool :=
  t.ts.all fun p => match p.1 with
    | .var i => decide (i < inBase) && (lookupF F i).isNone
    | .atom _ => false

theorem eval_rebase {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} {t : Term} (h : t.keeps F = true) (vs vs' : List (BitVec 64)) :
    t.eval (gam (ρ.rebase F Γ k m) vs) = t.eval (gam ρ vs') := by
  apply Term.eval_congr
  intro p hp
  simp only [Term.keeps, List.all_eq_true] at h
  have := h p hp
  rcases p with ⟨r, c⟩
  cases r with
  | var i =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
    simp only [gam, Env.rebase, if_neg (Nat.not_le.mpr this.1), this.2]
  | atom j => simp at this

/-- the memory under a store of one byte -/
theorem layer_byte1 (Γ : Ref → BitVec 64) (a v : Term) (m : BitVec 64 → BitVec 8) (b : BitVec 64) :
    Wr.layer Γ ⟨a, 1, v, none⟩ m b = if b = a.eval Γ then (v.eval Γ).extractLsb' 0 8 else m b := by
  simp only [Wr.layer]
  by_cases e : b = a.eval Γ
  · subst e
    simp
  · rw [if_neg e, if_neg]
    intro hlt
    apply e
    have : (b - a.eval Γ).toNat = 0 := by omega
    have h0 : b - a.eval Γ = 0 := BitVec.eq_of_toNat_eq (by simpa using this)
    bv_omega

end RV64.User.Env.SymExec
