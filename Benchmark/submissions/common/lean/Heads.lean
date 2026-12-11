import CommonCall

/-!
# Heads: fresh starts with fixed shapes (shared)

Small tools for proofs that go from one fresh start (`Rel.rebase`) to the next:

* `headS pc ov vi`: a state without atoms or memory entries whose register `r` holds variable `r`,
  except for the overrides `ov`;
* `Sym.rebase`: `Rel.rebase` for `Sym`, on a program that is already restricted to `ro`;
* `rebase_var_none`, `rebase_var_some`: the variables of the environment after a fresh start;
* `Sym.byCases`: an undecided branch, both ways;
* `Rel.mem_nil`: a state without memory entries says the memory is the environment's;
* `Rel.addAl`: a term known to be a multiple of 16 joins `al` (the executor then knows the low
  bits of the term plus a constant).
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- a fresh start at `pc`: register `r` holds variable `r`, but for the overrides `ov` -/
def headS (pc : BitVec 64) (ov : List (Nat × Term)) (vi : List VarInfo) : SState :=
  { pc, regs := (List.range 32).map (fun r => if r = 0 then Term.const 0 else (lookupF ov r).getD (Term.ofRef (.var r))),
    defs := [], mem := [], facts := [], vi, al := [], rf := [] }

theorem Sym.rebase {P : Prog} {ro : List (Nat × Nat)} {ρ : Env} {X H : SState} {s : State} {w : World}
    {M : Mem} (h : Sym (P.restrict ro) ρ X s w M) {F : List (Nat × Term)}
    (hok : rebaseOk (P.restrict ro) ro X H F = true)
    (henv : ∀ i u v, lookupF F i = some u → H.vi[i]? = some v →
      v.lo ≤ (u.eval (X.Γ ρ)).toNat ∧ (u.eval (X.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (X.Γ ρ)).toNat % v.al = 0)
    (hrf : ∀ f ∈ H.rf, f.2.1 ≤ ((f.1.subst F).eval (X.Γ ρ)).toNat ∧
      ((f.1.subst F).eval (X.Γ ρ)).toNat ≤ f.2.2) :
    Sym (P.restrict ro) (ρ.rebase F (X.Γ ρ) 0 s.mem) H s w M := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have := hrel.rebase 0 hok henv hrf
  rw [Prog.restrict_restrict] at this
  exact ⟨hrs, this, hM⟩

theorem rebase_var_none {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} {i : Nat} (hi : i < inBase) (h : lookupF F i = none) :
    (ρ.rebase F Γ k m).var i = ρ.var i := by
  simp only [Env.rebase, if_neg (show ¬ inBase ≤ i by omega), h]

theorem rebase_var_some {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} {i : Nat} {u : Term} (hi : i < inBase) (h : lookupF F i = some u) :
    (ρ.rebase F Γ k m).var i = u.eval Γ := by
  simp only [Env.rebase, if_neg (show ¬ inBase ≤ i by omega), h]

/-- an undecided branch: the machine takes one way, and the state may record it -/
theorem Sym.byCases {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) (f : Fact) (ht : (addF ss f).wf = true)
    (hf : (addF ss { f with res := !f.res }).wf = true) :
    (evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res ∧ Sym P ρ (addF ss f) s w M) ∨
    (evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = !f.res ∧
      Sym P ρ (addF ss { f with res := !f.res }) s w M) := by
  by_cases e : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res
  · exact Or.inl ⟨e, h.addFact f ht e⟩
  · have e' : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = !f.res := by
      cases hb : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) <;> cases hr : f.res <;> simp_all
    exact Or.inr ⟨e', h.addFact _ hf e'⟩

theorem Rel.mem_nil {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) (hm : ss.mem = []) :
    s.mem = ρ.mem := by
  rw [h.mem, hm]; rfl

/-- the value of an atom defined by a load of `n` bytes -/
theorem atom_load {ρ : Env} {defs : List Def} {j n : Nat} {t : Term} (hd : defs[j]? = some (.load n t))
    (hw : (Def.load n t).wf j = true) :
    gam ρ (vals ρ defs) (.atom j) = readLE ρ.mem (t.eval (gam ρ (vals ρ defs))) n := by
  rw [gam_atom ρ hd hw]; rfl

theorem setWidth_eq_zero_iff (b : BitVec 8) : b.setWidth 64 = 0 ↔ b = 0 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    have hb := b.isLt
    simp only [BitVec.toNat_setWidth] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    simpa using this
  · intro h; subst h; rfl

/-! ## Alignment facts -/

theorem Rel.addAl {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) (t : Term)
    (hwf : ({ ss with al := t :: ss.al } : SState).wf = true)
    (ht : (t.eval (ss.Γ ρ)).toNat % 16 = 0) : Rel P ρ { ss with al := t :: ss.al } s where
  wf := hwf
  env := h.env
  known := h.known
  pc := h.pc
  regs := h.regs
  mem := h.mem
  facts := h.facts
  al := by
    intro u hu
    rcases List.mem_cons.mp hu with e | hu
    · subst e; exact ht
    · exact h.al u hu
  rf := h.rf

theorem Sym.addAl {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) (t : Term) (hwf : ({ ss with al := t :: ss.al } : SState).wf = true)
    (ht : (t.eval (ss.Γ ρ)).toNat % 16 = 0) : Sym P ρ { ss with al := t :: ss.al } s w M :=
  ⟨h.1, h.2.1.addAl t hwf ht, h.2.2⟩

/-! ## Range facts (for the addresses of loads and stores) -/

theorem Rel.addRf {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) (t : Term) (lo hi : Nat)
    (hwf : ({ ss with rf := (t, lo, hi) :: ss.rf } : SState).wf = true)
    (ht : lo ≤ (t.eval (ss.Γ ρ)).toNat ∧ (t.eval (ss.Γ ρ)).toNat ≤ hi) :
    Rel P ρ { ss with rf := (t, lo, hi) :: ss.rf } s where
  wf := hwf
  env := h.env
  known := h.known
  pc := h.pc
  regs := h.regs
  mem := h.mem
  facts := h.facts
  al := h.al
  rf := by
    intro f hf
    rcases List.mem_cons.mp hf with e | hf
    · subst e; exact ht
    · exact h.rf f hf

/-- a range fact on a term (an atom of `mulhu`, `and`, … whose range a lemma gives), which the
executor then uses for the bounds of loads and stores -/
theorem Sym.addRf {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) (t : Term) (lo hi : Nat)
    (hwf : ({ ss with rf := (t, lo, hi) :: ss.rf } : SState).wf = true)
    (ht : lo ≤ (t.eval (ss.Γ ρ)).toNat ∧ (t.eval (ss.Γ ρ)).toNat ≤ hi) :
    Sym P ρ { ss with rf := (t, lo, hi) :: ss.rf } s w M :=
  ⟨h.1, h.2.1.addRf t lo hi hwf ht, h.2.2⟩

/-- the range of an `and` with a constant mask -/
theorem and_le_mask (x m : BitVec 64) : (x &&& m).toNat ≤ m.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem lookup_mem' {i : Nat} {u : Term} : ∀ {F : List (Nat × Term)}, lookupF F i = some u → (i, u) ∈ F
  | [], h => by cases h
  | (k, v) :: F, h => by
    simp only [lookupF, List.lookup] at h
    split at h
    · rename_i e
      cases h
      have : i = k := by simpa using e
      subst this; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

/-- **A call through a summary.** The caller at the callee's entry (`K`) starts afresh as the
callee's entry state `E`; a summary of the callee from `E` (to its return, with `CallPost` and a
property `Q`) gives the caller's state after the call (`Rel.call`). -/
theorem Sym.callVia {c : Choices} {P : Prog} {ro : List (Nat × Nat)} {ρ : Env} {K E : SState} {s : State}
    {w : World} {pos : Nat} {M : Mem} (h : Sym (P.restrict ro) ρ K s w M) {F : List (Nat × Term)}
    (hok : rebaseOk (P.restrict ro) ro K E F = true)
    (henv : ∀ i u v, lookupF F i = some u → E.vi[i]? = some v →
      v.lo ≤ (u.eval (K.Γ ρ)).toNat ∧ (u.eval (K.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (K.Γ ρ)).toNat % v.al = 0)
    (hrf : E.rf = [])
    {saved : List Nat} {D : List Win} {post : List Wr} {ret : BitVec 64} {Q : State → Prop}
    (hsum : ∀ ρE, Sym (P.restrict ro) ρE E s w M → Reaches c s w pos M (fun s' w' pos' M' =>
      w' = w ∧ pos' = pos ∧ s'.mem = M'.read ∧ CallPost saved D post s s' ∧ Q s'))
    (hcall : callOk ro K saved D post ret = true) (hret : s.getX 1 &&& ~~~1#64 = ret) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧
      Sym (P.restrict ro) (callEnv ρ K.vi.length saved s') (callState K saved post ret) s' w' M' ∧ Q s') := by
  refine (hsum _ (h.rebase hok henv (fun f hf => by rw [hrf] at hf; cases hf))).mono ?_
  rintro s' w' pos' M' ⟨rfl, rfl, hm, hp, hq⟩
  exact ⟨rfl, rfl, ⟨h.1, Rel.call h.2.1 hcall hp hret, hm⟩, hq⟩

/-- the fresh start at a callee's entry: variable `r` is the caller's register `r` -/
def entryF (K : SState) : List (Nat × Term) := (List.range 31).map fun i => (i + 1, K.reg (BitVec.ofNat 5 (i + 1)))

theorem entryF_lookup {K : SState} {i : Nat} {u : Term} (h : lookupF (entryF K) i = some u) :
    1 ≤ i ∧ i < 32 ∧ u = K.reg (BitVec.ofNat 5 i) := by
  have hm := lookup_mem' h
  simp only [entryF, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
  obtain ⟨k, hk, rfl, rfl⟩ := hm
  exact ⟨by omega, by omega, rfl⟩

end RV64.User.Env.SymExec
