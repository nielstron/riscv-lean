import RISCV.User.Env.SymExec.Rebase

/-!
# Loops of a run with input

`SymIO.reset` is `Rel.reset` for a run with input: the position in the input is a term too and is
reset with the rest. `Rel.specialize` replaces a variable by a term with the same value, everywhere
in a state: after a loop that reads until a buffer is full, the facts of the run say that the
length read is what fills the buffer, and specializing turns the length of the input block into
a constant.
-/

namespace RV64.User.Env.SymExec

open RV64.User

theorem resetOk_inBase {ss ssT : SState} {F : List (Nat × Term)} (h : resetOk ss ssT F = true) :
    F.all (·.1 < inBase) = true := by
  simp only [resetOk, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.2

theorem subst_eval_wf0 {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64}
    (hΓ : ∀ i, Γ (.var i) = ρ.var i) {t : Term} (hw : t.wf 0 = true) (vs : List (BitVec 64)) :
    t.eval (gam (ρ.subst F Γ) vs) = (t.subst F).eval Γ := by
  rw [Term.subst_eval]
  apply Term.eval_congr
  intro p hp
  simp only [Term.wf, List.all_eq_true] at hw
  have h2 := hw p hp
  rcases p with ⟨r, c⟩
  cases r with
  | var i => simp only [gam, Env.subst, substΓ]; cases lookupF F i <;> simp [hΓ]
  | atom j => simp [Ref.wf] at h2

/-- **Reset of a run with input.** -/
theorem SymIO.reset {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State} {w : World} {M : Mem}
    (h : SymIO P ρ ss ipos s w M) {ssT : SState} {F : List (Nat × Term)}
    (hok : resetOk ss ssT F = true)
    (henv : ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0)
    (hrf : ∀ f ∈ ssT.rf, f.2.1 ≤ ((f.1.subst F).eval (ss.Γ ρ)).toNat ∧
      ((f.1.subst F).eval (ss.Γ ρ)).toNat ≤ f.2.2)
    {ipos' : Term} (hw : ipos'.wf 0 = true) (hs : (ipos'.subst F).same ipos = true) :
    SymIO P (ρ.subst F (ss.Γ ρ)) ssT ipos' s w M := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, hiw, hst⟩ := h
  have hIn := resetOk_inBase hok
  simp only [List.all_eq_true, decide_eq_true_eq] at hIn
  refine ⟨⟨hrs, hrel.reset hok henv hrf, hM⟩, h0, h1, hw, ?_⟩
  intro i hi
  rw [hst i hi, subst_eval_wf0 (fun _ => rfl) hw, Term.same_eval hs, SState.Γ,
    Term.eval_wf0 hiw ρ (vals ρ ss.defs)]
  simp only [inByte8, gam, Env.subst]
  rw [lookupF_none (fun p hp => by have := hIn p hp; omega)]

/-! ## Replacing a variable by a term of the same value -/

def Def.subst (E : List (Nat × Term)) : Def → Def
  | .op o a b => .op o (a.subst E) (b.subst E)
  | .opImm o i a => .opImm o i (a.subst E)
  | .sh o k a => .sh o k (a.subst E)
  | .shW o k a => .shW o k (a.subst E)
  | .un o a => .un o (a.subst E)
  | .load n a => .load n (a.subst E)
  | .extract f b a => .extract f b (a.subst E)
  | .sext b a => .sext b (a.subst E)
  | .inb a => .inb (a.subst E)

theorem Def.subst_eval {E : List (Nat × Term)} (hE : ∀ p ∈ E, p.1 < inBase) (Γ : Ref → BitVec 64)
    (m : BitVec 64 → BitVec 8) (d : Def) : (d.subst E).eval Γ m = d.eval (substΓ E Γ) m := by
  cases d <;> simp only [Def.subst, Def.eval, Term.subst_eval]
  simp only [inByte, inByte8, substΓ]
  rw [lookupF_none (fun p hp => by have := hE p hp; omega)]

/-- the state with the terms of `E` for its variables -/
def SState.substV (ss : SState) (E : List (Nat × Term)) : SState :=
  { pc := ss.pc
    regs := ss.regs.map (Term.subst E)
    defs := ss.defs.map (Def.subst E)
    mem := ss.mem.map (Wr.subst E)
    facts := ss.facts.map (Fact.subst E)
    vi := ss.vi
    al := ss.al.map (Term.subst E)
    rf := ss.rf.map (fun f => (Term.subst E f.1, f.2)) }

theorem substΓ_self {ρ : Env} {v : Nat} {u : Term} (hu : u.wf 0 = true)
    (hv : ρ.var v = u.eval (gam ρ [])) (vs : List (BitVec 64)) : substΓ [(v, u)] (gam ρ vs) = gam ρ vs := by
  funext r
  cases r with
  | var i =>
    simp only [substΓ, gam]
    by_cases e : i = v
    · subst e; simp only [lookupF, List.lookup, beq_self_eq_true]; rw [hv, Term.eval_wf0 hu]
    · have : (i == v) = false := by simp [e]
      simp only [lookupF, List.lookup, this]
  | atom j => rfl

theorem vals_substV {ρ : Env} {v : Nat} {u : Term} (hu : u.wf 0 = true) (hvb : v < inBase)
    (hv : ρ.var v = u.eval (gam ρ [])) (defs : List Def) :
    vals ρ (defs.map (Def.subst [(v, u)])) = vals ρ defs := by
  have hE : ∀ p ∈ [(v, u)], p.1 < inBase := by simp [hvb]
  have key : ∀ (ds : List Def) (vs : List (BitVec 64)),
      (ds.map (Def.subst [(v, u)])).foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs =
        ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs := by
    intro ds
    induction ds with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro vs
      simp only [List.map_cons, List.foldl_cons]
      rw [Def.subst_eval hE, substΓ_self hu hv]
      exact ih _
  exact key defs []

/-- what `Rel.specialize` needs of the state -/
def specOk (ss : SState) (v : Nat) (u : Term) : Bool :=
  (ss.substV [(v, u)]).wf && u.wf 0 && decide (v < inBase)

/-- **Specializing.** A variable may be replaced by a term with the same value. -/
theorem Rel.specialize {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s)
    {v : Nat} {u : Term} (hok : specOk ss v u = true) (hv : ρ.var v = u.eval (gam ρ [])) :
    Rel P ρ (ss.substV [(v, u)]) s := by
  simp only [specOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hwf, hu⟩, hvb⟩ := hok
  have hE : [(v, u)].all (·.1 < inBase) = true := by simp [hvb]
  have hΓ : (ss.substV [(v, u)]).Γ ρ = ss.Γ ρ := by
    simp only [SState.Γ, SState.substV]; rw [vals_substV hu hvb hv]
  have ev : ∀ t : Term, (t.subst [(v, u)]).eval (ss.Γ ρ) = t.eval (ss.Γ ρ) := by
    intro t; rw [Term.subst_eval, SState.Γ, substΓ_self hu hv]
  refine ⟨hwf, h.env, h.known, h.pc, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [h.regs r, hΓ]
    simp only [SState.reg, SState.substV]
    split
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases ss.regs[r.toNat]? with
      | none => rfl
      | some t => exact (ev t).symm
  · rw [h.mem, hΓ]
    show _ = evalMem (ss.Γ ρ) ρ.mem (ss.mem.map (Wr.subst [(v, u)]))
    rw [evalMem_subst _ hE, SState.Γ, substΓ_self hu hv]
  · intro f hf
    have hf' : f ∈ ss.facts.map (Fact.subst [(v, u)]) := hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    rw [hΓ]
    simp only [Fact.subst, ev]
    exact h.facts g hg
  · intro t ht
    have ht' : t ∈ ss.al.map (Term.subst [(v, u)]) := ht
    obtain ⟨t', ht'', rfl⟩ := List.mem_map.mp ht'
    rw [hΓ, ev]
    exact h.al t' ht''
  · intro f hf
    have hf' : f ∈ ss.rf.map (fun f => (f.1.subst [(v, u)], f.2)) := hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    rw [hΓ, ev]
    exact h.rf g hg

/-- **Specializing a run with input.** -/
theorem SymIO.specialize {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State} {w : World}
    {M : Mem} (h : SymIO P ρ ss ipos s w M) {v : Nat} {u : Term} (hok : specOk ss v u = true)
    (hw : (ipos.subst [(v, u)]).wf 0 = true) (hv : ρ.var v = u.eval (gam ρ [])) :
    SymIO P ρ (ss.substV [(v, u)]) (ipos.subst [(v, u)]) s w M := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, hiw, hst⟩ := h
  have hu : u.wf 0 = true := by
    simp only [specOk, Bool.and_eq_true] at hok; exact hok.1.2
  refine ⟨⟨hrs, hrel.specialize hok hv, hM⟩, h0, h1, hw, ?_⟩
  · intro i hi
    rw [hst i hi, Term.subst_eval, substΓ_self hu hv]

end RV64.User.Env.SymExec
