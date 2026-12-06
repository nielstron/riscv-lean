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

/-! ## Normalizing the memory -/

/-- the state with its memory normalized: covered writes dropped, input blocks merged -/
def SState.normMem (ss : SState) : SState := { ss with mem := mergeBlks ss.vi ss.defs (dedup ss.mem) }

theorem SymIO.normMem {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State} {w : World}
    {M : Mem} (h : SymIO P ρ ss ipos s w M) (hwf : ss.normMem.wf = true) :
    SymIO P ρ ss.normMem ipos s w M := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, hiw, hst⟩ := h
  refine ⟨⟨hrs, ?_, hM⟩, h0, h1, hiw, hst⟩
  have := Rel.modify (ss' := ss.normMem) (X := s.mem) hrel hwf hrel.env rfl rfl rfl rfl rfl
    (fun f hf => hrel.facts f hf)
    (by rw [hrel.mem]; exact (by
      show evalMem (ss.Γ ρ) ρ.mem ss.mem = evalMem (ss.Γ ρ) ρ.mem (mergeBlks ss.vi ss.defs (dedup ss.mem))
      rw [mergeBlks_eval (Γ := ss.Γ ρ) (boundsOk ρ ss.vi ss.defs hrel.env), dedup_eval]))
  exact this

/-! ## Ranges from branch facts -/

def lowerTo (R : Nat × Nat) (c : Nat) : Nat × Nat := (R.1, if R.2 ≤ c - 1 then R.2 else c - 1)
def raiseTo (R : Nat × Nat) (c : Nat) : Nat × Nat := (if c ≤ R.1 then R.1 else c, R.2)

/-- `R` narrowed by the fact `f` comparing `u` with a constant; a signed comparison only when
`u` lies below `2^63` (`sgn`) -/
def factBound (u : Term) (sgn : Bool) (R : Nat × Nat) (f : Fact) : Nat × Nat :=
  if f.a.same u then
    match f.b.asConst with
    | some c =>
      let lt := lowerTo R c.toNat
      let ge := raiseTo R c.toNat
      let s : Bool := sgn && decide (c.toNat < 2 ^ 63)
      match f.op, f.res with
      | .bltu, true => lt | .bgeu, false => lt
      | .bltu, false => ge | .bgeu, true => ge
      | .blt, true => if s then lt else R
      | .bge, false => if s then lt else R
      | .blt, false => if s then ge else R
      | .bge, true => if s then ge else R
      | _, _ => R
    | none => R
  else R

theorem slt_of_small {x y : BitVec 64} (hx : x.toNat < 2 ^ 63) (hy : y.toNat < 2 ^ 63) :
    x.slt y = decide (x.toNat < y.toNat) := by
  have ex : x.toInt = x.toNat := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  have ey : y.toInt = y.toNat := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  simp only [BitVec.slt, ex, ey]
  simp

theorem factBound_sound {u : Term} {sgn : Bool} {R : Nat × Nat} {f : Fact} {Γ : Ref → BitVec 64}
    (hx : R.1 ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ R.2) (hs : sgn = true → (u.eval Γ).toNat < 2 ^ 63)
    (hf : evalBranch f.op (f.a.eval Γ) (f.b.eval Γ) = f.res) :
    (factBound u sgn R f).1 ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ (factBound u sgn R f).2 := by
  obtain ⟨op, a, b, res⟩ := f
  unfold factBound
  dsimp only at hf ⊢
  split
  · rename_i hsame
    split
    · rename_i c hc
      rw [Term.same_eval hsame, Term.eval_of_asConst hc] at hf
      generalize u.eval Γ = X at *
      have sl : sgn && decide (c.toNat < 2 ^ 63) = true → X.slt c = decide (X.toNat < c.toNat) := by
        intro h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        exact slt_of_small (hs h'.1) h'.2
      cases op <;> cases res <;> dsimp only <;>
        simp only [evalBranch, BitVec.ult, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
          beq_iff_eq, bne_iff_ne] at hf
      all_goals first
        | exact hx
        | (simp only [lowerTo, raiseTo]
           try simp only [Bool.not_eq_false', Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true,
             decide_eq_true_eq, decide_eq_false_iff_not] at hf
           (try split) <;> refine ⟨?_, ?_⟩ <;> omega)
        | (split
           · rename_i h'
             try simp only [Bool.not_eq_false', Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true] at hf
             rw [sl (by simpa using h')] at hf
             simp only [lowerTo, raiseTo]
             try simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hf
             (try split) <;> refine ⟨?_, ?_⟩ <;> omega
           · exact hx)
    · exact hx
  · exact hx

/-- `R` narrowed by a fact `b ≤ a` (unsigned) when `u = b - a + k`: then `u = k - (a - b)` -/
def diffBound (vi : List VarInfo) (defs : List Def) (u : Term) (R : Nat × Nat) (f : Fact) : Nat × Nat :=
  if (f.op == .bltu && !f.res) || (f.op == .bgeu && f.res) then
    match (u.sub (f.b.sub f.a)).asConst, uRange vi defs f.a, uRange vi defs f.b with
    | some k, some (_, ahi), some (blo, _) =>
      if ahi - blo ≤ k.toNat then
        (if k.toNat - (ahi - blo) ≤ R.1 then R.1 else k.toNat - (ahi - blo), if R.2 ≤ k.toNat then R.2 else k.toNat)
      else R
    | _, _, _ => R
  else R

theorem diff_toNat {U A B K : BitVec 64} (h : U - (B - A) = K) (hba : B.toNat ≤ A.toNat)
    (hd : A.toNat - B.toNat ≤ K.toNat) : U.toNat = K.toNat - (A.toNat - B.toNat) := by
  bv_omega

theorem diffBound_sound {vi : List VarInfo} {defs : List Def} {u : Term} {R : Nat × Nat} {f : Fact}
    {Γ : Ref → BitVec 64} (hb : BoundsOk vi defs Γ)
    (hx : R.1 ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ R.2)
    (hf : evalBranch f.op (f.a.eval Γ) (f.b.eval Γ) = f.res) :
    (diffBound vi defs u R f).1 ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ (diffBound vi defs u R f).2 := by
  have ur : ∀ t : Term, ∀ lo hi, uRange vi defs t = some (lo, hi) →
      lo ≤ (t.eval Γ).toNat ∧ (t.eval Γ).toNat ≤ hi := by
    intro t lo hi ht
    unfold uRange at ht
    split at ht
    · rename_i x hx; cases ht; rw [Term.eval_of_asConst hx]; omega
    · exact natRange_sound hb ht
  unfold diffBound
  split
  · rename_i hop
    have hle : (f.b.eval Γ).toNat ≤ (f.a.eval Γ).toNat := by
      obtain ⟨op, a, b, res⟩ := f
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hop
      dsimp only at hf ⊢
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [evalBranch, BitVec.ult] at hf <;> omega
    split
    · rename_i k alo ahi blo bhi hk ha hb'
      have ⟨_, ha2⟩ := ur _ _ _ ha
      have ⟨hb1, _⟩ := ur _ _ _ hb'
      have ek := Term.eval_of_asConst hk Γ
      simp only [Term.eval_sub] at ek
      split
      · rename_i hd
        have e := diff_toNat ek hle (by omega)
        dsimp only
        constructor <;> (try split) <;> omega
      · exact hx
    · exact hx
  · exact hx

/-- a fact `c ⋈ u` with a constant on the left, as one with `u` on the left: `c < u` is
`u ≥ c + 1` (when `c + 1` does not wrap around) -/
def Fact.flip (f : Fact) : Option Fact :=
  match f.a.asConst with
  | some c =>
    match f.op with
    | .bltu => if c.toNat + 1 < 2 ^ 64 then some ⟨.bgeu, f.b, Term.const (c + 1), f.res⟩ else none
    | .bgeu => if c.toNat + 1 < 2 ^ 64 then some ⟨.bgeu, f.b, Term.const (c + 1), !f.res⟩ else none
    | .blt => if c.toNat + 1 < 2 ^ 63 then some ⟨.bge, f.b, Term.const (c + 1), f.res⟩ else none
    | .bge => if c.toNat + 1 < 2 ^ 63 then some ⟨.bge, f.b, Term.const (c + 1), !f.res⟩ else none
    | _ => none
  | none => none

theorem ult_succ {c u : BitVec 64} (h : c.toNat + 1 < 2 ^ 64) : c.ult u = !(u.ult (c + 1)) := by
  have e : (c + 1).toNat = c.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  simp only [BitVec.ult, e]
  by_cases h' : c.toNat < u.toNat <;> simp [h'] <;> omega

theorem slt_succ {c u : BitVec 64} (h : c.toNat + 1 < 2 ^ 63) : c.slt u = !(u.slt (c + 1)) := by
  have e : (c + 1).toNat = c.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have ec : c.toInt = c.toNat := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
  have ec1 : (c + 1).toInt = c.toNat + 1 := by
    rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega), e]; push_cast; rfl
  simp only [BitVec.slt, ec, ec1]
  by_cases h' : (c.toNat : Int) < u.toInt <;> simp [h'] <;> omega

theorem Fact.flip_sound {f g : Fact} {Γ : Ref → BitVec 64} (h : f.flip = some g)
    (hf : evalBranch f.op (f.a.eval Γ) (f.b.eval Γ) = f.res) :
    evalBranch g.op (g.a.eval Γ) (g.b.eval Γ) = g.res := by
  obtain ⟨op, a, b, res⟩ := f
  unfold Fact.flip at h
  dsimp only at h hf
  split at h
  · rename_i c hc
    rw [Term.eval_of_asConst hc] at hf
    cases op <;> dsimp only at h <;> (try cases h) <;> split at h <;> cases h <;>
      simp only [evalBranch, Term.eval_const] at hf ⊢
    all_goals
      rename_i hn
      first
        | (rw [ult_succ hn] at hf; rw [← hf]; try simp)
        | (rw [slt_succ hn] at hf; rw [← hf]; try simp)
  · cases h

/-- bounds of the value of `u` read as a natural number, narrowed by the facts (also those with
`u` on the right) -/
def factRange (vi : List VarInfo) (defs : List Def) (facts : List Fact) (u : Term) : Option (Nat × Nat) :=
  (uRange vi defs u).map fun R =>
    (facts ++ facts.filterMap Fact.flip).foldl
      (fun R0 f => diffBound vi defs u (factBound u (decide (R.2 < 2 ^ 63)) R0 f) f) R

theorem foldl_factBound {vi : List VarInfo} {defs : List Def} {u : Term} {sgn : Bool}
    {Γ : Ref → BitVec 64} (hb : BoundsOk vi defs Γ) (hs : sgn = true → (u.eval Γ).toNat < 2 ^ 63) :
    ∀ (facts : List Fact) (R : Nat × Nat), (∀ f ∈ facts, evalBranch f.op (f.a.eval Γ) (f.b.eval Γ) = f.res) →
      R.1 ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ R.2 →
      let R' := facts.foldl (fun R f => diffBound vi defs u (factBound u sgn R f) f) R
      R'.1 ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ R'.2
  | [], _, _, hx => hx
  | f :: fs, R, hf, hx =>
    have h1 := hf f (List.mem_cons_self ..)
    foldl_factBound hb hs fs _ (fun g hg => hf g (List.mem_cons_of_mem _ hg))
      (diffBound_sound hb (factBound_sound hx hs h1) h1)

theorem factRange_sound {vi : List VarInfo} {defs : List Def} {facts : List Fact} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) (hf : ∀ f ∈ facts, evalBranch f.op (f.a.eval Γ) (f.b.eval Γ) = f.res)
    {u : Term} {lo hi : Nat} (h : factRange vi defs facts u = some (lo, hi)) :
    lo ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ hi := by
  unfold factRange at h
  cases hu : uRange vi defs u with
  | none => rw [hu] at h; cases h
  | some R =>
    rw [hu] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hR : R.1 ≤ (u.eval Γ).toNat ∧ (u.eval Γ).toNat ≤ R.2 := by
      unfold uRange at hu
      split at hu
      · rename_i x hx; cases hu; rw [Term.eval_of_asConst hx]; omega
      · exact natRange_sound hb hu
    have hf' : ∀ f ∈ facts ++ facts.filterMap Fact.flip,
        evalBranch f.op (f.a.eval Γ) (f.b.eval Γ) = f.res := by
      intro f hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hf f hm
      · obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hm
        exact Fact.flip_sound e (hf g hg)
    have := foldl_factBound (sgn := decide (R.2 < 2 ^ 63)) hb
      (fun e => by simp only [decide_eq_true_eq] at e; omega) _ R hf' hR
    simp only [h] at this
    exact this

/-- the values `F` gives to the variables of `ssT` lie in their ranges, by the ranges and facts
of `ss` -/
def envFits (ss ssT : SState) (F : List (Nat × Term)) : Bool :=
  F.all fun p => match ssT.vi[p.1]? with
    | some v => match factRange ss.vi ss.defs ss.facts p.2 with
      | some (lo, hi) => decide (v.lo ≤ lo) && decide (hi ≤ v.hi) && v.al == 1
      | none => false
    | none => true

def rfFits (ss ssT : SState) (F : List (Nat × Term)) : Bool :=
  ssT.rf.all fun f =>
    ss.rf.any (fun g => g.1.same (f.1.subst F) && decide (f.2.1 ≤ g.2.1) && decide (g.2.2 ≤ f.2.2)) ||
    match factRange ss.vi ss.defs ss.facts (f.1.subst F) with
    | some (lo, hi) => decide (f.2.1 ≤ lo) && decide (hi ≤ f.2.2)
    | none => false

theorem lookupF_mem {F : List (Nat × Term)} {i : Nat} {u : Term} (h : lookupF F i = some u) : (i, u) ∈ F := by
  unfold lookupF at h
  induction F with
  | nil => cases h
  | cons p F ih =>
    obtain ⟨j, t⟩ := p
    simp only [List.lookup] at h
    by_cases e : i = j
    · subst e; simp only [beq_self_eq_true] at h; cases h; exact List.mem_cons_self ..
    · have : (i == j) = false := by simp [e]
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem Rel.envFits {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {ssT : SState}
    {F : List (Nat × Term)} (hok : envFits ss ssT F = true) :
    ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0 := by
  intro i u v hl hv
  have := List.all_eq_true.mp hok _ (lookupF_mem hl)
  dsimp only at this
  rw [hv] at this
  dsimp only at this
  split at this
  · rename_i lo hi hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    have hr' : lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ hi :=
      factRange_sound (boundsOk ρ ss.vi ss.defs h.env) h.facts hr
    refine ⟨by omega, by omega, ?_⟩
    rw [this.2]; exact Nat.mod_one _
  · cases this

theorem Rel.rfFits {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {ssT : SState}
    {F : List (Nat × Term)} (hok : rfFits ss ssT F = true) :
    ∀ f ∈ ssT.rf, f.2.1 ≤ ((f.1.subst F).eval (ss.Γ ρ)).toNat ∧ ((f.1.subst F).eval (ss.Γ ρ)).toNat ≤ f.2.2 := by
  intro f hf
  have := List.all_eq_true.mp hok f hf
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with ⟨g, hg, ⟨hs, h1⟩, h2⟩ | this
  · have := h.rf g hg
    rw [← Term.same_eval hs]
    omega
  split at this
  · rename_i lo hi hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have hr' : lo ≤ ((f.1.subst F).eval (ss.Γ ρ)).toNat ∧ ((f.1.subst F).eval (ss.Γ ρ)).toNat ≤ hi :=
      factRange_sound (boundsOk ρ ss.vi ss.defs h.env) h.facts hr
    omega
  · cases this

/-! ## A variable fixed by the facts -/

/-- the term equal to variable `v` when `T` equals `c`: `c - (T - v)` -/
def pinTerm (T : Term) (c : BitVec 64) (v : Nat) : Term :=
  (Term.const c).sub (T.sub (Term.ofRef (.var v)))

/-- the facts fix `T` to `c`, so `v` may be replaced by `pinTerm T c v` -/
def pinOk (ss : SState) (ipos : Term) (v : Nat) (T : Term) (c : BitVec 64) : Bool :=
  factRange ss.vi ss.defs ss.facts T == some (c.toNat, c.toNat) && specOk ss v (pinTerm T c v) &&
  (ipos.subst [(v, pinTerm T c v)]).wf 0

theorem SymIO.pin {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State} {w : World}
    {M : Mem} (h : SymIO P ρ ss ipos s w M) {v : Nat} {T : Term} {c : BitVec 64}
    (hok : pinOk ss ipos v T c = true) :
    SymIO P ρ (ss.substV [(v, pinTerm T c v)]) (ipos.subst [(v, pinTerm T c v)]) s w M := by
  simp only [pinOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hr, hs⟩, hw⟩ := hok
  have hrel := h.1.2.1
  have hT := factRange_sound (Γ := ss.Γ ρ) (boundsOk ρ ss.vi ss.defs hrel.env) hrel.facts hr
  have hT' : T.eval (ss.Γ ρ) = c := BitVec.eq_of_toNat_eq (by omega)
  have hu : (pinTerm T c v).wf 0 = true := by
    simp only [specOk, Bool.and_eq_true] at hs; exact hs.1.2
  refine h.specialize hs hw ?_
  rw [← Term.eval_wf0 hu ρ (vals ρ ss.defs)]
  show _ = (pinTerm T c v).eval (ss.Γ ρ)
  simp only [pinTerm, Term.eval_sub, Term.eval_const, Term.eval_ofRef, hT']
  show ρ.var v = _
  rw [show ss.Γ ρ (.var v) = ρ.var v from rfl]
  bv_omega

end RV64.User.Env.SymExec
