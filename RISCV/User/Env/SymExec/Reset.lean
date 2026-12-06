import RISCV.User.Env.SymExec.StepOk

/-!
# Facts and resets

Two ways to continue from a related state that the executor alone cannot take:

* `Rel.addFact`: a branch outcome that holds may be recorded, so that the executor decides the
  branch; a proof splits on the outcome and continues on both sides.
* `Rel.reset`: the symbolic state may be replaced by a *target* state in which some variables
  stand for values the current state computes (`F` maps each such variable to a term of the
  current state). This is how a loop is summarized: every pass ends in a state that resets to the
  same target, the loop head's invariant. `resetOk` checks the target by computation; what it
  cannot check (the ranges of the new values, range facts) is left to the proof.
-/

namespace RV64.User.Env.SymExec

open RV64.User

variable {P : Prog} {ρ : Env} {ss : SState} {s : State}

/-! ## Recording a branch outcome -/

theorem Rel.addFact (h : Rel P ρ ss s) (f : Fact)
    (hwf : ({ ss with facts := f :: ss.facts } : SState).wf = true)
    (hf : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res) :
    Rel P ρ { ss with facts := f :: ss.facts } s where
  wf := hwf
  env := h.env
  known := h.known
  pc := h.pc
  regs := h.regs
  mem := h.mem
  facts := fun g hg => by
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact h.facts g hg
  al := h.al
  rf := h.rf

/-! ## Substituting terms for variables -/

/-- the term for variable `i` in `F`, if any -/
def lookupF (F : List (Nat × Term)) (i : Nat) : Option Term := F.lookup i

def substTs (F : List (Nat × Term)) : List (Ref × BitVec 64) → Term
  | [] => Term.const 0
  | (r, c) :: ts =>
    let u := match r with
      | .var i => (lookupF F i).getD (Term.ofRef r)
      | .atom _ => Term.ofRef r
    (u.scale c).add (substTs F ts)

def Term.subst (F : List (Nat × Term)) (t : Term) : Term := (substTs F t.ts).addK t.k

/-- `Γ` with the variables of `F` given the values of their terms -/
def substΓ (F : List (Nat × Term)) (Γ : Ref → BitVec 64) : Ref → BitVec 64
  | .var i => match lookupF F i with
    | some u => u.eval Γ
    | none => Γ (.var i)
  | .atom j => Γ (.atom j)

theorem substTs_eval (F : List (Nat × Term)) (Γ : Ref → BitVec 64) :
    ∀ ts, (substTs F ts).eval Γ = evalTs (substΓ F Γ) ts
  | [] => by simp [substTs, evalTs]
  | (r, c) :: ts => by
    simp only [substTs, Term.eval_add, Term.eval_scale, evalTs, substTs_eval F Γ ts]
    congr 1
    cases r with
    | var i =>
      simp only [substΓ]
      cases lookupF F i <;> simp
    | atom j => simp [substΓ]

theorem Term.subst_eval (F : List (Nat × Term)) (Γ : Ref → BitVec 64) (t : Term) :
    (t.subst F).eval Γ = t.eval (substΓ F Γ) := by
  rw [Term.subst, Term.eval_addK, substTs_eval, Term.eval]
  exact BitVec.add_comm _ _

/-- the terms are equal for every value of the references -/
def Term.same (t u : Term) : Bool := (t.sub u).asConst == some 0

theorem Term.same_eval {t u : Term} (h : t.same u = true) (Γ : Ref → BitVec 64) : t.eval Γ = u.eval Γ := by
  simp only [Term.same, beq_iff_eq] at h
  have := Term.eval_of_asConst h Γ
  simp only [Term.eval_sub] at this
  have e := congrArg (· + u.eval Γ) this
  simp only [BitVec.sub_add_cancel] at e
  rw [e]; exact BitVec.zero_add _

/-! ## The variables a term uses -/

/-- `t` uses no variable of `F` -/
def Term.avoids (F : List (Nat × Term)) (t : Term) : Bool :=
  t.ts.all fun p => match p.1 with
    | .var i => (lookupF F i).isNone
    | .atom _ => true

def Def.avoids (F : List (Nat × Term)) (d : Def) : Bool :=
  d.args.all (·.avoids F) && match d with
    | .inb _ => F.all (·.1 < inBase)
    | _ => true

theorem lookupF_none {F : List (Nat × Term)} {i : Nat} (h : ∀ p ∈ F, p.1 ≠ i) : lookupF F i = none := by
  unfold lookupF
  induction F with
  | nil => rfl
  | cons p F ih =>
    have h1 := h p (List.mem_cons_self ..)
    have : (i == p.1) = false := by simp [Ne.symm h1]
    simp only [List.lookup, this]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- `ρ` with the variables of `F` given the values of their terms under `Γ` -/
def Env.subst (ρ : Env) (F : List (Nat × Term)) (Γ : Ref → BitVec 64) : Env where
  var i := match lookupF F i with
    | some u => u.eval Γ
    | none => ρ.var i
  mem := ρ.mem

theorem Term.eval_avoids {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {ρ : Env} {t : Term}
    (h : t.avoids F = true) (vs : List (BitVec 64)) :
    t.eval (gam (ρ.subst F Γ) vs) = t.eval (gam ρ vs) := by
  apply Term.eval_congr
  intro p hp
  simp only [Term.avoids, List.all_eq_true] at h
  have := h p hp
  rcases p with ⟨r, c⟩
  cases r with
  | var i =>
    simp only at this
    simp only [gam, Env.subst]
    cases e : lookupF F i <;> simp_all
  | atom j => rfl

theorem Def.eval_avoids {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {ρ : Env} {d : Def}
    (h : d.avoids F = true) (vs : List (BitVec 64)) :
    d.eval (gam (ρ.subst F Γ) vs) (ρ.subst F Γ).mem = d.eval (gam ρ vs) ρ.mem := by
  simp only [Def.avoids, Bool.and_eq_true, List.all_eq_true] at h
  have h1 : ∀ t ∈ d.args, t.eval (gam (ρ.subst F Γ) vs) = t.eval (gam ρ vs) :=
    fun t ht => Term.eval_avoids (h.1 t ht) vs
  have hm : (ρ.subst F Γ).mem = ρ.mem := rfl
  rw [hm]
  cases d <;> simp only [Def.args, List.mem_cons, forall_eq_or_imp,
    forall_eq, List.not_mem_nil, or_false] at h1 <;> simp only [Def.eval] <;>
    (try rw [h1.1, h1.2]) <;> (try rw [h1])
  -- an input byte: its variable is not one of `F`'s
  rename_i a
  have hF := h.2
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  simp only [inByte, inByte8, gam, Env.subst]
  rw [lookupF_none (fun p hp => by have := hF p hp; omega)]

theorem vals_avoids {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {ρ : Env} {defs : List Def}
    (h : defs.all (·.avoids F) = true) : vals (ρ.subst F Γ) defs = vals ρ defs := by
  simp only [List.all_eq_true] at h
  have key : ∀ (ds : List Def), (∀ d ∈ ds, d.avoids F = true) → ∀ vs : List (BitVec 64),
      ds.foldl (fun vs d => vs ++ [d.eval (gam (ρ.subst F Γ) vs) (ρ.subst F Γ).mem]) vs =
        ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs := by
    intro ds
    induction ds with
    | nil => intro _ _; rfl
    | cons d ds ih =>
      intro hd vs
      simp only [List.foldl_cons]
      rw [Def.eval_avoids (hd d (List.mem_cons_self ..)) vs]
      exact ih (fun d' h' => hd d' (List.mem_cons_of_mem _ h')) _
  exact key defs h []

/-! ## Memory: dropping writes that a later write covers -/

/-- drop each write that the write after it (in time: before it in the list) covers -/
def dedup : List Wr → List Wr
  | [] => []
  | w :: ws => match dedup ws with
    | w2 :: rest =>
      if w.blk.isNone && w2.blk.isNone && w.addr == w2.addr && w2.n ≤ w.n then w :: rest
      else w :: w2 :: rest
    | [] => [w]

theorem wbytes_shadow (m : BitVec 64 → BitVec 8) (a v v' : BitVec 64) {n n' : Nat} (h : n' ≤ n) :
    wbytes (wbytes m a v' n') a v n = wbytes m a v n := by
  funext b
  simp only [wbytes]
  split
  · rfl
  · rw [if_neg (by omega)]

theorem dedup_eval (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) :
    ∀ ws, evalMem Γ m (dedup ws) = evalMem Γ m ws
  | [] => rfl
  | w :: ws => by
    have ih := dedup_eval Γ m ws
    simp only [dedup]
    split
    · rename_i w2 rest e
      rw [e] at ih
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
        obtain ⟨⟨⟨k1, k2⟩, ha⟩, hn⟩ := hc
        rw [evalMem_cons _ _ _ _ k1, evalMem_cons _ _ _ _ k1, ← ih, evalMem_cons _ _ _ _ k2, ha,
          wbytes_shadow _ _ _ _ hn]
      · exact congrArg (Wr.layer Γ w) ih
    · rename_i e
      rw [e] at ih
      exact congrArg (Wr.layer Γ w) ih

/-! ## Memory: merging input blocks that follow each other -/

/-- `w` (newer) and `w2` as one input block, when `w` starts where `w2` ends and continues its
input, and the lengths and offsets cannot wrap -/
def mergeOk (vi : List VarInfo) (defs : List Def) (w w2 : Wr) : Option Wr :=
  match w.blk, w2.blk with
  | some (l2, o2), some (l1, o1) =>
    match natRange vi defs l1, natRange vi defs l2, natRange vi defs o1 with
    | some (_, h1), some (_, h2), some (_, h3) =>
      if decide (h1 + h2 + h3 < 2 ^ 64) && w.addr.same (w2.addr.add l1) && o2.same (o1.add l1) then
        some ⟨w2.addr, 0, Term.const 0, some (l1.add l2, o1)⟩
      else none
    | _, _, _ => none
  | _, _ => none

/-- the bytes an entry may cover: `[addr, addr + foot)` -/
def Wr.foot (vi : List VarInfo) (defs : List Def) (w : Wr) : Option Nat :=
  match w.blk with
  | none => some w.n
  | some (len, _) => (natRange vi defs len).map (·.2)

/-- the two entries cover no common byte -/
def wrDisjoint (vi : List VarInfo) (defs : List Def) (w w2 : Wr) : Bool :=
  match w.foot vi defs, w2.foot vi defs with
  | some f, some f2 => relOf vi defs w.addr f w2.addr f2 == .disjoint
  | _, _ => false

/-- `w` moved down the list to the input block it continues, past entries it does not touch -/
def sink (vi : List VarInfo) (defs : List Def) (w : Wr) : List Wr → Option (List Wr)
  | [] => none
  | w2 :: rest => match mergeOk vi defs w w2 with
    | some w' => some (w' :: rest)
    | none => if wrDisjoint vi defs w w2 then (sink vi defs w rest).map (w2 :: ·) else none

def mergeBlks (vi : List VarInfo) (defs : List Def) : List Wr → List Wr
  | [] => []
  | w :: ws =>
    let t := mergeBlks vi defs ws
    match w.blk with
    | some _ => (sink vi defs w t).getD (w :: t)
    | none => w :: t

theorem mergeOk_layer {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {w w2 w' : Wr} (h : mergeOk vi defs w w2 = some w')
    (m : BitVec 64 → BitVec 8) : w.layer Γ (w2.layer Γ m) = w'.layer Γ m := by
  unfold mergeOk at h
  cases e2 : w.blk with
  | none => rw [e2] at h; cases h
  | some p2 =>
  cases e1 : w2.blk with
  | none => rw [e2, e1] at h; cases h
  | some p1 =>
  obtain ⟨l2, o2⟩ := p2
  obtain ⟨l1, o1⟩ := p1
  rw [e2, e1] at h
  dsimp only at h
  cases r1 : natRange vi defs l1 with
  | none => rw [r1] at h; cases h
  | some q1 =>
  cases r2 : natRange vi defs l2 with
  | none => rw [r1, r2] at h; cases h
  | some q2 =>
  cases r3 : natRange vi defs o1 with
  | none => rw [r1, r2, r3] at h; cases h
  | some q3 =>
  rw [r1, r2, r3] at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hsum, ha⟩, ho⟩ := hc
    have b1 := natRange_sound hb r1
    have b2 := natRange_sound hb r2
    have b3 := natRange_sound hb r3
    have ea := Term.same_eval ha Γ
    have eo := Term.same_eval ho Γ
    simp only [Term.eval_add] at ea eo
    funext b
    simp only [Wr.layer, e1, e2, Term.eval_add]
    rw [ea, eo]
    generalize w2.addr.eval Γ = A at *
    generalize l1.eval Γ = L1 at *
    generalize l2.eval Γ = L2 at *
    generalize o1.eval Γ = O1 at *
    have hL : (L1 + L2).toNat = L1.toNat + L2.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hO : (O1 + L1).toNat = O1.toNat + L1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hD : (b - (A + L1)).toNat =
        if L1.toNat ≤ (b - A).toNat then (b - A).toNat - L1.toNat else 2 ^ 64 + (b - A).toNat - L1.toNat := by
      have : b - (A + L1) = (b - A) - L1 := by bv_omega
      rw [this, BitVec.toNat_sub]
      have := (b - A).isLt
      split <;> omega
    rw [hL, hO]
    have := (b - A).isLt
    have := b1.2; have := b2.2; have := b3.2
    by_cases c1 : L1.toNat ≤ (b - A).toNat
    · rw [hD, if_pos c1]
      by_cases c2 : (b - A).toNat - L1.toNat < L2.toNat
      · rw [if_pos c2, if_pos (by omega)]; congr 1; omega
      · rw [if_neg c2, if_neg (by omega), if_neg (by omega)]
    · rw [hD, if_neg c1, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  · cases h

theorem Wr.foot_covers {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {w : Wr} {f : Nat} (hf : w.foot vi defs = some f)
    (m : BitVec 64 → BitVec 8) (b : BitVec 64) (hb' : f ≤ (b - w.addr.eval Γ).toNat) :
    w.layer Γ m b = m b := by
  unfold Wr.foot at hf
  unfold Wr.layer
  split
  · rename_i e; rw [e] at hf; cases hf; rw [if_neg (by omega)]
  · rename_i l o e
    rw [e] at hf
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨⟨lo, hi⟩, hr, rfl⟩ := hf
    have := (natRange_sound hb hr).2
    rw [if_neg (by omega)]

theorem Wr.layer_pt {Γ : Ref → BitVec 64} (w : Wr) {m m' : BitVec 64 → BitVec 8} {b : BitVec 64}
    (h : m b = m' b) : w.layer Γ m b = w.layer Γ m' b := by
  unfold Wr.layer; split <;> split <;> first | rfl | exact h

theorem layer_comm {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {w w2 : Wr} (h : wrDisjoint vi defs w w2 = true)
    (m : BitVec 64 → BitVec 8) : w.layer Γ (w2.layer Γ m) = w2.layer Γ (w.layer Γ m) := by
  unfold wrDisjoint at h
  cases hf : w.foot vi defs with
  | none => rw [hf] at h; cases h
  | some f =>
  cases hf2 : w2.foot vi defs with
  | none => rw [hf, hf2] at h; cases h
  | some f2 =>
  rw [hf, hf2] at h
  simp only [beq_iff_eq] at h
  have ⟨h1, h2⟩ := relOf_disjoint hb h
  funext b
  by_cases c : f ≤ (b - w.addr.eval Γ).toNat
  · rw [Wr.foot_covers hb hf _ b c]
    exact Wr.layer_pt _ (Wr.foot_covers hb hf m b c).symm
  · have c2 : f2 ≤ (b - w2.addr.eval Γ).toNat := by
      have e : b - w2.addr.eval Γ = (b - w.addr.eval Γ) + (w.addr.eval Γ - w2.addr.eval Γ) := by
        bv_omega
      rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Wr.foot_covers hb hf2 _ b c2]
    exact Wr.layer_pt _ (Wr.foot_covers hb hf2 m b c2)

theorem sink_eval {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) (m : BitVec 64 → BitVec 8) (w : Wr) :
    ∀ ws ws', sink vi defs w ws = some ws' → w.layer Γ (evalMem Γ m ws) = evalMem Γ m ws'
  | [], _, h => by cases h
  | w2 :: rest, ws', h => by
    simp only [sink] at h
    split at h
    · rename_i w' hm
      cases h
      rw [evalMem_cons', mergeOk_layer hb hm]; rfl
    · split at h
      · rename_i hd
        cases hs : sink vi defs w rest with
        | none => rw [hs] at h; cases h
        | some r =>
          rw [hs] at h
          cases h
          rw [evalMem_cons', layer_comm hb hd, sink_eval hb m w rest r hs]; rfl
      · cases h

theorem mergeBlks_eval {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) (m : BitVec 64 → BitVec 8) :
    ∀ ws, evalMem Γ m (mergeBlks vi defs ws) = evalMem Γ m ws
  | [] => rfl
  | w :: ws => by
    have ih := mergeBlks_eval hb m ws
    simp only [mergeBlks]
    split
    · cases hs : sink vi defs w (mergeBlks vi defs ws) with
      | none => simp only [Option.getD_none]; exact congrArg (Wr.layer Γ w) ih
      | some r =>
        simp only [Option.getD_some]
        rw [← sink_eval hb m w _ r hs, ih]; rfl
    · exact congrArg (Wr.layer Γ w) ih

def Wr.subst (F : List (Nat × Term)) (w : Wr) : Wr :=
  ⟨w.addr.subst F, w.n, w.val.subst F, w.blk.map fun p => (p.1.subst F, p.2.subst F)⟩

def blkSame : Option (Term × Term) → Option (Term × Term) → Bool
  | none, none => true
  | some (l, o), some (l', o') => l.same l' && o.same o'
  | _, _ => false

theorem blkSame_eq {b b' : Option (Term × Term)} (h : blkSame b b' = true) (Γ : Ref → BitVec 64) :
    BlkEq Γ Γ b b' := by
  match b, b', h with
  | none, none, _ => trivial
  | some (l, o), some (l', o'), h =>
    simp only [blkSame, Bool.and_eq_true] at h
    exact ⟨Term.same_eval h.1 Γ, Term.same_eval h.2 Γ⟩

/-- an input block of length 0 -/
def Wr.emptyBlk (w : Wr) : Bool := match w.blk with
  | some (l, _) => l.asConst == some 0
  | none => false

theorem Wr.layer_emptyBlk {w : Wr} (h : w.emptyBlk = true) (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) :
    w.layer Γ m = m := by
  unfold Wr.emptyBlk at h
  funext b
  unfold Wr.layer
  split
  · rename_i e; rw [e] at h; cases h
  · rename_i l o e
    rw [e] at h
    simp only [beq_iff_eq] at h
    rw [Term.eval_of_asConst h, if_neg (by simp)]

/-- the two lists of writes have the same effect for every value of the references (empty input
blocks of the first are passed over) -/
def memSame : List Wr → List Wr → Bool
  | [], ws' => ws'.isEmpty
  | w :: ws, ws' => if w.emptyBlk then memSame ws ws' else match ws' with
    | w' :: ws'' => w.addr.same w'.addr && w.n == w'.n && w.val.same w'.val &&
        blkSame w.blk w'.blk && memSame ws ws''
    | [] => false

theorem memSame_eval (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) :
    ∀ ws ws', memSame ws ws' = true → evalMem Γ m ws = evalMem Γ m ws'
  | [], ws', h => by simp only [memSame, List.isEmpty_iff] at h; subst h; rfl
  | w :: ws, ws', h => by
    simp only [memSame] at h
    split at h
    · rename_i he
      rw [evalMem_cons', Wr.layer_emptyBlk he]
      exact memSame_eval Γ m ws ws' h
    · split at h
      · rename_i w' ws''
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [evalMem_cons', evalMem_cons', memSame_eval Γ m ws ws'' h.2]
        exact Wr.layer_eq _ (Term.same_eval h.1.1.1.1 Γ) h.1.1.1.2 (Term.same_eval h.1.1.2 Γ)
          (blkSame_eq h.1.2 Γ) (fun _ _ => rfl)
      · cases h

theorem substΓ_inByte8 {F : List (Nat × Term)} (hF : F.all (·.1 < inBase) = true) (Γ : Ref → BitVec 64)
    (i : Nat) : inByte8 (substΓ F Γ) i = inByte8 Γ i := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  simp only [inByte8, substΓ]
  rw [lookupF_none (fun p hp => by have := hF p hp; omega)]

theorem evalMem_subst (F : List (Nat × Term)) (hF : F.all (·.1 < inBase) = true) (Γ : Ref → BitVec 64)
    (m : BitVec 64 → BitVec 8) :
    ∀ ws, evalMem Γ m (ws.map (Wr.subst F)) = evalMem (substΓ F Γ) m ws
  | [] => rfl
  | w :: ws => by
    rw [List.map_cons, evalMem_cons', evalMem_cons', evalMem_subst F hF Γ m ws]
    apply Wr.layer_eq (w := w.subst F) (w' := w) _ (Term.subst_eval F Γ _) rfl (Term.subst_eval F Γ _)
    · simp only [Wr.subst]
      cases w.blk with
      | none => trivial
      | some p => exact ⟨Term.subst_eval F Γ _, Term.subst_eval F Γ _⟩
    · intro _ i; exact (substΓ_inByte8 hF Γ i).symm

/-! ## The check -/

def Fact.subst (F : List (Nat × Term)) (f : Fact) : Fact := ⟨f.op, f.a.subst F, f.b.subst F, f.res⟩

def Fact.same (f g : Fact) : Bool := f.op == g.op && f.a.same g.a && f.b.same g.b && f.res == g.res

/-- `ssT` is a reset of `ss` by `F`: every part of `ssT`, with the terms of `F` for its variables,
means what the corresponding part of `ss` means. Range facts are left to the proof. -/
def resetOk (ss ssT : SState) (F : List (Nat × Term)) : Bool :=
  ssT.wf && ss.defs.take ssT.defs.length == ssT.defs && ssT.defs.all (·.avoids F) &&
  F.all (·.1 < inBase) &&
  F.all (·.2.wf ss.defs.length) && ssT.pc == ss.pc &&
  (List.range 32).all (fun r => ((ssT.reg (BitVec.ofNat 5 r)).subst F).same (ss.reg (BitVec.ofNat 5 r))) &&
  memSame (ssT.mem.map (Wr.subst F)) (mergeBlks ss.vi ss.defs (dedup ss.mem)) &&
  ssT.facts.all (fun f => ss.facts.any (Fact.same (f.subst F))) &&
  ssT.al.all (fun t => ss.al.any ((t.subst F).same ·)) &&
  (List.range ssT.vi.length).all (fun i => (lookupF F i).isSome || ssT.vi[i]? == ss.vi[i]?)

/-- The values of the target's references: those of `ss`, with `F` for the variables. -/
theorem reset_gam {ss ssT : SState} {F : List (Nat × Term)}
    (hpre : ss.defs.take ssT.defs.length = ssT.defs) (hav : ssT.defs.all (·.avoids F) = true)
    {r : Ref} (hr : r.wf ssT.defs.length = true) :
    ssT.Γ (ρ.subst F (ss.Γ ρ)) r = substΓ F (ss.Γ ρ) r := by
  simp only [SState.Γ]
  rw [vals_avoids hav]
  cases r with
  | var i =>
    simp only [gam, Env.subst, substΓ]
  | atom j =>
    simp only [Ref.wf, decide_eq_true_eq] at hr
    simp only [gam, substΓ]
    have hg : Grows ssT.defs ss.defs := ⟨ss.defs.drop ssT.defs.length, by
      conv => lhs; rw [← List.take_append_drop ssT.defs.length ss.defs]
      rw [hpre]⟩
    obtain ⟨zs, hz⟩ := vals_grows ρ hg
    rw [hz, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [vals_length]; exact hr)]

theorem reset_eval {ss ssT : SState} {F : List (Nat × Term)}
    (hpre : ss.defs.take ssT.defs.length = ssT.defs) (hav : ssT.defs.all (·.avoids F) = true)
    {t : Term} (ht : t.wf ssT.defs.length = true) :
    t.eval (ssT.Γ (ρ.subst F (ss.Γ ρ))) = (t.subst F).eval (ss.Γ ρ) := by
  rw [Term.subst_eval]
  apply Term.eval_congr
  intro p hp
  simp only [Term.wf, List.all_eq_true] at ht
  exact reset_gam hpre hav (ht p hp)

theorem reset_evalMem {ss ssT : SState} {F : List (Nat × Term)}
    (hpre : ss.defs.take ssT.defs.length = ssT.defs) (hav : ssT.defs.all (·.avoids F) = true)
    (hF : F.all (·.1 < inBase) = true) (m : BitVec 64 → BitVec 8) :
    ∀ ws : List Wr, (∀ w ∈ ws, w.wf ssT.defs.length = true) →
      evalMem (ssT.Γ (ρ.subst F (ss.Γ ρ))) m ws = evalMem (ss.Γ ρ) m (ws.map (Wr.subst F))
  | [], _ => rfl
  | w :: ws, hw => by
    have h1 := hw w (List.mem_cons_self ..)
    simp only [Wr.wf, Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [List.map_cons, evalMem_cons', evalMem_cons',
      reset_evalMem hpre hav hF m ws (fun w' h' => hw w' (List.mem_cons_of_mem _ h'))]
    apply Wr.layer_eq (w := w) (w' := w.subst F) _ (reset_eval hpre hav h1.1.1.1) rfl
      (reset_eval hpre hav h1.1.1.2)
    · have h2 := h1.2
      simp only [Wr.subst]
      unfold Wr.blkWf at h2
      cases e : w.blk with
      | none => trivial
      | some p =>
        rw [e] at h2
        simp only [Bool.and_eq_true] at h2
        exact ⟨reset_eval hpre hav h2.1, reset_eval hpre hav h2.2⟩
    · intro _ i
      simp only [inByte8, SState.Γ, gam, Env.subst]
      simp only [List.all_eq_true, decide_eq_true_eq] at hF
      rw [lookupF_none (fun p hp => by have := hF p hp; omega)]

theorem reg_ofNat (r : BitVec 5) : BitVec.ofNat 5 r.toNat = r := by simp

/-- **Reset.** A related state may be replaced by a target that `resetOk` accepts, with the
variables of `F` given the values of their terms; the proof supplies the ranges of these values
(`henv`) and the target's range facts (`hrf`). -/
theorem Rel.reset (h : Rel P ρ ss s) {ssT : SState} {F : List (Nat × Term)}
    (hok : resetOk ss ssT F = true)
    (henv : ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0)
    (hrf : ∀ f ∈ ssT.rf, f.2.1 ≤ ((f.1.subst F).eval (ss.Γ ρ)).toNat ∧
      ((f.1.subst F).eval (ss.Γ ρ)).toNat ≤ f.2.2) :
    Rel P (ρ.subst F (ss.Γ ρ)) ssT s := by
  simp only [resetOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hpre⟩, hav⟩, hIn⟩, hF⟩, hpc⟩, hregs⟩, hmem⟩, hfacts⟩, hal⟩, hvi⟩ := hok
  replace hav : ssT.defs.all (·.avoids F) = true := List.all_eq_true.mpr hav
  replace hIn : F.all (·.1 < inBase) = true := by simpa [List.all_eq_true] using hIn
  have wp := SState.wf_parts hwf
  refine ⟨hwf, ?_, h.known, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    simp only [Env.subst]
    cases e : lookupF F i with
    | some u => exact henv i u v e hv
    | none =>
      have hi : i < ssT.vi.length := by
        rcases Nat.lt_or_ge i ssT.vi.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hv; cases hv
      have := hvi i hi
      simp only [e, Option.isSome_none, Bool.false_or, beq_iff_eq] at this
      rw [this] at hv
      exact h.env i v hv
  · rw [h.pc, hpc]
  · intro r
    rw [h.regs r, reset_eval hpre hav (SState.reg_wf hwf r)]
    have := hregs r.toNat r.isLt
    rw [reg_ofNat] at this
    exact (Term.same_eval this _).symm
  · rw [h.mem, show (ρ.subst F (ss.Γ ρ)).mem = ρ.mem from rfl,
      reset_evalMem hpre hav hIn ρ.mem ssT.mem wp.mem, memSame_eval _ _ _ _ hmem,
      mergeBlks_eval (Γ := ss.Γ ρ) (boundsOk ρ ss.vi ss.defs h.env), dedup_eval]
  · intro f hf
    obtain ⟨g, hg, hs⟩ := hfacts f hf
    simp only [Fact.same, Fact.subst, Bool.and_eq_true, beq_iff_eq] at hs
    have ⟨wa, wb⟩ := Fact.wf_parts (wp.facts f hf)
    rw [reset_eval hpre hav wa, reset_eval hpre hav wb, Term.same_eval hs.1.1.2, Term.same_eval hs.1.2,
      hs.1.1.1, hs.2]
    exact h.facts g hg
  · intro t ht
    obtain ⟨u, hu, hs⟩ := hal t ht
    rw [reset_eval hpre hav (wp.al t ht), Term.same_eval hs]
    exact h.al u hu
  · intro f hf
    rw [reset_eval hpre hav (wp.rf f hf)]
    exact hrf f hf

end RV64.User.Env.SymExec
