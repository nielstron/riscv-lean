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

def Def.avoids (F : List (Nat × Term)) (d : Def) : Bool := d.args.all (·.avoids F)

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
  simp only [Def.avoids, List.all_eq_true] at h
  have h1 : ∀ t ∈ d.args, t.eval (gam (ρ.subst F Γ) vs) = t.eval (gam ρ vs) :=
    fun t ht => Term.eval_avoids (h t ht) vs
  have hm : (ρ.subst F Γ).mem = ρ.mem := rfl
  rw [hm]
  cases d <;> simp only [Def.args, List.mem_cons, forall_eq_or_imp,
    forall_eq, List.not_mem_nil, or_false] at h1 <;> simp only [Def.eval] <;>
    (try rw [h1.1, h1.2]) <;> (try rw [h1])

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
    | w2 :: rest => if w.addr == w2.addr && w2.n ≤ w.n then w :: rest else w :: w2 :: rest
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
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rw [evalMem_cons, evalMem_cons, ← ih, evalMem_cons, hc.1, wbytes_shadow _ _ _ _ hc.2]
      · rw [evalMem_cons, evalMem_cons, evalMem_cons, ← ih, evalMem_cons]
    · rename_i e
      rw [e] at ih
      rw [evalMem_cons, evalMem_cons, ← ih]

def Wr.subst (F : List (Nat × Term)) (w : Wr) : Wr := ⟨w.addr.subst F, w.n, w.val.subst F⟩

/-- the two lists of writes have the same effect for every value of the references -/
def memSame : List Wr → List Wr → Bool
  | [], [] => true
  | w :: ws, w' :: ws' => w.addr.same w'.addr && w.n == w'.n && w.val.same w'.val && memSame ws ws'
  | _, _ => false

theorem memSame_eval (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) :
    ∀ ws ws', memSame ws ws' = true → evalMem Γ m ws = evalMem Γ m ws'
  | [], [], _ => rfl
  | w :: ws, w' :: ws', h => by
    simp only [memSame, Bool.and_eq_true, beq_iff_eq] at h
    rw [evalMem_cons, evalMem_cons, memSame_eval Γ m ws ws' h.2, Term.same_eval h.1.1.1,
      Term.same_eval h.1.2, h.1.1.2]
  | [], _ :: _, h => by simp [memSame] at h
  | _ :: _, [], h => by simp [memSame] at h

theorem evalMem_subst (F : List (Nat × Term)) (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) :
    ∀ ws, evalMem Γ m (ws.map (Wr.subst F)) = evalMem (substΓ F Γ) m ws
  | [] => rfl
  | w :: ws => by
    rw [List.map_cons, evalMem_cons, evalMem_cons, evalMem_subst F Γ m ws]
    simp only [Wr.subst, Term.subst_eval]

/-! ## The check -/

def Fact.subst (F : List (Nat × Term)) (f : Fact) : Fact := ⟨f.op, f.a.subst F, f.b.subst F, f.res⟩

def Fact.same (f g : Fact) : Bool := f.op == g.op && f.a.same g.a && f.b.same g.b && f.res == g.res

/-- `ssT` is a reset of `ss` by `F`: every part of `ssT`, with the terms of `F` for its variables,
means what the corresponding part of `ss` means. Range facts are left to the proof. -/
def resetOk (ss ssT : SState) (F : List (Nat × Term)) : Bool :=
  ssT.wf && ss.defs.take ssT.defs.length == ssT.defs && ssT.defs.all (·.avoids F) &&
  F.all (·.2.wf ss.defs.length) && ssT.pc == ss.pc &&
  (List.range 32).all (fun r => ((ssT.reg (BitVec.ofNat 5 r)).subst F).same (ss.reg (BitVec.ofNat 5 r))) &&
  memSame (ssT.mem.map (Wr.subst F)) (dedup ss.mem) &&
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
    (m : BitVec 64 → BitVec 8) :
    ∀ ws : List Wr, (∀ w ∈ ws, w.wf ssT.defs.length = true) →
      evalMem (ssT.Γ (ρ.subst F (ss.Γ ρ))) m ws = evalMem (ss.Γ ρ) m (ws.map (Wr.subst F))
  | [], _ => rfl
  | w :: ws, hw => by
    have h1 := hw w (List.mem_cons_self ..)
    simp only [Wr.wf, Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [List.map_cons, evalMem_cons, evalMem_cons,
      reset_evalMem hpre hav m ws (fun w' h' => hw w' (List.mem_cons_of_mem _ h')),
      reset_eval hpre hav h1.1.1, reset_eval hpre hav h1.1.2]
    rfl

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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hpre⟩, hav⟩, hF⟩, hpc⟩, hregs⟩, hmem⟩, hfacts⟩, hal⟩, hvi⟩ := hok
  replace hav : ssT.defs.all (·.avoids F) = true := List.all_eq_true.mpr hav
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
      reset_evalMem hpre hav ρ.mem ssT.mem wp.mem, memSame_eval _ _ _ _ hmem, dedup_eval]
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
