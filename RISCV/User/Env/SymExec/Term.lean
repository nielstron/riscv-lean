import RISCV.User.Env.Run

/-!
# Symbolic values

The symbolic executor (`SymExec/Step.lean`) runs machine code on states whose registers and memory
hold *terms* instead of numbers. A term is a linear combination `k + Σ cᵢ·rᵢ` (arithmetic modulo
`2^64`) of *references*: input variables (`Ref.var i`, given by an environment `Env`) and atoms
(`Ref.atom j`): values the run computed with an operation that is not linear, each defined once
in a list of definitions (`Def`) by an operation on earlier terms.

Keeping linear arithmetic in normal form decides most address comparisons the executor needs:
`(sp + 8) - (sp + 16)` is the constant `-8`, whatever the stack pointer. A comparison it cannot
decide this way it decides from the ranges of the variables (`VarInfo`).

Everything here is ordinary Lean that the kernel evaluates; the meaning of terms is `Term.eval`,
and the lemmas say that the operations on terms are the operations on their values.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- A reference: an input variable or an atom. -/
inductive Ref
  | var (i : Nat)
  | atom (j : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The linear combination `k + Σ c * r`. -/
structure Term where
  k : BitVec 64
  ts : List (Ref × BitVec 64)
  deriving DecidableEq, Repr, Inhabited

/-- The environment: the values of the variables and the memory before the run. -/
structure Env where
  var : Nat → BitVec 64
  mem : BitVec 64 → BitVec 8

/-! ## Linear combinations -/

def evalTs (Γ : Ref → BitVec 64) : List (Ref × BitVec 64) → BitVec 64
  | [] => 0
  | (r, c) :: ts => c * Γ r + evalTs Γ ts

def Term.eval (Γ : Ref → BitVec 64) (t : Term) : BitVec 64 := t.k + evalTs Γ t.ts

def Term.const (k : BitVec 64) : Term := ⟨k, []⟩
def Term.ofRef (r : Ref) : Term := ⟨0, [(r, 1)]⟩

/-- `ts` plus `c * r` -/
def insertT (r : Ref) (c : BitVec 64) : List (Ref × BitVec 64) → List (Ref × BitVec 64)
  | [] => if c = 0 then [] else [(r, c)]
  | (r', c') :: ts =>
    if r' = r then (if c' + c = 0 then ts else (r', c' + c) :: ts) else (r', c') :: insertT r c ts

def addTs (ts : List (Ref × BitVec 64)) : List (Ref × BitVec 64) → List (Ref × BitVec 64)
  | [] => ts
  | (r, c) :: us => addTs (insertT r c ts) us

def Term.add (t u : Term) : Term := ⟨t.k + u.k, addTs t.ts u.ts⟩

def scaleTs (c : BitVec 64) : List (Ref × BitVec 64) → List (Ref × BitVec 64)
  | [] => []
  | (r, d) :: ts => if c * d = 0 then scaleTs c ts else (r, c * d) :: scaleTs c ts

def Term.scale (c : BitVec 64) (t : Term) : Term := ⟨c * t.k, scaleTs c t.ts⟩
def Term.sub (t u : Term) : Term := t.add (u.scale (-1))
def Term.addK (t : Term) (k : BitVec 64) : Term := ⟨t.k + k, t.ts⟩

def Term.asConst (t : Term) : Option (BitVec 64) := if t.ts.isEmpty then some t.k else none

theorem evalTs_insertT (Γ : Ref → BitVec 64) (r : Ref) (c : BitVec 64) :
    ∀ ts, evalTs Γ (insertT r c ts) = c * Γ r + evalTs Γ ts
  | [] => by
    unfold insertT; split
    · subst_vars; simp [evalTs]
    · simp [evalTs]
  | (r', c') :: ts => by
    unfold insertT
    split
    · subst_vars
      split
      · rename_i h
        have : c' = -c := by grind
        subst this; simp only [evalTs]; grind
      · simp only [evalTs]; grind
    · simp only [evalTs, evalTs_insertT Γ r c ts]; grind

theorem evalTs_addTs (Γ : Ref → BitVec 64) :
    ∀ ts us, evalTs Γ (addTs ts us) = evalTs Γ ts + evalTs Γ us
  | ts, [] => by simp [addTs, evalTs]
  | ts, (r, c) :: us => by
    simp only [addTs, evalTs_addTs Γ _ us, evalTs_insertT, evalTs]; grind

theorem evalTs_scaleTs (Γ : Ref → BitVec 64) (c : BitVec 64) :
    ∀ ts, evalTs Γ (scaleTs c ts) = c * evalTs Γ ts
  | [] => by simp [scaleTs, evalTs]
  | (r, d) :: ts => by
    unfold scaleTs
    split
    · rename_i h
      simp only [evalTs, evalTs_scaleTs Γ c ts]
      have : c * (d * Γ r) = 0 := by rw [← BitVec.mul_assoc, h]; simp
      grind
    · simp only [evalTs, evalTs_scaleTs Γ c ts]; grind

@[simp] theorem Term.eval_const (Γ : Ref → BitVec 64) (k : BitVec 64) : (Term.const k).eval Γ = k := by
  simp [Term.const, Term.eval, evalTs]

@[simp] theorem Term.eval_ofRef (Γ : Ref → BitVec 64) (r : Ref) : (Term.ofRef r).eval Γ = Γ r := by
  simp [Term.ofRef, Term.eval, evalTs]

@[simp] theorem Term.eval_add (Γ : Ref → BitVec 64) (t u : Term) :
    (t.add u).eval Γ = t.eval Γ + u.eval Γ := by
  simp only [Term.add, Term.eval, evalTs_addTs]; grind

@[simp] theorem Term.eval_scale (Γ : Ref → BitVec 64) (c : BitVec 64) (t : Term) :
    (t.scale c).eval Γ = c * t.eval Γ := by
  simp only [Term.scale, Term.eval, evalTs_scaleTs]; grind

@[simp] theorem Term.eval_sub (Γ : Ref → BitVec 64) (t u : Term) :
    (t.sub u).eval Γ = t.eval Γ - u.eval Γ := by
  simp only [Term.sub, Term.eval_add, Term.eval_scale]; grind

@[simp] theorem Term.eval_addK (Γ : Ref → BitVec 64) (t : Term) (k : BitVec 64) :
    (t.addK k).eval Γ = t.eval Γ + k := by
  simp only [Term.addK, Term.eval]; grind

theorem Term.eval_of_asConst {t : Term} {k : BitVec 64} (h : t.asConst = some k) (Γ : Ref → BitVec 64) :
    t.eval Γ = k := by
  unfold Term.asConst at h
  split at h
  · rename_i he; cases h; cases t; simp_all [Term.eval, evalTs]
  · cases h

/-! ## Atoms -/

/-- The value of `n ≤ 8` bytes of `m` at `a`, little-endian, zero-extended. -/
def readLE (m : BitVec 64 → BitVec 8) (a : BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => readLE m a n + ((m (a + BitVec.ofNat 64 n)).setWidth 64 <<< (8 * n))

/-- How an atom is computed from earlier terms. -/
inductive Def
  | op (o : ROp) (a b : Term)
  | opImm (o : IOp) (imm : BitVec 12) (a : Term)
  | sh (o : ShOp) (s : BitVec 6) (a : Term)
  | shW (o : ShWOp) (s : BitVec 5) (a : Term)
  | un (o : UOp) (a : Term)
  /-- `n` bytes of the memory before the run, at `a` (`readLE`) -/
  | load (n : Nat) (a : Term)
  /-- `bits` bits of `a` from bit `off` on, zero-extended -/
  | extract (off bits : Nat) (a : Term)
  /-- the low `bits` bits of `a`, sign-extended -/
  | sext (bits : Nat) (a : Term)
  /-- byte `a` of the program's input (stdin): variable `inBase + a` (`inByte`) -/
  | inb (a : Term)
  deriving DecidableEq, Repr, Inhabited

/-- Input byte `i` is variable `inBase + i`: input bytes and the other variables never meet. -/
def inBase : Nat := 2 ^ 32

/-- input byte `i` as `Γ` gives it -/
def inByte8 (Γ : Ref → BitVec 64) (i : Nat) : BitVec 8 := (Γ (.var (inBase + i))).setWidth 8

/-- input byte `i`, zero-extended -/
def inByte (Γ : Ref → BitVec 64) (i : Nat) : BitVec 64 := (inByte8 Γ i).setWidth 64

def Def.eval (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) : Def → BitVec 64
  | .op o a b => evalOp o (a.eval Γ) (b.eval Γ)
  | .opImm o imm a => evalOpImm o imm (a.eval Γ)
  | .sh o s a => evalShift o s (a.eval Γ)
  | .shW o s a => evalShiftW o s (a.eval Γ)
  | .un o a => evalUnary o (a.eval Γ)
  | .load n a => readLE m (a.eval Γ) n
  | .extract off bits a => ((a.eval Γ) >>> off).setWidth bits |>.setWidth 64
  | .sext bits a => ((a.eval Γ).setWidth bits).signExtend 64
  | .inb a => inByte Γ (a.eval Γ).toNat

/-- The value of `d` if its arguments are constants and it does not read memory. -/
def Def.evalConst (d : Def) : Option (BitVec 64) :=
  let c (t : Term) := t.asConst
  match d with
  | .op o a b => do pure (evalOp o (← c a) (← c b))
  | .opImm o imm a => do pure (evalOpImm o imm (← c a))
  | .sh o s a => do pure (evalShift o s (← c a))
  | .shW o s a => do pure (evalShiftW o s (← c a))
  | .un o a => do pure (evalUnary o (← c a))
  | .load _ _ => none
  | .extract off bits a => do pure (((← c a) >>> off).setWidth bits |>.setWidth 64)
  | .sext bits a => do pure (((← c a).setWidth bits).signExtend 64)
  | .inb _ => none

theorem Def.evalConst_eq {d : Def} {v : BitVec 64} (h : d.evalConst = some v)
    (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) : d.eval Γ m = v := by
  cases d <;> simp only [Def.evalConst, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  all_goals first
    | (obtain ⟨x, hx, y, hy, rfl⟩ := h
       simp [Def.eval, Term.eval_of_asConst hx, Term.eval_of_asConst hy])
    | (obtain ⟨x, hx, rfl⟩ := h
       simp [Def.eval, Term.eval_of_asConst hx])
    | cases h

/-- The values of the atoms defined by `defs`, in order: each is evaluated with the values of
the atoms before it. -/
def gam (ρ : Env) (vs : List (BitVec 64)) : Ref → BitVec 64
  | .var i => ρ.var i
  | .atom j => vs.getD j 0

def vals (ρ : Env) (defs : List Def) : List (BitVec 64) :=
  defs.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) []

theorem vals_append (ρ : Env) (defs : List Def) (d : Def) :
    vals ρ (defs ++ [d]) = vals ρ defs ++ [d.eval (gam ρ (vals ρ defs)) ρ.mem] := by
  simp [vals, List.foldl_append]

theorem vals_length (ρ : Env) (defs : List Def) : (vals ρ defs).length = defs.length := by
  have : ∀ (ds : List Def) (vs : List (BitVec 64)),
      (ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs).length = vs.length + ds.length := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih => intro vs; simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
        List.length_nil]; omega
  have := this defs []
  simp only [List.length_nil, Nat.zero_add] at this
  exact this

/-! ## Well-formed terms: atoms that exist -/

def Ref.wf (N : Nat) : Ref → Bool
  | .var _ => true
  | .atom j => j < N

def Term.wf (N : Nat) (t : Term) : Bool := t.ts.all fun p => p.1.wf N

def Def.args : Def → List Term
  | .op _ a b => [a, b]
  | .opImm _ _ a | .sh _ _ a | .shW _ _ a | .un _ a | .load _ a | .extract _ _ a | .sext _ a
  | .inb a => [a]

def Def.wf (N : Nat) (d : Def) : Bool := d.args.all (·.wf N)

theorem gam_append (ρ : Env) (vs ws : List (BitVec 64)) (r : Ref) (h : r.wf vs.length) :
    gam ρ (vs ++ ws) r = gam ρ vs r := by
  cases r with
  | var i => rfl
  | atom j =>
    simp only [Ref.wf, decide_eq_true_eq] at h
    simp [gam, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem evalTs_congr {Γ Γ' : Ref → BitVec 64} :
    ∀ ts : List (Ref × BitVec 64), (∀ p ∈ ts, Γ p.1 = Γ' p.1) → evalTs Γ ts = evalTs Γ' ts
  | [] , _ => rfl
  | (r, c) :: ts, h => by
    simp only [evalTs, h (r, c) (List.mem_cons_self ..),
      evalTs_congr ts (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem Term.eval_congr {Γ Γ' : Ref → BitVec 64} {t : Term} (h : ∀ p ∈ t.ts, Γ p.1 = Γ' p.1) :
    t.eval Γ = t.eval Γ' := by
  simp only [Term.eval, evalTs_congr t.ts h]

theorem Term.eval_append (ρ : Env) (vs ws : List (BitVec 64)) {t : Term} (h : t.wf vs.length) :
    t.eval (gam ρ (vs ++ ws)) = t.eval (gam ρ vs) := by
  apply Term.eval_congr
  intro p hp
  simp only [Term.wf, List.all_eq_true] at h
  exact gam_append ρ vs ws p.1 (h p hp)

theorem Def.eval_append (ρ : Env) (vs ws : List (BitVec 64)) {d : Def} (h : d.wf vs.length) :
    d.eval (gam ρ (vs ++ ws)) ρ.mem = d.eval (gam ρ vs) ρ.mem := by
  simp only [Def.wf, List.all_eq_true] at h
  have h1 : ∀ t ∈ d.args, t.eval (gam ρ (vs ++ ws)) = t.eval (gam ρ vs) :=
    fun t ht => Term.eval_append ρ vs ws (h t ht)
  cases d <;> simp only [Def.args, List.mem_cons, forall_eq_or_imp,
    forall_eq, List.not_mem_nil, or_false] at h1 <;> simp only [Def.eval] <;>
    (try rw [h1.1, h1.2]) <;> (try rw [h1]) <;> rfl

theorem Term.wf_mono {N N' : Nat} {t : Term} (h : t.wf N) (hN : N ≤ N') : t.wf N' := by
  simp only [Term.wf, List.all_eq_true] at *
  intro p hp
  have := h p hp
  cases hr : p.1 <;> simp_all [Ref.wf]; omega

/-! ### Well-formedness of the operations -/

def AllWf (N : Nat) (ts : List (Ref × BitVec 64)) : Prop := ∀ p ∈ ts, p.1.wf N = true

theorem allWf_iff {N : Nat} {t : Term} : t.wf N = true ↔ AllWf N t.ts := by
  simp [Term.wf, AllWf, List.all_eq_true]

theorem allWf_insertT {N : Nat} {r : Ref} {c : BitVec 64} (hr : r.wf N) :
    ∀ ts, AllWf N ts → AllWf N (insertT r c ts)
  | [], _ => by
    unfold insertT; split
    · intro p hp; cases hp
    · intro p hp; simp at hp; subst hp; exact hr
  | (r', c') :: ts, h => by
    unfold insertT
    have h1 : r'.wf N := h (r', c') (List.mem_cons_self ..)
    have h2 : AllWf N ts := fun p hp => h p (List.mem_cons_of_mem _ hp)
    split
    · split
      · exact h2
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h1
        · exact h2 p hp
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h1
      · exact allWf_insertT hr ts h2 p hp

theorem allWf_addTs {N : Nat} : ∀ ts us, AllWf N ts → AllWf N us → AllWf N (addTs ts us)
  | ts, [], h, _ => h
  | ts, (r, c) :: us, h, hu => by
    simp only [addTs]
    exact allWf_addTs _ us (allWf_insertT (hu (r, c) (List.mem_cons_self ..)) ts h)
      (fun p hp => hu p (List.mem_cons_of_mem _ hp))

theorem allWf_scaleTs {N : Nat} (c : BitVec 64) : ∀ ts, AllWf N ts → AllWf N (scaleTs c ts)
  | [], _ => fun _ hp => by cases hp
  | (r, d) :: ts, h => by
    have h2 : AllWf N ts := fun p hp => h p (List.mem_cons_of_mem _ hp)
    unfold scaleTs
    split
    · exact allWf_scaleTs c ts h2
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h (r, d) (List.mem_cons_self ..)
      · exact allWf_scaleTs c ts h2 p hp

theorem Term.wf_add {N : Nat} {t u : Term} (ht : t.wf N) (hu : u.wf N) : (t.add u).wf N := by
  rw [allWf_iff] at *; exact allWf_addTs _ _ ht hu

theorem Term.wf_scale {N : Nat} {t : Term} (c : BitVec 64) (ht : t.wf N) : (t.scale c).wf N := by
  rw [allWf_iff] at *; exact allWf_scaleTs c _ ht

theorem Term.wf_sub {N : Nat} {t u : Term} (ht : t.wf N) (hu : u.wf N) : (t.sub u).wf N :=
  Term.wf_add ht (Term.wf_scale _ hu)

theorem Term.wf_addK {N : Nat} {t : Term} (k : BitVec 64) (ht : t.wf N) : (t.addK k).wf N := ht

@[simp] theorem Term.wf_const (N : Nat) (k : BitVec 64) : (Term.const k).wf N := by
  simp [Term.const, Term.wf]

end RV64.User.Env.SymExec
