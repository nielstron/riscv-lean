import RISCV.User.Env.SymExec.Term

/-!
# Ranges of terms

A term's value is its linear combination computed in the integers and taken modulo `2^64`
(`toNat_eval`). Bounds on the references (`refBounds`: the declared range of a variable, the
size of an atom that is a few loaded bytes or extracted bits) give bounds on that integer
(`termRange`), from which the executor decides that two memory accesses do not overlap or that
an access lies inside a mapped region.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- What is known of a variable: `lo ≤ v ≤ hi` and `al ∣ v`. -/
structure VarInfo where
  lo : Nat
  hi : Nat
  al : Nat := 1
  deriving DecidableEq, Repr

def EnvOk (ρ : Env) (vi : List VarInfo) : Prop :=
  ∀ i (v : VarInfo), vi[i]? = some v →
    v.lo ≤ (ρ.var i).toNat ∧ (ρ.var i).toNat ≤ v.hi ∧ (ρ.var i).toNat % v.al = 0

/-- An upper bound of the value of an atom with this definition. -/
def Def.hiBound : Def → Nat
  | .load n _ => if n ≤ 8 then 2 ^ (8 * n) - 1 else 2 ^ 64 - 1
  | .extract _ bits _ => if bits ≤ 64 then 2 ^ bits - 1 else 2 ^ 64 - 1
  | .inb _ => 255
  | _ => 2 ^ 64 - 1

def refBounds (vi : List VarInfo) (defs : List Def) : Ref → Nat × Nat
  | .var i => match vi[i]? with
    | some v => (v.lo, v.hi)
    | none => (0, 2 ^ 64 - 1)
  | .atom j => match defs[j]? with
    | some d => (0, d.hiBound)
    | none => (0, 2 ^ 64 - 1)

def ivalTs (Γ : Ref → BitVec 64) : List (Ref × BitVec 64) → Int
  | [] => 0
  | (r, c) :: ts => c.toInt * (Γ r).toNat + ivalTs Γ ts

/-- The term computed in the integers, coefficients read as signed. -/
def Term.ival (Γ : Ref → BitVec 64) (t : Term) : Int := t.k.toInt + ivalTs Γ t.ts

def tsRange (vi : List VarInfo) (defs : List Def) : List (Ref × BitVec 64) → Int × Int
  | [] => (0, 0)
  | (r, c) :: ts =>
    let b := refBounds vi defs r
    let R := tsRange vi defs ts
    let ci := c.toInt
    if 0 ≤ ci then (ci * b.1 + R.1, ci * b.2 + R.2) else (ci * b.2 + R.1, ci * b.1 + R.2)

def termRange (vi : List VarInfo) (defs : List Def) (t : Term) : Int × Int :=
  let R := tsRange vi defs t.ts
  (t.k.toInt + R.1, t.k.toInt + R.2)

/-! ## The value modulo `2^64` -/

theorem toInt_emod (c : BitVec 64) : c.toInt % 2 ^ 64 = (c.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := c.isLt
  split <;> omega

theorem M64 : ((2 : Int) ^ 64) = 18446744073709551616 := rfl

theorem evalTs_toNat (Γ : Ref → BitVec 64) :
    ∀ ts, ((evalTs Γ ts).toNat : Int) = ivalTs Γ ts % 2 ^ 64
  | [] => by simp [evalTs, ivalTs]
  | (r, c) :: ts => by
    have ih := evalTs_toNat Γ ts
    simp only [evalTs, ivalTs, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toInt_eq_toNat_cond]
    have h1 := (Γ r).isLt
    have h2 := c.isLt
    have h3 := (evalTs Γ ts).isLt
    generalize (Γ r).toNat = x at *
    generalize c.toNat = cn at *
    generalize (evalTs Γ ts).toNat = e at *
    generalize ivalTs Γ ts = I at *
    have hp : ((cn * x : Nat) : Int) = (cn : Int) * (x : Int) := Int.natCast_mul cn x
    generalize cn * x = Pn at *
    split
    · rw [← hp]; omega
    · rw [Int.sub_mul, ← hp]; omega

theorem toNat_eval (Γ : Ref → BitVec 64) (t : Term) :
    ((t.eval Γ).toNat : Int) = t.ival Γ % 2 ^ 64 := by
  simp only [Term.eval, Term.ival, BitVec.toNat_add, BitVec.toInt_eq_toNat_cond]
  have ih := evalTs_toNat Γ t.ts
  have h2 := t.k.isLt
  generalize t.k.toNat = k at *
  generalize (evalTs Γ t.ts).toNat = e at *
  generalize ivalTs Γ t.ts = I at *
  split <;> omega

/-! ## Bounds -/

/-- Every reference lies within its bounds. -/
def BoundsOk (vi : List VarInfo) (defs : List Def) (Γ : Ref → BitVec 64) : Prop :=
  ∀ r, (refBounds vi defs r).1 ≤ (Γ r).toNat ∧ (Γ r).toNat ≤ (refBounds vi defs r).2

theorem tsRange_sound {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) :
    ∀ ts, (tsRange vi defs ts).1 ≤ ivalTs Γ ts ∧ ivalTs Γ ts ≤ (tsRange vi defs ts).2
  | [] => by simp [tsRange, ivalTs]
  | (r, c) :: ts => by
    have ih := tsRange_sound hb ts
    have ⟨h1, h2⟩ := hb r
    simp only [tsRange, ivalTs]
    generalize (refBounds vi defs r).1 = lo at *
    generalize (refBounds vi defs r).2 = hi at *
    generalize (Γ r).toNat = x at *
    generalize c.toInt = ci
    split
    · rename_i hc
      have a1 : ci * lo ≤ ci * x := Int.mul_le_mul_of_nonneg_left (by omega) hc
      have a2 : ci * x ≤ ci * hi := Int.mul_le_mul_of_nonneg_left (by omega) hc
      constructor <;> omega
    · rename_i hc
      have a1 : ci * hi ≤ ci * x := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      have a2 : ci * x ≤ ci * lo := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      constructor <;> omega

theorem termRange_sound {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) (t : Term) :
    (termRange vi defs t).1 ≤ t.ival Γ ∧ t.ival Γ ≤ (termRange vi defs t).2 := by
  have := tsRange_sound hb t.ts
  simp only [termRange, Term.ival]
  omega

/-- If a term's integer value lies in `[0, 2^64)`, it is the value. -/
theorem toNat_eval_of_range {Γ : Ref → BitVec 64} {t : Term} {L H : Int}
    (hr : L ≤ t.ival Γ ∧ t.ival Γ ≤ H) (h0 : 0 ≤ L) (h1 : H < 2 ^ 64) :
    ((t.eval Γ).toNat : Int) = t.ival Γ := by
  rw [toNat_eval, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Bounds of the value of `t`, when its range does not wrap. -/
def natRange (vi : List VarInfo) (defs : List Def) (t : Term) : Option (Nat × Nat) :=
  let R := termRange vi defs t
  if 0 ≤ R.1 ∧ R.2 < 2 ^ 64 then some (R.1.toNat, R.2.toNat) else none

theorem natRange_sound {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {t : Term} {lo hi : Nat} (h : natRange vi defs t = some (lo, hi)) :
    lo ≤ (t.eval Γ).toNat ∧ (t.eval Γ).toNat ≤ hi := by
  unfold natRange at h
  dsimp only at h
  split at h
  · rename_i hc
    injection h with h; injection h with h1 h2
    have hr := termRange_sound hb t
    have e := toNat_eval_of_range hr hc.1 hc.2
    omega
  · cases h

theorem readLE_lt (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ∀ n, n ≤ 8 → (readLE m a n).toNat < 2 ^ (8 * n)
  | 0, _ => by simp [readLE]
  | n + 1, h => by
    have ih := readLE_lt m a n (by omega)
    simp only [readLE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have hb := (m (a + BitVec.ofNat 64 n)).isLt
    generalize (m (a + BitVec.ofNat 64 n)).toNat = b at *
    have e1 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
    rw [e1]
    have e2 : b <<< (8 * n) = b * 2 ^ (8 * n) := Nat.shiftLeft_eq _ _
    rw [e2]
    have h3 : b * 2 ^ (8 * n) < 2 ^ (8 * n) * 256 := by
      rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    have h4 : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
    have h5 : 2 ^ (8 * (n + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : b * 2 ^ (8 * n) % 2 ^ 64 = b * 2 ^ (8 * n) := Nat.mod_eq_of_lt (by omega)
    have h7 : b * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ (by omega)
    rw [h6, Nat.mod_eq_of_lt (by omega)]
    omega

theorem Def.eval_le_hiBound (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (d : Def) :
    (d.eval Γ m).toNat ≤ d.hiBound := by
  have hlt := (d.eval Γ m).isLt
  cases d with
  | load n a =>
    simp only [Def.hiBound]
    split
    · have := readLE_lt m (a.eval Γ) n (by assumption)
      simp only [Def.eval]; omega
    · omega
  | extract off bits a =>
    simp only [Def.hiBound]
    split
    · simp only [Def.eval, BitVec.toNat_setWidth]
      have := Nat.mod_lt ((a.eval Γ >>> off).toNat) (Nat.two_pow_pos bits)
      have : (a.eval Γ >>> off).toNat % 2 ^ bits % 2 ^ 64 ≤ (a.eval Γ >>> off).toNat % 2 ^ bits :=
        Nat.mod_le _ _
      omega
    · omega
  | inb a =>
    simp only [Def.hiBound, Def.eval, inByte, inByte8, BitVec.toNat_setWidth]
    have := Nat.mod_lt ((Γ (.var (inBase + (a.eval Γ).toNat))).toNat) (show 0 < 2 ^ 8 by decide)
    have : (Γ (.var (inBase + (a.eval Γ).toNat))).toNat % 2 ^ 8 % 2 ^ 64 ≤
        (Γ (.var (inBase + (a.eval Γ).toNat))).toNat % 2 ^ 8 := Nat.mod_le _ _
    omega
  | _ => simp only [Def.hiBound]; omega

theorem vals_getD (ρ : Env) (defs : List Def) (j : Nat) :
    (∃ d Γ, defs[j]? = some d ∧ (vals ρ defs).getD j 0 = d.eval Γ ρ.mem) ∨
      (defs[j]? = none ∧ (vals ρ defs).getD j 0 = 0) := by
  have key : ∀ (ds : List Def) (vs : List (BitVec 64)), ∀ j,
      (j < vs.length → (ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs).getD j 0 = vs.getD j 0) ∧
      (vs.length ≤ j → ((∃ d Γ, ds[j - vs.length]? = some d ∧
          (ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs).getD j 0 = d.eval Γ ρ.mem) ∨
        (ds[j - vs.length]? = none ∧
          (ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs).getD j 0 = 0))) := by
    intro ds
    induction ds with
    | nil =>
      intro vs j
      refine ⟨fun _ => rfl, fun h => Or.inr ⟨by simp, ?_⟩⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    | cons d ds ih =>
      intro vs j
      simp only [List.foldl_cons]
      have ih' := ih (vs ++ [d.eval (gam ρ vs) ρ.mem]) j
      simp only [List.length_append, List.length_cons, List.length_nil] at ih'
      constructor
      · intro hj
        rw [ih'.1 (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      · intro hj
        by_cases he : j = vs.length
        · subst he
          left
          refine ⟨d, gam ρ vs, by simp, ?_⟩
          rw [ih'.1 (by omega)]
          simp [List.getD_eq_getElem?_getD]
        · have := ih'.2 (by omega)
          have e : j - vs.length = (j - (vs.length + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact this
  have := (key defs [] j).2 (Nat.zero_le _)
  simpa [vals] using this

theorem boundsOk (ρ : Env) (vi : List VarInfo) (defs : List Def) (h : EnvOk ρ vi) :
    BoundsOk vi defs (gam ρ (vals ρ defs)) := by
  intro r
  cases r with
  | var i =>
    simp only [refBounds, gam]
    split
    · rename_i v hv; have := h i v hv; omega
    · have := (ρ.var i).isLt; omega
  | atom j =>
    simp only [refBounds, gam]
    rcases vals_getD ρ defs j with ⟨d, Γ, hd, he⟩ | ⟨hd, he⟩
    · simp only [hd, he]; have := Def.eval_le_hiBound Γ ρ.mem d; omega
    · simp only [hd, he]; simp

end RV64.User.Env.SymExec
