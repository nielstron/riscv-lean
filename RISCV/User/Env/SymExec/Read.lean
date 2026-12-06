import RISCV.User.Env.SymExec.Mem

/-!
# Loads from symbolic memory

`readSym P vi ws a n defs` is the value of the `n ≤ 8` bytes at `a` (little-endian,
zero-extended) in the memory `ws`, as a term, with the atoms it had to define appended to `defs`;
`none` when it cannot tell which write the bytes come from. `readSym_sound` says the term's value
is `readLE` of the memory.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- `n` bytes at `a` in the memory before the run. -/
def readBase (P : Prog) (a : Term) (n : Nat) (defs : List Def) : Term × List Def :=
  match a.asConst with
  | some c => match knownLE P c n with
    | some v => (Term.const v, defs)
    | none => alloc (.load n a) defs
  | none => alloc (.load n a) defs

/-- one byte at `a` -/
def readByte (P : Prog) (vi : List VarInfo) : List Wr → Term → List Def → Option Term × List Def
  | [], a, defs => let r := readBase P a 1 defs; (some r.1, r.2)
  | w :: ws, a, defs =>
    match relOf vi defs a 1 w.addr w.n with
    | .disjoint => readByte P vi ws a defs
    | .inside d => let r := allocS vi (.extract (8 * d) 8 w.val) defs; (some r.1, r.2)
    | _ => (none, defs)

/-- the first `i` bytes at `a`, one by one -/
def readBytes (P : Prog) (vi : List VarInfo) (ws : List Wr) (a : Term) :
    Nat → List Def → Option Term × List Def
  | 0, defs => (some (Term.const 0), defs)
  | i + 1, defs =>
    match readBytes P vi ws a i defs with
    | (some acc, d1) =>
      match readByte P vi ws (a.addK (BitVec.ofNat 64 i)) d1 with
      | (some b, d2) => (some (acc.add (b.scale (BitVec.ofNat 64 (2 ^ (8 * i))))), d2)
      | (none, d2) => (none, d2)
    | (none, d1) => (none, d1)

def readSym (P : Prog) (vi : List VarInfo) : List Wr → Term → Nat → List Def → Option Term × List Def
  | [], a, n, defs => let r := readBase P a n defs; (some r.1, r.2)
  | w :: ws, a, n, defs =>
    match relOf vi defs a n w.addr w.n with
    | .disjoint => readSym P vi ws a n defs
    | .inside d =>
      if d = 0 ∧ n = 8 then (some w.val, defs)
      else let r := allocS vi (.extract (8 * d) (8 * n) w.val) defs; (some r.1, r.2)
    | .part => readBytes P vi (w :: ws) a n defs
    | .unknown => (none, defs)

/-! ## Soundness -/

section
variable {P : Prog} {vi : List VarInfo} {ρ : Env}

/-- What a read guarantees: the definitions grew, the term is well formed and has the value
`v` once the new atoms are defined. -/
def ReadOk (ρ : Env) (defs defs' : List Def) (t : Term) (v : BitVec 64) : Prop :=
  Grows defs defs' ∧ t.wf defs'.length ∧ t.eval (gam ρ (vals ρ defs')) = v

theorem readBase_sound (hk : Known P ρ.mem) {a : Term} {n : Nat} {defs defs' : List Def} {t : Term}
    (ha : a.wf defs.length) (h : readBase P a n defs = (t, defs')) :
    ReadOk ρ defs defs' t (readLE ρ.mem (a.eval (gam ρ (vals ρ defs))) n) := by
  have hl : (Def.load n a).wf defs.length := by simp [Def.wf, Def.args, ha]
  unfold readBase at h
  split at h
  · rename_i c hc
    split at h
    · rename_i v hv
      cases h
      refine ⟨Grows.refl _, by simp [Term.const, Term.wf], ?_⟩
      rw [Term.eval_const, Term.eval_of_asConst hc, knownLE_sound hk c n v hv]
    · exact alloc_sound ρ h hl
  · exact alloc_sound ρ h hl

theorem readLE_one (m : BitVec 64 → BitVec 8) (a : BitVec 64) : readLE m a 1 = (m a).setWidth 64 := by
  simp [readLE]

theorem twoPow_eq (k : Nat) : BitVec.twoPow 64 k = BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]

theorem Wr.wf_parts {N : Nat} {w : Wr} (h : w.wf N) : w.addr.wf N ∧ w.val.wf N ∧ w.n ≤ 8 := by
  simp only [Wr.wf, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem readByte_sound (hk : Known P ρ.mem) (henv : EnvOk ρ vi) :
    ∀ (ws : List Wr) (a : Term) (defs defs' : List Def) (t : Term),
      (∀ w ∈ ws, w.wf defs.length) → a.wf defs.length →
      readByte P vi ws a defs = (some t, defs') →
      ReadOk ρ defs defs' t (readLE (evalMem (gam ρ (vals ρ defs)) ρ.mem ws) (a.eval (gam ρ (vals ρ defs))) 1)
  | [], a, defs, defs', t, _, ha, h => by
    simp only [readByte] at h
    injection h with h1 h2; cases h1; cases h2
    exact readBase_sound hk ha rfl
  | w :: ws, a, defs, defs', t, hws, ha, h => by
    have hw := Wr.wf_parts (hws w (List.mem_cons_self ..))
    have hb := boundsOk ρ vi defs henv
    simp only [readByte] at h
    split at h
    · rename_i hr
      have ⟨h1, h2⟩ := relOf_disjoint hb hr
      rw [readLE_cons_disjoint h1 (by simpa using h2)]
      exact readByte_sound hk henv ws a defs defs' t (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) ha h
    · rename_i d hr
      have ⟨h1, h2⟩ := relOf_inside (gam ρ (vals ρ defs)) hr
      injection h with h3 h4; cases h3; cases h4
      rw [readLE_cons_inside h1 h2 hw.2.2]
      have := allocS_sound ρ henv (show allocS vi (.extract (8 * d) 8 w.val) defs =
          ((allocS vi (.extract (8 * d) 8 w.val) defs).1, (allocS vi (.extract (8 * d) 8 w.val) defs).2) from rfl)
        (by simp [Def.wf, Def.args, hw.2.1])
      refine ⟨this.1, this.2.1, ?_⟩
      rw [this.2.2]
      simp [Def.eval]
    · cases h

theorem readBytes_sound (hk : Known P ρ.mem) (henv : EnvOk ρ vi) (ws : List Wr) (a : Term) :
    ∀ (i : Nat) (defs defs' : List Def) (t : Term),
      (∀ w ∈ ws, w.wf defs.length) → a.wf defs.length →
      readBytes P vi ws a i defs = (some t, defs') →
      ReadOk ρ defs defs' t (readLE (evalMem (gam ρ (vals ρ defs)) ρ.mem ws) (a.eval (gam ρ (vals ρ defs))) i)
  | 0, defs, defs', t, _, _, h => by
    simp only [readBytes] at h
    injection h with h1 h2; cases h1; cases h2
    exact ⟨Grows.refl _, by simp [Term.const, Term.wf], by simp [readLE]⟩
  | i + 1, defs, defs', t, hws, ha, h => by
    simp only [readBytes] at h
    split at h
    · rename_i acc d1 hr1
      split at h
      · rename_i b d2 hr2
        injection h with h1 h2; cases h1; cases h2
        have ⟨g1, w1, e1⟩ := readBytes_sound hk henv ws a i defs d1 acc hws ha hr1
        have hws1 : ∀ w ∈ ws, w.wf d1.length := fun w hw => by
          have := Wr.wf_parts (hws w hw)
          simp [Wr.wf, Term.wf_mono this.1 g1.le, Term.wf_mono this.2.1 g1.le, this.2.2]
        have ha1 : (a.addK (BitVec.ofNat 64 i)).wf d1.length := Term.wf_mono ha g1.le
        have ⟨g2, w2, e2⟩ := readByte_sound hk henv ws _ d1 _ _ hws1 ha1 hr2
        refine ⟨g1.trans g2, Term.wf_add (Term.wf_mono w1 g2.le) (Term.wf_scale _ w2), ?_⟩
        have hws' : ∀ w ∈ ws, w.wf defs.length := hws
        rw [Term.eval_add, Term.eval_scale, Term.eval_grows ρ g2 w1, e1, e2,
          evalMem_grows ρ g1 ws hws', Term.eval_addK, Term.eval_grows ρ g1 ha, readLE_one,
          readLE_succ, BitVec.shiftLeft_eq_mul_twoPow, twoPow_eq, BitVec.mul_comm]
      · cases h
    · cases h

theorem readSym_sound (hk : Known P ρ.mem) (henv : EnvOk ρ vi) :
    ∀ (ws : List Wr) (a : Term) (n : Nat) (defs defs' : List Def) (t : Term),
      (∀ w ∈ ws, w.wf defs.length) → a.wf defs.length →
      readSym P vi ws a n defs = (some t, defs') →
      ReadOk ρ defs defs' t (readLE (evalMem (gam ρ (vals ρ defs)) ρ.mem ws) (a.eval (gam ρ (vals ρ defs))) n)
  | [], a, n, defs, defs', t, _, ha, h => by
    simp only [readSym] at h
    injection h with h1 h2; cases h1; cases h2
    exact readBase_sound hk ha rfl
  | w :: ws, a, n, defs, defs', t, hws, ha, h => by
    have hw := Wr.wf_parts (hws w (List.mem_cons_self ..))
    have hb := boundsOk ρ vi defs henv
    simp only [readSym] at h
    split at h
    · rename_i hr
      have ⟨h1, h2⟩ := relOf_disjoint hb hr
      rw [readLE_cons_disjoint h1 (by simpa using h2)]
      exact readSym_sound hk henv ws a n defs defs' t
        (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) ha h
    · rename_i d hr
      have ⟨h1, h2⟩ := relOf_inside (gam ρ (vals ρ defs)) hr
      rw [readLE_cons_inside h1 h2 hw.2.2]
      split at h
      · rename_i hd
        obtain ⟨rfl, rfl⟩ := hd
        injection h with h3 h4; cases h3; cases h4
        refine ⟨Grows.refl _, hw.2.1, ?_⟩
        apply BitVec.eq_of_toNat_eq; simp
      · injection h with h3 h4; cases h3; cases h4
        have := allocS_sound ρ henv (show allocS vi (.extract (8 * d) (8 * n) w.val) defs =
            ((allocS vi (.extract (8 * d) (8 * n) w.val) defs).1,
              (allocS vi (.extract (8 * d) (8 * n) w.val) defs).2) from rfl)
          (by simp [Def.wf, Def.args, hw.2.1])
        exact ⟨this.1, this.2.1, by rw [this.2.2]; simp [Def.eval]⟩
    · exact readBytes_sound hk henv (w :: ws) a n defs defs' t hws ha h
    · cases h

end

end RV64.User.Env.SymExec
