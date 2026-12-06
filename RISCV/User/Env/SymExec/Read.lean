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

/-- How the access of `n` bytes at `a` relates to the input block of `len` bytes at `addr` that
holds input bytes `off`, … : `inside d` only when the input byte offsets do not wrap. -/
def blkRel (vi : List VarInfo) (defs : List Def) (a : Term) (n : Nat) (addr len off : Term) : Overlap :=
  match natRange vi defs len, natRange vi defs off with
  | some (lo, hi), some (_, ohi) =>
    match relOf vi defs a n addr hi with
    | .disjoint => .disjoint
    | .inside d => if d + n ≤ lo ∧ ohi + d + n ≤ 2 ^ 64 then .inside d else .unknown
    | _ => .unknown
  | _, _ => .unknown

/-- one byte at `a` -/
def readByte (P : Prog) (vi : List VarInfo) : List Wr → Term → List Def → Option Term × List Def
  | [], a, defs => let r := readBase P a 1 defs; (some r.1, r.2)
  | w :: ws, a, defs =>
    match w.blk with
    | none =>
      match relOf vi defs a 1 w.addr w.n with
      | .disjoint => readByte P vi ws a defs
      | .inside d => let r := allocS vi (.extract (8 * d) 8 w.val) defs; (some r.1, r.2)
      | _ => (none, defs)
    | some (len, off) =>
      match blkRel vi defs a 1 w.addr len off with
      | .disjoint => readByte P vi ws a defs
      | .inside d => let r := alloc (.inb (off.addK (BitVec.ofNat 64 d))) defs; (some r.1, r.2)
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
    match w.blk with
    | none =>
      match relOf vi defs a n w.addr w.n with
      | .disjoint => readSym P vi ws a n defs
      | .inside d =>
        if d = 0 ∧ n = 8 then (some w.val, defs)
        else let r := allocS vi (.extract (8 * d) (8 * n) w.val) defs; (some r.1, r.2)
      | .part => readBytes P vi (w :: ws) a n defs
      | .unknown => (none, defs)
    | some (len, off) =>
      match blkRel vi defs a n w.addr len off with
      | .disjoint => readSym P vi ws a n defs
      | _ => readBytes P vi (w :: ws) a n defs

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
  simp only [Wr.wf, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem Wr.wf_blk {N : Nat} {w : Wr} (h : w.wf N) {len off : Term} (e : w.blk = some (len, off)) :
    len.wf N ∧ off.wf N := by
  simp only [Wr.wf, Wr.blkWf, e, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

theorem Wr.wf_mono {N N' : Nat} {w : Wr} (h : w.wf N) (hN : N ≤ N') : w.wf N' := by
  simp only [Wr.wf, Wr.blkWf, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨⟨⟨Term.wf_mono h.1.1.1 hN, Term.wf_mono h.1.1.2 hN⟩, h.1.2⟩, ?_⟩
  have h2 := h.2
  split at h2
  · rfl
  · simp only [Bool.and_eq_true] at h2 ⊢; exact ⟨Term.wf_mono h2.1 hN, Term.wf_mono h2.2 hN⟩

theorem blkRel_inside {Γ : Ref → BitVec 64} {vi : List VarInfo} {defs : List Def} {a addr len off : Term}
    {n d : Nat} (hb : BoundsOk vi defs Γ) (h : blkRel vi defs a n addr len off = .inside d) :
    (a.eval Γ - addr.eval Γ).toNat = d ∧ d + n ≤ (len.eval Γ).toNat ∧
      (off.eval Γ).toNat + d + n ≤ 2 ^ 64 := by
  unfold blkRel at h
  cases hl : natRange vi defs len with
  | none => simp only [hl] at h; cases h
  | some p =>
    cases ho : natRange vi defs off with
    | none => simp only [hl, ho] at h; cases h
    | some q =>
      obtain ⟨lo, hi⟩ := p
      obtain ⟨olo, ohi⟩ := q
      have l1 := natRange_sound hb hl
      have l2 := natRange_sound hb ho
      cases hr : relOf vi defs a n addr hi <;> simp only [hl, ho, hr] at h <;> try cases h
      rename_i d'
      split at h
      · rename_i hc
        cases h
        have := relOf_inside Γ hr
        exact ⟨this.1, by omega, by omega⟩
      · cases h

theorem blkRel_disjoint {Γ : Ref → BitVec 64} {vi : List VarInfo} {defs : List Def} {a addr len off : Term}
    {n : Nat} (hb : BoundsOk vi defs Γ) (h : blkRel vi defs a n addr len off = .disjoint) :
    (len.eval Γ).toNat ≤ (a.eval Γ - addr.eval Γ).toNat ∧ (a.eval Γ - addr.eval Γ).toNat + n ≤ 2 ^ 64 := by
  unfold blkRel at h
  cases hl : natRange vi defs len with
  | none => simp only [hl] at h; cases h
  | some p =>
    cases ho : natRange vi defs off with
    | none => simp only [hl, ho] at h; cases h
    | some q =>
      obtain ⟨lo, hi⟩ := p
      obtain ⟨olo, ohi⟩ := q
      have l1 := natRange_sound hb hl
      cases hr : relOf vi defs a n addr hi <;> simp only [hl, ho, hr] at h <;> try cases h
      · split at h <;> cases h
      · have := relOf_disjoint hb hr
        exact ⟨by omega, this.2⟩

theorem readLE_cons_blk_disjoint {Γ : Ref → BitVec 64} {m : BitVec 64 → BitVec 8} {w : Wr} {ws : List Wr}
    {a : BitVec 64} {n : Nat} {len off : Term} (hk : w.blk = some (len, off))
    (h1 : (len.eval Γ).toNat ≤ (a - w.addr.eval Γ).toNat) (h2 : (a - w.addr.eval Γ).toNat + n ≤ 2 ^ 64) :
    readLE (evalMem Γ m (w :: ws)) a n = readLE (evalMem Γ m ws) a n := by
  apply readLE_congr
  intro i hi
  simp only [evalMem, Wr.layer, hk]
  rw [if_neg]
  have e : (a + BitVec.ofNat 64 i - w.addr.eval Γ).toNat = (a - w.addr.eval Γ).toNat + i := by
    have : a + BitVec.ofNat 64 i - w.addr.eval Γ = (a - w.addr.eval Γ) + BitVec.ofNat 64 i := by grind
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem readLE_cons_blk_inside {Γ : Ref → BitVec 64} {m : BitVec 64 → BitVec 8} {w : Wr} {ws : List Wr}
    {a : BitVec 64} {d : Nat} {len off : Term} (hk : w.blk = some (len, off))
    (h1 : (a - w.addr.eval Γ).toNat = d) (h2 : d + 1 ≤ (len.eval Γ).toNat)
    (h3 : (off.eval Γ).toNat + d + 1 ≤ 2 ^ 64) :
    readLE (evalMem Γ m (w :: ws)) a 1 = Def.eval Γ m (.inb (off.addK (BitVec.ofNat 64 d))) := by
  rw [readLE_one]
  simp only [evalMem, Wr.layer, hk, Def.eval, inByte]
  rw [if_pos (by omega), h1, Term.eval_addK, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem readByte_sound (hk' : Known P ρ.mem) (henv : EnvOk ρ vi) :
    ∀ (ws : List Wr) (a : Term) (defs defs' : List Def) (t : Term),
      (∀ w ∈ ws, w.wf defs.length) → a.wf defs.length →
      readByte P vi ws a defs = (some t, defs') →
      ReadOk ρ defs defs' t (readLE (evalMem (gam ρ (vals ρ defs)) ρ.mem ws) (a.eval (gam ρ (vals ρ defs))) 1)
  | [], a, defs, defs', t, _, ha, h => by
    simp only [readByte] at h
    injection h with h1 h2; cases h1; cases h2
    exact readBase_sound hk' ha rfl
  | w :: ws, a, defs, defs', t, hws, ha, h => by
    have hw := Wr.wf_parts (hws w (List.mem_cons_self ..))
    have hb := boundsOk ρ vi defs henv
    simp only [readByte] at h
    cases hk : w.blk with
    | some p =>
      obtain ⟨len, off⟩ := p
      have hlo := Wr.wf_blk (hws w (List.mem_cons_self ..)) hk
      simp only [hk] at h
      split at h
      · rename_i hr
        have ⟨h1, h2⟩ := blkRel_disjoint hb hr
        rw [readLE_cons_blk_disjoint hk h1 h2]
        exact readByte_sound hk' henv ws a defs defs' t (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) ha h
      · rename_i d hr
        have ⟨h1, h2, h3⟩ := blkRel_inside hb hr
        injection h with h4 h5; cases h4; cases h5
        rw [readLE_cons_blk_inside hk h1 h2 h3]
        have := alloc_sound ρ (show alloc (.inb (off.addK (BitVec.ofNat 64 d))) defs =
          ((alloc (.inb (off.addK (BitVec.ofNat 64 d))) defs).1,
            (alloc (.inb (off.addK (BitVec.ofNat 64 d))) defs).2) from rfl)
          (by simp [Def.wf, Def.args, Term.wf_addK, hlo.2])
        exact ⟨this.1, this.2.1, this.2.2⟩
      · cases h
    | none =>
    simp only [hk] at h
    split at h
    · rename_i hr
      have ⟨h1, h2⟩ := relOf_disjoint hb hr
      rw [readLE_cons_disjoint hk h1 (by simpa using h2)]
      exact readByte_sound hk' henv ws a defs defs' t (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) ha h
    · rename_i d hr
      have ⟨h1, h2⟩ := relOf_inside (gam ρ (vals ρ defs)) hr
      injection h with h3 h4; cases h3; cases h4
      rw [readLE_cons_inside hk h1 h2 hw.2.2]
      have := allocS_sound ρ henv (show allocS vi (.extract (8 * d) 8 w.val) defs =
          ((allocS vi (.extract (8 * d) 8 w.val) defs).1, (allocS vi (.extract (8 * d) 8 w.val) defs).2) from rfl)
        (by simp [Def.wf, Def.args, hw.2.1])
      refine ⟨this.1, this.2.1, ?_⟩
      rw [this.2.2]
      simp [Def.eval]
    · cases h

theorem readBytes_sound (hk' : Known P ρ.mem) (henv : EnvOk ρ vi) (ws : List Wr) (a : Term) :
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
        have ⟨g1, w1, e1⟩ := readBytes_sound hk' henv ws a i defs d1 acc hws ha hr1
        have hws1 : ∀ w ∈ ws, w.wf d1.length := fun w hw => Wr.wf_mono (hws w hw) g1.le
        have ha1 : (a.addK (BitVec.ofNat 64 i)).wf d1.length := Term.wf_mono ha g1.le
        have ⟨g2, w2, e2⟩ := readByte_sound hk' henv ws _ d1 _ _ hws1 ha1 hr2
        refine ⟨g1.trans g2, Term.wf_add (Term.wf_mono w1 g2.le) (Term.wf_scale _ w2), ?_⟩
        have hws' : ∀ w ∈ ws, w.wf defs.length := hws
        rw [Term.eval_add, Term.eval_scale, Term.eval_grows ρ g2 w1, e1, e2,
          evalMem_grows ρ g1 ws hws', Term.eval_addK, Term.eval_grows ρ g1 ha, readLE_one,
          readLE_succ, BitVec.shiftLeft_eq_mul_twoPow, twoPow_eq, BitVec.mul_comm]
      · cases h
    · cases h

theorem readSym_sound (hk' : Known P ρ.mem) (henv : EnvOk ρ vi) :
    ∀ (ws : List Wr) (a : Term) (n : Nat) (defs defs' : List Def) (t : Term),
      (∀ w ∈ ws, w.wf defs.length) → a.wf defs.length →
      readSym P vi ws a n defs = (some t, defs') →
      ReadOk ρ defs defs' t (readLE (evalMem (gam ρ (vals ρ defs)) ρ.mem ws) (a.eval (gam ρ (vals ρ defs))) n)
  | [], a, n, defs, defs', t, _, ha, h => by
    simp only [readSym] at h
    injection h with h1 h2; cases h1; cases h2
    exact readBase_sound hk' ha rfl
  | w :: ws, a, n, defs, defs', t, hws, ha, h => by
    have hw := Wr.wf_parts (hws w (List.mem_cons_self ..))
    have hb := boundsOk ρ vi defs henv
    simp only [readSym] at h
    cases hk : w.blk with
    | some p =>
      obtain ⟨len, off⟩ := p
      simp only [hk] at h
      split at h
      · rename_i hr
        have ⟨h1, h2⟩ := blkRel_disjoint hb hr
        rw [readLE_cons_blk_disjoint hk h1 h2]
        exact readSym_sound hk' henv ws a n defs defs' t
          (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) ha h
      · exact readBytes_sound hk' henv (w :: ws) a n defs defs' t hws ha h
    | none =>
    simp only [hk] at h
    split at h
    · rename_i hr
      have ⟨h1, h2⟩ := relOf_disjoint hb hr
      rw [readLE_cons_disjoint hk h1 (by simpa using h2)]
      exact readSym_sound hk' henv ws a n defs defs' t
        (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) ha h
    · rename_i d hr
      have ⟨h1, h2⟩ := relOf_inside (gam ρ (vals ρ defs)) hr
      rw [readLE_cons_inside hk h1 h2 hw.2.2]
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
    · exact readBytes_sound hk' henv (w :: ws) a n defs defs' t hws ha h
    · cases h

end

end RV64.User.Env.SymExec
