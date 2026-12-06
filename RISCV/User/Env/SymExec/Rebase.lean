import RISCV.User.Env.SymExec.IO

/-!
# Starting afresh at a loop head

A loop that runs once per block of its input cannot be summarized by a reset alone: what it
left in memory (the last block, the last results) is described in terms of input bytes that
are gone. `Rel.rebase` forgets the memory instead. The memory of the run becomes the memory
"before the run" of a new environment, the symbolic memory becomes empty, and only the bytes of
the read-only parts of the image (`Prog.restrict`) stay known: the writes of the run do not
touch them (`avoidsRO`). The registers are given by a target state, as in a reset. `SymIO.rebase`
also moves the input: the input variables are renumbered so that the next byte to read is
input byte 0 again.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- `P` knowing only the bytes in the ranges `ro` -/
def Prog.restrict (P : Prog) (ro : List (Nat × Nat)) : Prog where
  byte a := if ro.any (fun r => decide (r.1 ≤ a ∧ a < r.2)) then P.byte a else none
  regions := P.regions

/-- the entry touches no byte in `[lo, hi)` -/
def Wr.avoidsRange (vi : List VarInfo) (defs : List Def) (w : Wr) (lo hi : Nat) : Bool :=
  decide (hi ≤ 2 ^ 64) && match w.blk with
  | none => relOf vi defs w.addr w.n (Term.const (BitVec.ofNat 64 lo)) (hi - lo) == .disjoint
  | some (len, _) => match natRange vi defs len with
    | some (_, h) => relOf vi defs w.addr h (Term.const (BitVec.ofNat 64 lo)) (hi - lo) == .disjoint
    | none => false

theorem Wr.layer_avoids {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {w : Wr} {lo hi : Nat} (h : w.avoidsRange vi defs lo hi = true)
    (m : BitVec 64 → BitVec 8) {a : BitVec 64} (ha : lo ≤ a.toNat ∧ a.toNat < hi) :
    w.layer Γ m a = m a := by
  simp only [Wr.avoidsRange, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hhi, h⟩ := h
  -- an access of `n` bytes at `addr` that is disjoint from `[lo, hi)` misses `a`
  have miss : ∀ n : Nat, relOf vi defs w.addr n (Term.const (BitVec.ofNat 64 lo)) (hi - lo) = .disjoint →
      n ≤ (a - w.addr.eval Γ).toNat := by
    intro n hr
    have ⟨h1, h2⟩ := relOf_disjoint hb hr
    rw [Term.eval_const] at h1 h2
    have hlo : (BitVec.ofNat 64 lo).toNat = lo := Nat.mod_eq_of_lt (by have := a.isLt; omega)
    generalize w.addr.eval Γ = A at *
    generalize BitVec.ofNat 64 lo = L at *
    have := a.isLt
    bv_omega
  unfold Wr.layer
  split
  · rename_i e
    rw [e] at h
    simp only [beq_iff_eq] at h
    rw [if_neg (by have := miss _ h; omega)]
  · rename_i len off e
    rw [e] at h
    dsimp only at h
    cases hn : natRange vi defs len with
    | none => rw [hn] at h; cases h
    | some p =>
      obtain ⟨l1, h1⟩ := p
      rw [hn] at h
      simp only [beq_iff_eq] at h
      have := miss _ h
      have := (natRange_sound hb hn).2
      rw [if_neg (by omega)]

/-! ## Bytes read back -/

theorem readLE_succ_toNat (m : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) (hn : n + 1 ≤ 8)
    (hlt : (readLE m a n).toNat < 2 ^ (8 * n)) :
    (readLE m a (n + 1)).toNat = (readLE m a n).toNat + (m (a + BitVec.ofNat 64 n)).toNat * 2 ^ (8 * n) := by
  rw [readLE_succ]
  have hx := (m (a + BitVec.ofNat 64 n)).isLt
  generalize m (a + BitVec.ofNat 64 n) = x at *
  have p1 : 2 ^ (8 * n) * 2 ^ 8 ≤ 2 ^ 64 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : x.toNat * 2 ^ (8 * n) ≤ (2 ^ 8 - 1) * 2 ^ (8 * n) := Nat.mul_le_mul_right _ (by omega)
  have p3 : (2 ^ 8 - 1) * 2 ^ (8 * n) = 2 ^ (8 * n) * 2 ^ 8 - 2 ^ (8 * n) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := x.toNat * 2 ^ (8 * n)) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem readLE_lt8 (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ∀ n, n ≤ 8 → (readLE m a n).toNat < 2 ^ (8 * n)
  | 0, _ => by simp [readLE]
  | n + 1, hn => by
    have ih := readLE_lt8 m a n (by omega)
    rw [readLE_succ_toNat m a n hn ih]
    have hx := (m (a + BitVec.ofNat 64 n)).isLt
    have e : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 2 ^ 8 := by rw [← Nat.pow_add]; congr 1
    have p2 : (m (a + BitVec.ofNat 64 n)).toNat * 2 ^ (8 * n) ≤ (2 ^ 8 - 1) * 2 ^ (8 * n) :=
      Nat.mul_le_mul_right _ (by omega)
    have p3 : (2 ^ 8 - 1) * 2 ^ (8 * n) = 2 ^ (8 * n) * 2 ^ 8 - 2 ^ (8 * n) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
    have : 0 < 2 ^ (8 * n) := Nat.two_pow_pos _
    omega

theorem readLE_byte (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ∀ n, n ≤ 8 → ∀ i, i < n → (readLE m a n).toNat / 2 ^ (8 * i) % 2 ^ 8 = (m (a + BitVec.ofNat 64 i)).toNat
  | 0, _, _, hi => by omega
  | n + 1, hn, i, hi => by
    have hlt := readLE_lt8 m a n (by omega)
    rw [readLE_succ_toNat m a n hn hlt]
    have hx := (m (a + BitVec.ofNat 64 n)).isLt
    have hpos : 0 < 2 ^ (8 * i) := Nat.two_pow_pos _
    by_cases c : i < n
    · have e : 2 ^ (8 * n) = 2 ^ (8 * i) * (2 ^ 8 * 2 ^ (8 * (n - i - 1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [e, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (8 * i)), Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos,
        Nat.mul_comm (2 ^ 8), ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      exact readLE_byte m a n (by omega) i c
    · have ei : i = n := by omega
      subst ei
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hx]

/-- an entry that holds what the memory holds changes nothing -/
theorem Wr.layer_same {Γ : Ref → BitVec 64} {w : Wr} {m : BitVec 64 → BitVec 8} (hk : w.blk = none)
    (hn : w.n ≤ 8) (hv : w.val.eval Γ = readLE m (w.addr.eval Γ) w.n) (b : BitVec 64) :
    w.layer Γ m b = m b := by
  unfold Wr.layer
  rw [hk]
  dsimp only
  split
  · rename_i hi
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, readLE_byte m _ w.n hn _ hi]
    congr 1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1
    bv_omega
  · rfl

theorem evalMem_fixed {Γ : Ref → BitVec 64} {m : BitVec 64 → BitVec 8} :
    ∀ ws : List Wr, (∀ w ∈ ws, ∀ b, w.layer Γ m b = m b) → evalMem Γ m ws = m
  | [], _ => rfl
  | w :: ws, h => by
    rw [evalMem_cons', evalMem_fixed ws (fun w' h' => h w' (List.mem_cons_of_mem _ h'))]
    funext b; exact h w (List.mem_cons_self ..) b

/-- the entry of the fresh start holds what `ss` reads at its address -/
def memKept (P : Prog) (ss : SState) (F : List (Nat × Term)) (w : Wr) : Bool :=
  w.blk.isNone && decide (w.n ≤ 8) && (w.addr.subst F).wf ss.defs.length &&
  match readSym P ss.vi ss.mem (w.addr.subst F) w.n ss.defs with
  | (some t, _) => t.wf ss.defs.length && (w.val.subst F).same t
  | (none, _) => false

/-- `ssT` is a fresh start from `ss` by `F`, for the program restricted to `ro`: no atoms, no
memory, every other part means what it means in `ss` with the terms of `F` for its variables,
and no write of `ss` touches `ro`. -/
def rebaseOk (P : Prog) (ro : List (Nat × Nat)) (ss ssT : SState) (F : List (Nat × Term)) : Bool :=
  ssT.wf && ssT.defs.isEmpty && ssT.mem.all (memKept P ss F) && ssT.inputFree &&
  F.all (·.2.wf ss.defs.length) && ssT.pc == ss.pc &&
  (List.range 32).all (fun r => ((ssT.reg (BitVec.ofNat 5 r)).subst F).same (ss.reg (BitVec.ofNat 5 r))) &&
  ssT.facts.all (fun f => ss.facts.any (Fact.same (f.subst F))) &&
  ssT.al.all (fun t => ss.al.any ((t.subst F).same ·)) &&
  (List.range ssT.vi.length).all (fun i => (lookupF F i).isSome || ssT.vi[i]? == ss.vi[i]?) &&
  ss.mem.all (fun w => ro.all fun r => w.avoidsRange ss.vi ss.defs r.1 r.2)

/-- the environment of the fresh start: the memory of the run, the variables of `F` given the
values of their terms, the input moved by `k` bytes -/
def Env.rebase (ρ : Env) (F : List (Nat × Term)) (Γ : Ref → BitVec 64) (k : Nat)
    (m : BitVec 64 → BitVec 8) : Env where
  var i := if inBase ≤ i then ρ.var (i + k) else match lookupF F i with
    | some u => u.eval Γ
    | none => ρ.var i
  mem := m

theorem rebase_eval {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} (hΓ : ∀ i, Γ (.var i) = ρ.var i) {t : Term} (hw : t.wf 0 = true)
    (hl : t.lowVars = true) (vs : List (BitVec 64)) :
    t.eval (gam (ρ.rebase F Γ k m) vs) = (t.subst F).eval Γ := by
  rw [Term.subst_eval]
  apply Term.eval_congr
  intro p hp
  simp only [Term.lowVars, List.all_eq_true] at hl
  simp only [Term.wf, List.all_eq_true] at hw
  have h1 := hl p hp
  have h2 := hw p hp
  rcases p with ⟨r, c⟩
  cases r with
  | var i =>
    simp only [decide_eq_true_eq] at h1
    simp only [gam, Env.rebase, if_neg (Nat.not_le.mpr h1), substΓ]
    cases lookupF F i <;> simp [hΓ]
  | atom j => simp [Ref.wf] at h2

theorem evalMem_avoids {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64} (hb : BoundsOk vi defs Γ)
    {ro : List (Nat × Nat)} (m : BitVec 64 → BitVec 8) :
    ∀ ws : List Wr, (∀ w ∈ ws, ro.all fun r => w.avoidsRange vi defs r.1 r.2) →
      ∀ a : BitVec 64, ro.any (fun r => decide (r.1 ≤ a.toNat ∧ a.toNat < r.2)) = true →
        evalMem Γ m ws a = m a
  | [], _, _, _ => rfl
  | w :: ws, h, a, ha => by
    rw [evalMem_cons']
    simp only [List.any_eq_true, decide_eq_true_eq] at ha
    obtain ⟨r, hr, hra⟩ := ha
    have hw := h w (List.mem_cons_self ..)
    simp only [List.all_eq_true] at hw
    rw [Wr.layer_avoids hb (hw r hr) _ hra]
    exact evalMem_avoids hb m ws (fun w' h' => h w' (List.mem_cons_of_mem _ h')) a
      (by simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨r, hr, hra⟩)

/-- **Fresh start.** -/
theorem Rel.rebase {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s)
    {ro : List (Nat × Nat)} {ssT : SState} {F : List (Nat × Term)} (k : Nat)
    (hok : rebaseOk P ro ss ssT F = true)
    (henv : ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0)
    (hrf : ∀ f ∈ ssT.rf, f.2.1 ≤ ((f.1.subst F).eval (ss.Γ ρ)).toNat ∧
      ((f.1.subst F).eval (ss.Γ ρ)).toNat ≤ f.2.2) :
    Rel (P.restrict ro) (ρ.rebase F (ss.Γ ρ) k s.mem) ssT s := by
  simp only [rebaseOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hd⟩, hm⟩, hin⟩, hF⟩, hpc⟩, hregs⟩, hfacts⟩, hal⟩, hvi⟩, hro⟩ := hok
  have wp := SState.wf_parts hwf
  have hin' := hin
  simp only [SState.inputFree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hin'
  obtain ⟨⟨⟨⟨⟨⟨_, hlr⟩, _⟩, hlf⟩, hla⟩, hlrf⟩, hvl⟩ := hin'
  have hΓ : ∀ i, (ss.Γ ρ) (.var i) = ρ.var i := fun _ => rfl
  have w0 : ∀ {t : Term}, t.wf ssT.defs.length = true → t.wf 0 = true := by
    intro t ht; rw [hd] at ht; exact ht
  have ev : ∀ t : Term, t.wf ssT.defs.length = true → t.lowVars = true →
      t.eval (ssT.Γ (ρ.rebase F (ss.Γ ρ) k s.mem)) = (t.subst F).eval (ss.Γ ρ) :=
    fun t hw hl => rebase_eval hΓ (w0 hw) hl _
  refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    have hi : i < ssT.vi.length := by
      rcases Nat.lt_or_ge i ssT.vi.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hv; cases hv
    simp only [Env.rebase, if_neg (show ¬ inBase ≤ i by omega)]
    cases e : lookupF F i with
    | some u => exact henv i u v e hv
    | none =>
      have := hvi i hi
      simp only [e, Option.isSome_none, Bool.false_or, beq_iff_eq] at this
      rw [this] at hv
      exact h.env i v hv
  · intro a v hv
    simp only [Prog.restrict] at hv
    split at hv
    · rename_i hra
      show s.mem a = _
      rw [h.mem', evalMem_avoids (boundsOk ρ ss.vi ss.defs h.env) ρ.mem ss.mem
        (fun w hw => List.all_eq_true.mpr (hro w hw)) a hra]
      exact h.known a v hv
    · cases hv
  · rw [h.pc, hpc]
  · intro r
    rw [h.regs r]
    have hr := hregs r.toNat r.isLt
    rw [reg_ofNat] at hr
    have hrl : (ssT.reg r).lowVars = true := by
      unfold SState.reg; split
      · rfl
      · rw [List.getD_eq_getElem?_getD]
        cases e : ssT.regs[r.toNat]? with
        | none => rfl
        | some t => exact hlr t (List.mem_of_getElem? e)
    rw [ev _ (SState.reg_wf hwf r) hrl]
    exact (Term.same_eval hr _).symm
  · show s.mem = evalMem _ s.mem ssT.mem
    have hlm := hin
    simp only [SState.inputFree, Bool.and_eq_true, List.all_eq_true] at hlm
    have hlm := hlm.1.1.1.1.2
    refine (evalMem_fixed _ ?_).symm
    intro w hw b
    have hk := hm w hw
    simp only [memKept, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨hb, hn⟩, haw⟩, hr⟩ := hk
    have hwp := Wr.wf_parts (wp.mem w hw)
    have hl := hlm w hw
    split at hr
    · rename_i t d' e
      simp only [Bool.and_eq_true] at hr
      have ro := readSym_sound h.known h.env ss.mem _ _ _ _ _ (SState.wf_parts h.wf).mem haw e
      obtain ⟨hg, _, hv⟩ := ro
      apply Wr.layer_same hb hn
      rw [ev _ hwp.2.1 hl.1.2, ev _ hwp.1 hl.1.1, Term.same_eval hr.2]
      show t.eval (gam ρ (vals ρ ss.defs)) = _
      rw [← Term.eval_grows ρ hg hr.1, hv, ← h.mem']
      rfl
    · cases hr
  · intro f hf
    obtain ⟨g, hg, hs⟩ := hfacts f hf
    simp only [Fact.same, Fact.subst, Bool.and_eq_true, beq_iff_eq] at hs
    have ⟨wa, wb⟩ := Fact.wf_parts (wp.facts f hf)
    rw [ev _ wa (hlf f hf).1, ev _ wb (hlf f hf).2, Term.same_eval hs.1.1.2, Term.same_eval hs.1.2,
      hs.1.1.1, hs.2]
    exact h.facts g hg
  · intro t ht
    obtain ⟨u, hu, hs⟩ := hal t ht
    rw [ev _ (wp.al t ht) (hla t ht), Term.same_eval hs]
    exact h.al u hu
  · intro f hf
    rw [ev _ (wp.rf f hf) (hlrf f hf)]
    exact hrf f hf

/-- **Fresh start of a run with input**, at a known input position `k`. -/
theorem SymIO.rebase {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem} {k : Nat}
    (h : SymIO P ρ ss (Term.const (BitVec.ofNat 64 k)) s w M) (hk : k < 2 ^ 64)
    {ro : List (Nat × Nat)} {ssT : SState} {F : List (Nat × Term)}
    (hok : rebaseOk P ro ss ssT F = true)
    (henv : ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0)
    (hrf : ∀ f ∈ ssT.rf, f.2.1 ≤ ((f.1.subst F).eval (ss.Γ ρ)).toNat ∧
      ((f.1.subst F).eval (ss.Γ ρ)).toNat ≤ f.2.2) :
    SymIO (P.restrict ro) (ρ.rebase F (ss.Γ ρ) k s.mem) ssT (Term.const 0) s w M := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, _, hst⟩ := h
  refine ⟨⟨hrs, hrel.rebase k hok henv hrf, hM⟩, h0, h1, by simp, ?_⟩
  intro i hi
  rw [hst i hi]
  simp only [inByte8, gam, Env.rebase, Term.eval_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    if_pos (Nat.le_add_right inBase _)]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  congr 2; omega

end RV64.User.Env.SymExec
