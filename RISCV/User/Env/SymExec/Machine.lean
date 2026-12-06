import RISCV.User.Env.SymExec.Mem
import Std.Tactic.BVDecide

/-!
# The machine's memory accesses in the executor's terms

Loads (`State.read16` …) as `readLE`, stores (`storeValue`) as `wbytes`, the form `evalMem` gives
a write, and `regionsCover` as `SysM.inRegions`.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-! ## Loads -/

theorem readLE_bytes2 (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    readLE m a 2 = (m (a + 1) ++ m a).setWidth 64 := by
  simp only [readLE, BitVec.add_zero]
  generalize m (a + 1#64) = x; generalize m a = y
  bv_decide

theorem readLE_bytes4 (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    readLE m a 4 = (m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a).setWidth 64 := by
  simp only [readLE, BitVec.add_zero]
  generalize m (a + 1#64) = x1; generalize m (a + 2#64) = x2; generalize m (a + 3#64) = x3
  generalize m a = y
  bv_decide

theorem readLE_bytes8 (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    readLE m a 8 = m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++ m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a := by
  simp only [readLE, BitVec.add_zero]
  generalize m (a + 1#64) = x1; generalize m (a + 2#64) = x2; generalize m (a + 3#64) = x3
  generalize m (a + 4#64) = x4; generalize m (a + 5#64) = x5; generalize m (a + 6#64) = x6
  generalize m (a + 7#64) = x7
  generalize m a = y
  bv_decide

theorem read16_eq (s : State) (a : BitVec 64) : (s.read16 a).setWidth 64 = readLE s.mem a 2 := by
  rw [readLE_bytes2]; rfl

theorem add_add' (a : BitVec 64) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem read32_eq (s : State) (a : BitVec 64) : (s.read32 a).setWidth 64 = readLE s.mem a 4 := by
  rw [readLE_bytes4]; simp only [State.read32, State.read16, State.read8]
  rw [show a + 2 + 1 = a + 3 by grind]
  generalize s.mem (a + 1) = x1; generalize s.mem (a + 2) = x2; generalize s.mem (a + 3) = x3
  generalize s.mem a = y
  bv_decide

theorem read64_eq (s : State) (a : BitVec 64) : s.read64 a = readLE s.mem a 8 := by
  rw [readLE_bytes8]; simp only [State.read64, State.read32, State.read16, State.read8]
  rw [show a + 2 + 1 = a + 3 by grind, show a + 4 + 2 + 1 = a + 7 by grind,
    show a + 4 + 2 = a + 6 by grind, show a + 4 + 1 = a + 5 by grind]
  generalize s.mem (a + 1) = x1; generalize s.mem (a + 2) = x2; generalize s.mem (a + 3) = x3
  generalize s.mem (a + 4) = x4; generalize s.mem (a + 5) = x5; generalize s.mem (a + 6) = x6
  generalize s.mem (a + 7) = x7; generalize s.mem a = y
  bv_decide

theorem read8_eq (s : State) (a : BitVec 64) : (s.read8 a).setWidth 64 = readLE s.mem a 1 := by
  simp [readLE, State.read8]

/-! ## Stores -/

/-- memory `m` after writing the low `n` bytes of `v` at `a` (as `evalMem` does) -/
def wbytes (m : BitVec 64 → BitVec 8) (a v : BitVec 64) (n : Nat) : BitVec 64 → BitVec 8 := fun b =>
  if (b - a).toNat < n then v.extractLsb' (8 * (b - a).toNat) 8 else m b

theorem evalMem_cons (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (w : Wr) (ws : List Wr)
    (hk : w.blk = none) :
    evalMem Γ m (w :: ws) = wbytes (evalMem Γ m ws) (w.addr.eval Γ) (w.val.eval Γ) w.n := by
  funext b; simp only [evalMem, Wr.layer, hk, wbytes]

theorem evalMem_cons' (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (w : Wr) (ws : List Wr) :
    evalMem Γ m (w :: ws) = w.layer Γ (evalMem Γ m ws) := rfl

/-! ## Writes a later write covers -/

/-- the writes of `ws` that the write of `n` bytes at `a` does not cover -/
def pruneW (vi : List VarInfo) (defs : List Def) (a : Term) (n : Nat) (ws : List Wr) : List Wr :=
  ws.filter fun w => w.blk.isSome || match relOf vi defs w.addr w.n a n with
    | .inside _ => false
    | _ => true

theorem evalMem_prune_out (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (vi : List VarInfo)
    (defs : List Def) (a : Term) (n : Nat) (hn : n ≤ 8) (b : BitVec 64)
    (hb : ¬ (b - a.eval Γ).toNat < n) :
    ∀ ws, evalMem Γ m (pruneW vi defs a n ws) b = evalMem Γ m ws b
  | [] => rfl
  | w :: ws => by
    have ih := evalMem_prune_out Γ m vi defs a n hn b hb ws
    unfold pruneW at ih ⊢
    rw [List.filter_cons]
    by_cases hc : (w.blk.isSome || match relOf vi defs w.addr w.n a n with
        | .inside _ => false
        | _ => true) = true
    · rw [if_pos hc]
      simp only [evalMem, Wr.layer]
      split <;> rw [ih]
    · rw [if_neg hc]
      have hk : w.blk = none := by cases e : w.blk <;> simp_all
      simp only [hk, Option.isSome_none, Bool.false_or] at hc
      rw [evalMem_cons _ _ _ _ hk]
      simp only [wbytes]
      rw [ih]
      split
      · rename_i hk
        exfalso
        split at hc
        · rename_i d hd
          have ⟨e, hle⟩ := relOf_inside Γ hd
          apply hb
          have : b - a.eval Γ = (b - w.addr.eval Γ) + (w.addr.eval Γ - a.eval Γ) := by
            bv_omega
          rw [this, BitVec.toNat_add, e, Nat.mod_eq_of_lt (by omega)]
          omega
        · exact hc rfl
      · rfl

theorem wbytes_prune (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (vi : List VarInfo)
    (defs : List Def) (a : Term) (n : Nat) (hn : n ≤ 8) (v : BitVec 64) (ws : List Wr) :
    wbytes (evalMem Γ m (pruneW vi defs a n ws)) (a.eval Γ) v n = wbytes (evalMem Γ m ws) (a.eval Γ) v n := by
  funext b
  simp only [wbytes]
  split
  · rfl
  · rename_i hb; exact evalMem_prune_out Γ m vi defs a n hn b hb ws

theorem pruneW_sub (vi : List VarInfo) (defs : List Def) (a : Term) (n : Nat) (ws : List Wr) :
    ∀ w ∈ pruneW vi defs a n ws, w ∈ ws := fun _ h => (List.mem_filter.mp h).1

theorem small_cases {d : BitVec 64} {n : Nat} (h : d.toNat < n) : ∃ k, k < n ∧ d = BitVec.ofNat 64 k :=
  ⟨d.toNat, h, by simp⟩

theorem ofNat_ne_of_ge {d : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) (h : k < d.toNat ∨ d.toNat < k) : d ≠ BitVec.ofNat 64 k := by
  intro e; subst e; simp at h; omega

theorem store_sd (s : State) (a v : BitVec 64) : (storeValue s .sd a v).mem = wbytes s.mem a v 8 := by
  funext b
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by grind⟩
  simp only [storeValue, State.write64, State.write32, State.write16, State.write8, wbytes,
    show a + d - a = d by grind, BitVec.add_assoc]
  by_cases h : d.toNat < 8
  · obtain ⟨k, hk, rfl⟩ := small_cases h
    rcases k with _|_|_|_|_|_|_|_|k <;> (try omega) <;> simp <;> bv_decide
  · have hne : ∀ k, k < 8 → d ≠ BitVec.ofNat 64 k := fun k hk => ofNat_ne_of_ge (by omega) (by omega)
    simp [h, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega)]

theorem store_sw (s : State) (a v : BitVec 64) : (storeValue s .sw a v).mem = wbytes s.mem a v 4 := by
  funext b
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by grind⟩
  simp only [storeValue, State.write32, State.write16, State.write8, wbytes,
    show a + d - a = d by grind, BitVec.add_assoc]
  by_cases h : d.toNat < 4
  · obtain ⟨k, hk, rfl⟩ := small_cases h
    rcases k with _|_|_|_|k <;> (try omega) <;> simp <;> bv_decide
  · have hne : ∀ k, k < 4 → d ≠ BitVec.ofNat 64 k := fun k hk => ofNat_ne_of_ge (by omega) (by omega)
    simp [h, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega)]

theorem store_sh (s : State) (a v : BitVec 64) : (storeValue s .sh a v).mem = wbytes s.mem a v 2 := by
  funext b
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by grind⟩
  simp only [storeValue, State.write16, State.write8, wbytes,
    show a + d - a = d by grind]
  by_cases h : d.toNat < 2
  · obtain ⟨k, hk, rfl⟩ := small_cases h
    rcases k with _|_|k <;> (try omega) <;> simp <;> bv_decide
  · have hne : ∀ k, k < 2 → d ≠ BitVec.ofNat 64 k := fun k hk => ofNat_ne_of_ge (by omega) (by omega)
    simp [h, hne 0 (by omega), hne 1 (by omega)]

theorem store_sb (s : State) (a v : BitVec 64) : (storeValue s .sb a v).mem = wbytes s.mem a v 1 := by
  funext b
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by grind⟩
  simp only [storeValue, State.write8, wbytes, show a + d - a = d by grind]
  by_cases h : d.toNat < 1
  · obtain ⟨k, hk, rfl⟩ := small_cases h
    rcases k with _|k <;> (try omega) <;> simp
  · have hne : d ≠ BitVec.ofNat 64 0 := ofNat_ne_of_ge (by omega) (by omega)
    simp [h]; intro e; subst e; simp_all

theorem store_eq (s : State) (op : StOp) (a v : BitVec 64) :
    (storeValue s op a v).mem = wbytes s.mem a v (stSize op) := by
  cases op
  · exact store_sb s a v
  · exact store_sh s a v
  · exact store_sw s a v
  · exact store_sd s a v

theorem storeValue_getX (s : State) (op : StOp) (a v : BitVec 64) (r : BitVec 5) :
    (storeValue s op a v).getX r = s.getX r := by
  cases op <;> simp only [storeValue, State.write64, State.write32, State.write16, State.write8] <;> rfl

theorem storeValue_pc (s : State) (op : StOp) (a v : BitVec 64) : (storeValue s op a v).pc = s.pc := by
  cases op <;> simp only [storeValue, State.write64, State.write32, State.write16, State.write8]

/-! ## Regions -/

/-- Every value in `[lo, hi]` starts an access of `n` bytes inside `rs` with permission `perm`. -/
def regionsCover (rs : List Region) (perm : Region → Bool) (lo hi : Int) (n : Nat) : Bool :=
  decide (0 ≤ lo) && decide (hi + n ≤ 2 ^ 64) &&
  rs.any (fun r => perm r && decide ((r.lo : Int) ≤ lo) && decide (hi < r.hi)) &&
  rs.all (fun r => !(perm r && decide ((r.lo : Int) ≤ hi) && decide (lo < r.hi)) || decide (hi + n ≤ r.hi))

theorem inRegions_of_cover {rs : List Region} {perm : Region → Bool} {lo hi : Int} {n x : Nat}
    (h : regionsCover rs perm lo hi n = true) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    SysM.inRegions rs perm x n = true := by
  simp only [regionsCover, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨_, hn⟩, ⟨r0, hr0, hp0⟩⟩, hall⟩ := h
  unfold SysM.inRegions
  by_cases n0 : n = 0
  · simp [n0]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  right
  refine ⟨by omega, ?_⟩
  have hfind : (rs.find? (fun r => perm r && decide (r.lo ≤ x) && decide (x < r.hi))).isSome := by
    rw [List.find?_isSome]
    refine ⟨r0, hr0, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp0 ⊢
    exact ⟨⟨hp0.1.1, by omega⟩, by omega⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hfind
  have hpr := List.find?_some hr
  have hmem := List.mem_of_find?_eq_some hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
  have hhi := hall r hmem
  have hlen : rs.length = (rs.length - 1) + 1 := by
    have := List.length_pos_of_mem hmem; omega
  rw [hlen]
  simp only [SysM.inRegions.go, Bool.or_eq_true, decide_eq_true_eq, hr]
  right; left
  rcases hhi with hh | hh
  · simp only [hpr.1.1, Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hh
    omega
  · omega

end RV64.User.Env.SymExec
