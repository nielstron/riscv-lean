import RISCV.User.Env.SymExec.Term

/-!
# Byte-level facts for word-at-a-time code

* `readLE8_byte`: byte `i` of an 8-byte little-endian load `readLE m a 8` is `m (a + i)`
  (via `toNat_readLE`: the load's value is `Σ_{j<n} m(a+j) * 256^j`).
* `hasZero_iff`, `hasZero_readLE_iff`: musl's zero-byte test
  `(x - 0x0101010101010101) & ~x & 0x8080808080808080` is zero iff no byte of `x` is zero.
* `div10_nat`, `mulhu_div10`, `mulhu_div10'`: gcc's division by 10
  (`mulhu` by `0xcccccccccccccccd`, then `>>> 3`), and `sub_mul_div10`, `mul10_shift`,
  `digit_of_div10` for the remainder `y - 10 * (y / 10) = y % 10`.
-/

namespace RV64.User.Env.SymExec
open RV64.User

/-- The natural-number value of the first `n` bytes of `m` at `a`, little-endian. -/
def bytesVal (m : BitVec 64 → BitVec 8) (a : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => bytesVal m a n + (m (a + BitVec.ofNat 64 n)).toNat * 256 ^ n

theorem bytesVal_lt (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ∀ n, bytesVal m a n < 256 ^ n
  | 0 => by simp [bytesVal]
  | n + 1 => by
    have ih := bytesVal_lt m a n
    have hb : (m (a + BitVec.ofNat 64 n)).toNat < 256 := BitVec.isLt _
    have : (m (a + BitVec.ofNat 64 n)).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [bytesVal, Nat.pow_succ]
    omega

theorem toNat_readLE (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ∀ n, n ≤ 8 → (readLE m a n).toNat = bytesVal m a n
  | 0, _ => by simp [readLE, bytesVal]
  | n + 1, h => by
    have ih := toNat_readLE m a n (by omega)
    have hb : (m (a + BitVec.ofNat 64 n)).toNat < 256 := BitVec.isLt _
    have h1 := bytesVal_lt m a (n + 1)
    have h2 : 256 ^ (n + 1) ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.pow_le_pow_right (n := 256) (by decide) h) (by decide)
    simp only [bytesVal] at h1
    rw [readLE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, ih,
      Nat.shiftLeft_eq, Nat.pow_mul, Nat.mod_eq_of_lt (a := (m _).toNat) (by omega)]
    simp only [bytesVal, Nat.reducePow]
    simp only [Nat.reducePow] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bytesVal_byte (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ∀ n i, i < n → bytesVal m a n / 256 ^ i % 256 = (m (a + BitVec.ofNat 64 i)).toNat
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hb : (m (a + BitVec.ofNat 64 n)).toNat < 256 := BitVec.isLt _
    have hS := bytesVal_lt m a n
    simp only [bytesVal]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have ih := bytesVal_byte m a n i h
      have hp : 256 ^ n = 256 ^ i * (256 * 256 ^ (n - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm _ (256 ^ i), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), ← Nat.mul_assoc,
        Nat.mul_comm _ 256, Nat.mul_assoc, Nat.add_mul_mod_self_left, ih]
    · rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hS, Nat.zero_add, Nat.mod_eq_of_lt hb]

/-- Byte `i` of an 8-byte little-endian load is the byte at `a + i`. -/
theorem readLE8_byte (m : BitVec 64 → BitVec 8) (a : BitVec 64) (i : Nat) (hi : i < 8) :
    ((readLE m a 8) >>> (8 * i)).setWidth 8 = m (a + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, toNat_readLE m a 8 (Nat.le_refl _),
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact bytesVal_byte m a 8 i hi

/-! ## The zero-byte test -/

/-- `Lsum i = Σ_{j<i} 256^j`, the value of `i` bytes of `0x01`. -/
def Lsum : Nat → Nat
  | 0 => 0
  | i + 1 => Lsum i + 256 ^ i

theorem Lsum_add (a : Nat) : ∀ b, Lsum (a + b) = Lsum a + 256 ^ a * Lsum b
  | 0 => by simp [Lsum]
  | b + 1 => by
    rw [← Nat.add_assoc, Lsum, Lsum_add a b, Lsum, Nat.pow_add, Nat.mul_add]; omega

theorem Lsum_pow : ∀ i, 255 * Lsum i + 1 = 256 ^ i
  | 0 => by simp [Lsum]
  | i + 1 => by have := Lsum_pow i; rw [Lsum, Nat.pow_succ]; omega

/-- If the low `i` bytes of `X` are nonzero, subtracting `Lsum i` from them does not borrow. -/
theorem Lsum_le_mod (X : Nat) : ∀ i, (∀ j < i, X / 256 ^ j % 256 ≠ 0) → Lsum i ≤ X % 256 ^ i
  | 0, _ => by simp [Lsum]
  | i + 1, h => by
    have ih := Lsum_le_mod X i (fun j hj => h j (by omega))
    have hi := h i (by omega)
    have : 256 ^ i ≤ 256 ^ i * (X / 256 ^ i % 256) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Lsum, Nat.mod_pow_succ]; omega

/-- Byte `i` of `X - 0x0101010101010101 (mod 2^64)`, when the bytes below `i` do not borrow. -/
theorem byte_sub_ones (X i : Nat) (hX : X < 2 ^ 64) (hi : i < 8) (hl : Lsum i ≤ X % 256 ^ i) :
    (X + 0xfefefefefefefeff) % 2 ^ 64 / 256 ^ i % 256 = (X / 256 ^ i % 256 + 255) % 256 := by
  have hP : 0 < 256 ^ i := Nat.pow_pos (by decide)
  have hPQ : 2 ^ 64 = 256 ^ i * 256 ^ (8 - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hL8 : Lsum 8 = Lsum i + 256 ^ i * Lsum (8 - i) := by
    rw [← Lsum_add, Nat.add_sub_cancel' (by omega)]
  have hL8v : Lsum 8 = 0x0101010101010101 := by decide
  have hLh : Lsum (8 - i) = 1 + 256 * Lsum (7 - i) := by
    rw [show 8 - i = 1 + (7 - i) by omega, Lsum_add]; simp [Lsum]
  have hQ : 256 ^ (8 - i) = 256 * 256 ^ (7 - i) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hQL := Lsum_pow (7 - i)
  have hXd := Nat.mod_add_div X (256 ^ i)
  have hxl := Nat.mod_lt X hP
  generalize 256 ^ i = P at *
  generalize X / P = xh at *
  generalize X % P = xl at *
  generalize Lsum (8 - i) = Lh at *
  generalize 256 ^ (8 - i) = Q at *
  generalize Lsum (7 - i) = L' at *
  generalize 256 ^ (7 - i) = Q' at *
  generalize Lsum i = Li at *
  have hA : P * (xh + Q - Lh) + P * Lh = P * xh + P * Q := by
    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
  have hsum : X + 0xfefefefefefefeff = (xl - Li) + P * (xh + Q - Lh) := by omega
  rw [hsum, hPQ, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hP,
    Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mod_mod_of_dvd _ (by rw [hQ]; exact Nat.dvd_mul_right _ _)]
  omega

theorem testBit_byte_high (n i : Nat) :
    n.testBit (8 * i + 7) = decide (128 ≤ n / 256 ^ i % 256) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, Nat.pow_mul, ← Nat.div_div_eq_div_mul]
  simp only [Nat.reducePow]
  generalize n / 256 ^ i = z
  apply decide_eq_decide.mpr; omega

theorem testBit_highs : ∀ k < 64, Nat.testBit 0x8080808080808080 k = decide (k % 8 = 7) := by
  decide

theorem getLsbD_zero64 (k : Nat) : (0 : BitVec 64).getLsbD k = false := BitVec.getLsbD_zero

/-- The test reduced to the high bits of each byte. -/
theorem hasZero_bits (u x : BitVec 64) :
    (u &&& ~~~x &&& 0x8080808080808080#64 = 0) ↔
      ∀ i < 8, ¬ (u.getLsbD (8 * i + 7) = true ∧ x.getLsbD (8 * i + 7) = false) := by
  constructor
  · intro h i hi hb
    have := congrArg (fun v => v.getLsbD (8 * i + 7)) h
    have hH : (0x8080808080808080#64).getLsbD (8 * i + 7) = true := by
      rw [BitVec.getLsbD_ofNat, testBit_highs _ (by omega)]; simp; omega
    have hlt : decide (8 * i + 7 < 64) = true := by simp; omega
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, hH, hb.1, hb.2,
      getLsbD_zero64, hlt] at this
    simp at this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hH : (0x8080808080808080#64).getLsbD k = decide (k % 8 = 7) := by
      rw [BitVec.getLsbD_ofNat, testBit_highs _ hk]; simp [hk]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, hH, getLsbD_zero64]
    by_cases h7 : k % 8 = 7
    · obtain ⟨i, rfl⟩ : ∃ i, k = 8 * i + 7 := ⟨k / 8, by omega⟩
      have := h i (by omega)
      generalize u.getLsbD (8 * i + 7) = bu at this ⊢
      generalize x.getLsbD (8 * i + 7) = bx at this ⊢
      cases bu <;> cases bx <;> simp at this ⊢
    · simp [h7]

theorem byte_toNat (x : BitVec 64) (i : Nat) :
    ((x >>> (8 * i)).setWidth 8).toNat = x.toNat / 256 ^ i % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem toNat_add_ones_neg (x : BitVec 64) :
    (x + 0xfefefefefefefeff#64).toNat = (x.toNat + 0xfefefefefefefeff) % 2 ^ 64 := by
  rw [BitVec.toNat_add]; rfl

/-- musl's word-at-a-time zero-byte test: `(x - 0x01..01) & ~x & 0x80..80` is zero
exactly when no byte of `x` is zero. -/
theorem hasZero_iff (x : BitVec 64) :
    ((x + 0xfefefefefefefeff#64) &&& ~~~x &&& 0x8080808080808080#64 = 0) ↔
      ∀ i < 8, (x >>> (8 * i)).setWidth 8 ≠ 0 := by
  rw [hasZero_bits]
  simp only [← BitVec.testBit_toNat, testBit_byte_high, toNat_add_ones_neg]
  have hX := x.isLt
  have hne : ∀ i, (x >>> (8 * i)).setWidth 8 ≠ 0 ↔ x.toNat / 256 ^ i % 256 ≠ 0 := by
    intro i; rw [← byte_toNat]; constructor
    · intro h h0; exact h (BitVec.eq_of_toNat_eq (by simpa using h0))
    · intro h h0; exact h (by rw [h0]; rfl)
  simp only [hne]
  generalize x.toNat = X at *
  constructor
  · intro h
    have key : ∀ i, i ≤ 8 → ∀ j < i, X / 256 ^ j % 256 ≠ 0 := by
      intro i
      induction i with
      | zero => intro _ j hj; omega
      | succ i ih =>
        intro hi j hj
        have ih' := ih (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact ih' j hj
        · have hb := byte_sub_ones X j hX (by omega) (Lsum_le_mod X j ih')
          have := h j (by omega)
          simp only [hb, decide_eq_true_eq, decide_eq_false_iff_not] at this
          omega
    exact fun i hi => key 8 (Nat.le_refl _) i hi
  · intro h i hi
    have hb := byte_sub_ones X i hX hi (Lsum_le_mod X i (fun j hj => h j (by omega)))
    have := h i hi
    have := Nat.mod_lt (X / 256 ^ i) (show 256 > 0 by decide)
    simp only [hb, decide_eq_true_eq, decide_eq_false_iff_not]
    omega

/-- The zero-byte test on an 8-byte load: zero iff none of the 8 bytes is zero. -/
theorem hasZero_readLE_iff (m : BitVec 64 → BitVec 8) (a : BitVec 64) :
    ((readLE m a 8 + 0xfefefefefefefeff#64) &&& ~~~(readLE m a 8) &&& 0x8080808080808080#64 = 0) ↔
      ∀ i < 8, m (a + BitVec.ofNat 64 i) ≠ 0 := by
  rw [hasZero_iff]
  constructor
  · intro h i hi; rw [← readLE8_byte m a i hi]; exact h i hi
  · intro h i hi; rw [readLE8_byte m a i hi]; exact h i hi

/-! ## Division by 10 by multiplication -/

/-- `mulhu` is the high half of the 128-bit product. -/
theorem toNat_mulhu (rs2 rs1 : BitVec 64) :
    (RV64.mulhu rs2 rs1).toNat = rs1.toNat * rs2.toNat / 2 ^ 64 := by
  have h1 := rs1.isLt
  have h2 := rs2.isLt
  have hp : rs1.toNat * rs2.toNat < 2 ^ 128 := by
    have : rs1.toNat * rs2.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [RV64.mulhu, BitVec.extractLsb_toNat, BitVec.extractLsb'_toNat, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (a := rs1.toNat) (by omega), Nat.mod_eq_of_lt (a := rs2.toNat) (by omega),
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt]
  all_goals first | exact hp | (rw [Nat.div_lt_iff_lt_mul (by decide)]; omega)

/-- gcc's division by 10 on naturals below `2^64`. -/
theorem div10_nat (y : Nat) (h : y < 2 ^ 64) : y * 0xcccccccccccccccd / 2 ^ 64 / 8 = y / 10 := by
  rw [Nat.div_div_eq_div_mul]; simp only [Nat.reducePow, Nat.reduceMul] at h ⊢; omega

/-- gcc's division by 10: `mulhu` by `0xcccccccccccccccd`, then shift right by 3. -/
theorem mulhu_div10 (y : BitVec 64) : (RV64.mulhu 0xcccccccccccccccd#64 y) >>> 3 = y / 10#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_mulhu, BitVec.toNat_udiv, Nat.shiftRight_eq_div_pow]
  exact div10_nat y.toNat y.isLt

/-- The same with the operands of `mulhu` swapped. -/
theorem mulhu_div10' (y : BitVec 64) : (RV64.mulhu y 0xcccccccccccccccd#64) >>> 3 = y / 10#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_mulhu, BitVec.toNat_udiv, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm]
  exact div10_nat y.toNat y.isLt

/-- The last decimal digit as `y - 10 * (y / 10)`. -/
theorem sub_mul_div10 (y : BitVec 64) : y - 10#64 * (y / 10#64) = y % 10#64 := by
  apply BitVec.eq_of_toNat_eq
  have h := y.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h ⊢
  omega

/-- `((q <<< 2) + q) <<< 1` is `10 * q`. -/
theorem mul10_shift (q : BitVec 64) : ((q <<< 2) + q) <<< 1 = 10#64 * q := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The last decimal digit the way the compiled code computes it. -/
theorem digit_of_div10 (y : BitVec 64) :
    y - ((y / 10#64) <<< 2 + y / 10#64) <<< 1 = y % 10#64 := by
  rw [mul10_shift, sub_mul_div10]

end RV64.User.Env.SymExec
