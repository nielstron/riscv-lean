import RelExec

/-!
# The program counter stays even

Branch and jump offsets are even in every encoding (`decode32_jal`, …), `jalr` clears bit 0, and
instructions are 2 or 4 bytes long; so an instruction that starts at an even address continues at
an even one (`exec_pc_even`). The relational proof needs this to know that no instruction starts
at the odd byte in which the programs differ.
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env

/-- the offset of a jump or branch is even -/
def OffEven : Instr → Prop
  | .jal _ off => off.toNat % 2 = 0
  | .branch _ _ _ off => off.toNat % 2 = 0
  | _ => True

theorem even_or {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) : (a ||| b) % 2 = 0 := by
  have h1 := Nat.testBit_or a b 0
  simp only [Nat.testBit_zero, ha, hb] at h1
  have : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : ¬ ((a ||| b) % 2 = 1) := by
    intro e; rw [e] at h1; simp at h1
  omega

theorem even_shl (x k : Nat) (hk : 0 < k) : (x <<< k) % 2 = 0 := by
  rw [Nat.shiftLeft_eq]; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _

theorem even_ofNat {n : Nat} (x : Nat) (hn : 0 < n) (h : x % 2 = 0) : (BitVec.ofNat n x).toNat % 2 = 0 := by
  rw [BitVec.toNat_ofNat]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mod_mul_left_mod]; exact h

theorem even_signExtend {n : Nat} (w : Nat) (x : BitVec n) (hn : 0 < n) (hw : n ≤ w)
    (h : x.toNat % 2 = 0) : (x.signExtend w).toNat % 2 = 0 := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have : x.toNat < 2 ^ w := Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hw)
  rw [Nat.mod_eq_of_lt this]
  split
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    have : 2 ^ (j+1) ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by omega) hw
    rw [Nat.pow_succ, Nat.pow_succ] at *
    omega
  · omega

theorem even_sext (n w : Nat) (x : Nat) (hn : 0 < n) (hw : n ≤ w) (h : x % 2 = 0) :
    (sext n w x).toNat % 2 = 0 :=
  even_signExtend w _ hn hw (even_ofNat x hn h)

macro "even_tac" : tactic => `(tactic| first
  | (with_reducible apply even_ofNat _ (by decide)
     repeat' first | with_reducible apply even_or | (with_reducible apply even_shl; decide))
  | (with_reducible apply even_sext _ _ _ (by decide) (by decide)
     repeat' first | with_reducible apply even_or | (with_reducible apply even_shl; decide)))

macro "dec_close" h:ident : tactic => `(tactic| first
  | (cases $h:ident; done)
  | (injection $h:ident with $h:ident; injection $h:ident with _ $h:ident; subst $h:ident; even_tac)
  | (injection $h:ident with $h:ident; injection $h:ident with _ _ _ $h:ident; subst $h:ident; even_tac)
  | (simp [Option.map_eq_some_iff] at $h:ident; done)
  | (rw [Option.map_eq_some_iff] at $h:ident; obtain ⟨_, -, $h:ident⟩ := $h:ident;
     injection $h:ident with _ _ _ $h:ident; subst $h:ident; even_tac))

theorem decodeOpFp_not_jump {a b c d e f : Nat} {i : Instr} (h : decodeOpFp a b c d e f = some i) :
    OffEven i := by
  unfold decodeOpFp at h
  cases hft : decodeFFmt b with
  | none => simp [hft] at h
  | some ft =>
    simp only [hft, Option.bind_eq_bind, Option.bind_some] at h
    cases i
    case jal rd off =>
      repeat' split at h
      all_goals first | (cases h; done) | (cases hs : decodeFFmt f <;> simp_all)
    case branch op rs1 rs2 off =>
      repeat' split at h
      all_goals first | (cases h; done) | (cases hs : decodeFFmt f <;> simp_all)
    all_goals trivial

theorem decode32_even (w : BitVec 32) (i : Instr) (h : decode32 w = some i) : OffEven i := by
  cases i
  case jal rd off =>
    show off.toNat % 2 = 0
    unfold decode32 at h; simp only at h
    split at h
    all_goals first | dec_close h | skip
    all_goals (repeat' split at h) <;> first
      | dec_close h | (simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h; done)
      | exact decodeOpFp_not_jump (i := .jal _ _) h | exact decodeOpFp_not_jump (i := .branch _ _ _ _) h
  case branch op rs1 rs2 off =>
    show off.toNat % 2 = 0
    unfold decode32 at h; simp only at h
    split at h
    all_goals first | dec_close h | skip
    all_goals (repeat' split at h) <;> first
      | dec_close h | (simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h; done)
      | exact decodeOpFp_not_jump (i := .jal _ _) h | exact decodeOpFp_not_jump (i := .branch _ _ _ _) h
  all_goals trivial

theorem decode16_even (w : BitVec 16) (i : Instr) (h : decode16 w = some i) : OffEven i := by
  cases i
  case jal rd off =>
    show off.toNat % 2 = 0
    unfold decode16 at h; simp only at h
    repeat' split at h
    all_goals first | dec_close h | (simp [Option.map_eq_some_iff] at h; done)
  case branch op rs1 rs2 off =>
    show off.toNat % 2 = 0
    unfold decode16 at h; simp only at h
    repeat' split at h
    all_goals first | dec_close h | (simp [Option.map_eq_some_iff] at h; done)
  all_goals trivial

theorem fetch_even {s : State} {i : Instr} {len : BitVec 64} (h : fetch s = some (i, len)) :
    (len = 2 ∨ len = 4) ∧ OffEven i := by
  unfold fetch at h
  simp only at h
  split at h
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨j, hj, e⟩ := h
    injection e with e1 e2
    subst e1 e2
    exact ⟨Or.inr rfl, decode32_even _ _ hj⟩
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨j, hj, e⟩ := h
    injection e with e1 e2
    subst e1 e2
    exact ⟨Or.inl rfl, decode16_even _ _ hj⟩

theorem even_add {a b : BitVec 64} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]; omega

theorem even_clear (x : BitVec 64) : (x &&& ~~~1#64).toNat % 2 = 0 := by
  have h : (x &&& ~~~1#64).getLsbD 0 = false := by simp
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h
  have : (x &&& ~~~1#64).toNat % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

theorem next_even {s : State} {len : BitVec 64} (hs : s.pc.toNat % 2 = 0) (hl : len = 2 ∨ len = 4) :
    (s.next len).pc.toNat % 2 = 0 := by
  simp only [State.next_pc]
  apply even_add hs
  rcases hl with rfl | rfl <;> decide

section pcs
variable (s : State)
theorem pc_setF (r : BitVec 5) (v : BitVec 64) : (s.setF r v).pc = s.pc := rfl
theorem pc_raise (f : BitVec 5) : (s.raise f).pc = s.pc := rfl
theorem pc_fpResult (rd : BitVec 5) (r : BitVec 5 × BitVec 64) : (s.fpResult rd r).pc = s.pc := by
  unfold State.fpResult; rfl
theorem pc_csrWrite (csr : BitVec 12) (v : BitVec 64) : (csrWrite s csr v).pc = s.pc := by
  unfold csrWrite; split <;> rfl
theorem pc_write8 (a : BitVec 64) (v : BitVec 8) : (s.write8 a v).pc = s.pc := rfl
theorem pc_write16 (a : BitVec 64) (v : BitVec 16) : (s.write16 a v).pc = s.pc := by
  unfold State.write16; rw [pc_write8, pc_write8]
theorem pc_write32 (a : BitVec 64) (v : BitVec 32) : (s.write32 a v).pc = s.pc := by
  unfold State.write32; rw [pc_write16, pc_write16]
theorem pc_write64 (a : BitVec 64) (v : BitVec 64) : (s.write64 a v).pc = s.pc := by
  unfold State.write64; rw [pc_write32, pc_write32]
theorem pc_withRes (r : Option (BitVec 64)) : ({ s with reservation := r } : State).pc = s.pc := rfl
theorem pc_ite (c : Prop) [Decidable c] (a b : State) (ha : a.pc = s.pc) (hb : b.pc = s.pc) :
    (if c then a else b).pc = s.pc := by split <;> assumption
end pcs

/-- An instruction at an even address continues at an even one. -/
theorem exec_pc_even {i : Instr} {len : BitVec 64} {s t : State} (he : exec i len s = .ok t)
    (hs : s.pc.toNat % 2 = 0) (hl : len = 2 ∨ len = 4) (hi : OffEven i) : t.pc.toNat % 2 = 0 := by
  have hlen : len.toNat % 2 = 0 := by rcases hl with rfl | rfl <;> decide
  have hn : ∀ x : State, x.pc = s.pc → (x.next len).pc.toNat % 2 = 0 := fun x hx => by
    rw [State.next_pc, hx]; exact even_add hs hlen
  have hoff : ∀ {n : Nat} (o : BitVec n), 0 < n → n ≤ 64 → o.toNat % 2 = 0 →
      (s.pc + o.signExtend 64).toNat % 2 = 0 :=
    fun o h1 h2 h3 => even_add hs (even_signExtend 64 o h1 h2 h3)
  cases i <;> simp only [exec] at he <;> (repeat' split at he) <;>
    first
    | (cases he; done)
    | (injection he with h; subst h; apply hn
       simp [pc_setF, pc_raise, pc_fpResult, pc_csrWrite, pc_write32, pc_write64]; done)
    | (injection he with h; subst h; exact even_clear _)
    | (injection he with h; subst h; exact hoff _ (by decide) (by decide) hi)

end RV64.User.Env.Rel
