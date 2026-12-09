import RISCV.User.Env.Task
import Std.Tactic.BVDecide

/-!
# The arithmetic of the two programs

`lo32 x` is the low 32 bits of a register, as a number: the value of a C `unsigned` held in it.
What the instructions of the loop (`lw` = `extract` then `sext`, `addiw`, `addw`, `bltu`) and of the
closed form (`mul`, `srli`) do to those values, and the sum they compute.
-/

namespace Benchmark.Task0005

open RV64.User

/-- the low 32 bits, as a number -/
def lo32 (x : BitVec 64) : Nat := (x.setWidth 32).toNat

/-- what `lw` gives for a word holding `x`: its low 32 bits, sign-extended -/
def lw (x : BitVec 64) : BitVec 64 := ((((x >>> 0).setWidth 32).setWidth 64).setWidth 32).signExtend 64

theorem lo32_lt (x : BitVec 64) : lo32 x < 2 ^ 32 := (x.setWidth 32).isLt

theorem lo32_lw (x : BitVec 64) : lo32 (lw x) = lo32 x := by
  unfold lo32 lw; congr 1; bv_decide

theorem lo32_addiw (x : BitVec 64) : lo32 (evalOpImm .addiw 1 (lw x)) = (lo32 x + 1) % 2 ^ 32 := by
  have e : (evalOpImm .addiw 1 (lw x)).setWidth 32 = x.setWidth 32 + 1 := by
    simp only [evalOpImm, RV64.addiw, lw]; bv_decide
  unfold lo32; rw [e, BitVec.toNat_add]; rfl

theorem lo32_addw (x y : BitVec 64) : lo32 (evalOp .addw (lw x) (lw y)) = (lo32 x + lo32 y) % 2 ^ 32 := by
  have e : (evalOp .addw (lw x) (lw y)).setWidth 32 = x.setWidth 32 + y.setWidth 32 := by
    simp only [evalOp, RV64.addw, lw]; bv_decide
  unfold lo32; rw [e, BitVec.toNat_add]

/-- the exit status of a word: its low 8 bits -/
theorem lw_status (x : BitVec 64) : (lw x).toNat % 256 = lo32 x % 256 := by
  have e : (lw x).setWidth 8 = x.setWidth 8 := by unfold lw; bv_decide
  have h1 : ((lw x).setWidth 8).toNat = (lw x).toNat % 256 := by simp [BitVec.toNat_setWidth]
  have h2 : (x.setWidth 8).toNat = lo32 x % 256 := by
    simp only [lo32, BitVec.toNat_setWidth]; omega
  rw [← h1, e, h2]

/-- `bltu` of a byte and a small word compares their values -/
theorem bltu_lw (b : BitVec 8) (x : BitVec 64) (hx : lo32 x < 2 ^ 31) :
    evalBranch .bltu (b.setWidth 64) (lw x) = decide (b.toNat < lo32 x) := by
  have e : lw x = (x.setWidth 32).setWidth 64 := by
    have h : x.setWidth 32 < 0x80000000#32 := by
      rw [BitVec.lt_def]; simpa [lo32] using hx
    unfold lw; bv_decide
  simp only [evalBranch, e, BitVec.ult, BitVec.toNat_setWidth, lo32]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := (x.setWidth 32).isLt; omega)]

/-! ## The sum -/

/-- `1 + 2 + ⋯ + n`, the number both programs compute -/
def tri (n : Nat) : Nat := n * (n + 1) / 2

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [this]; omega

theorem tri_le (n : Nat) (h : n ≤ 256) : tri n ≤ 32896 := by
  unfold tri
  have : n * (n + 1) ≤ 256 * 257 := Nat.mul_le_mul h (by omega)
  omega

/-- the closed form: `(n + 1) * n >> 1` for a byte `n` -/
theorem gauss_status (b : BitVec 8) :
    (evalShift .srli 1 (evalOp .mul ((b.setWidth 64) + 1) (b.setWidth 64))).toNat % 256 =
      tri b.toNat % 256 := by
  have hb := b.isLt
  have hm : b.toNat * (b.toNat + 1) < 2 ^ 64 := by
    have : b.toNat * (b.toNat + 1) ≤ 255 * 256 := Nat.mul_le_mul (by omega) (by omega)
    omega
  simp only [evalShift, evalOp, RV64.srli, RV64.mul, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth, tri]
  have h1 : (1 : BitVec 6).toNat = 1 := rfl
  have h2 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h1, h2, Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt (a := b.toNat + 1) (by omega), Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow]

end Benchmark.Task0005

namespace Benchmark.Task0005

/-- What both programs do: exit with `1 + 2 + ⋯ + n` (its low 8 bits), where `n` is the first
byte of standard input, or 0 if there is none. -/
def sumSpec : RV64.User.Env.ByteSeq → UInt8
  | [] => 0
  | b :: _ => (tri b.toNat % 256).toUInt8

end Benchmark.Task0005
