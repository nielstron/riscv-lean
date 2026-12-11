import RISCV.User.Env.Task
import Std.Tactic.BVDecide

/-!
# The arithmetic of the baseline's loop

(from task0005's proof, `submissions/task0005/gauss/proof/Arith.lean`) `lo32 x` is the low 32 bits
of a register, as a number: the value of a C `unsigned` held in it. What `lw` (`extract` then
`sext`), `addiw` and `bgeu` do to those values.
-/

namespace Benchmark.Task0007

open RV64.User

/-- the low 32 bits, as a number -/
def lo32 (x : BitVec 64) : Nat := (x.setWidth 32).toNat

/-- what `lw` gives for a word holding `x`: its low 32 bits, sign-extended -/
def lw (x : BitVec 64) : BitVec 64 := ((((x >>> 0).setWidth 32).setWidth 64).setWidth 32).signExtend 64

theorem lo32_addiw (x : BitVec 64) : lo32 (evalOpImm .addiw 1 (lw x)) = (lo32 x + 1) % 2 ^ 32 := by
  have e : (evalOpImm .addiw 1 (lw x)).setWidth 32 = x.setWidth 32 + 1 := by
    simp only [evalOpImm, RV64.addiw, lw]; bv_decide
  unfold lo32; rw [e, BitVec.toNat_add]; rfl

/-- `bgeu` of a small word and a byte compares their values -/
theorem bgeu_lw (b : BitVec 8) (x : BitVec 64) (hx : lo32 x < 2 ^ 31) :
    evalBranch .bgeu (lw x) (b.setWidth 64) = decide (b.toNat ≤ lo32 x) := by
  have e : lw x = (x.setWidth 32).setWidth 64 := by
    have h : x.setWidth 32 < 0x80000000#32 := by
      rw [BitVec.lt_def]; simpa [lo32] using hx
    unfold lw; bv_decide
  have hb := b.isLt
  have hw := (x.setWidth 32).isLt
  have e1 : ((x.setWidth 32).setWidth 64).toNat = lo32 x := by
    simp only [BitVec.toNat_setWidth, lo32]; omega
  have e2 : (b.setWidth 64).toNat = b.toNat := by simp only [BitVec.toNat_setWidth]; omega
  simp only [evalBranch, e, BitVec.ult, e1, e2]
  by_cases h : b.toNat ≤ lo32 x
  · simp [h]
  · simp [h]; omega

end Benchmark.Task0007
