import LeanRV64D.InstsEnd
import RISCV.User.Exec
import RISCV.User.SailEquiv.FloatPure

/-!
# Sail equivalence proofs for SoftFloat-backed floating-point operations (`F` / `D`)

The Sail model declares its IEEE 754 floating-point primitives (`riscv_f32Add`, `riscv_f64Add`, …)
as `axiom`s in `LeanRV64D.RiscvExtras`, while `RISCV.User.Exec` uses the computable implementations
from `SoftFloat.Sail` (which `scripts/deaxiomatize_sail.py` substitutes for those axioms).

Under `FPAxiomsEq` (asserting that Sail's 36 RV64FD floating-point axioms coincide with
`SoftFloat.Sail`), this file proves that every floating-point arithmetic, FMA, square-root,
comparison, and conversion instruction in `RISCV.User.Exec` is equivalent to its Sail `execute_*`
definition in `LeanRV64D`.
-/

noncomputable section

namespace RV64.User.SailEquiv

open LeanRV64D.Functions
open LeanRV64D.Defs
open RV64.User

private theorem bind_congr_right {α β} (m : SailM α) {f g : α → SailM β}
    (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := by
  exact congrArg (m >>= ·) (funext h)

/-! ## Hypothesis linking Sail's FP axioms to `SoftFloat.Sail` -/

/-- Assumption that Sail's axiomatized RV64FD floating-point primitives match `SoftFloat.Sail`. -/
structure FPAxiomsEq : Prop where
  f32Add    : _root_.riscv_f32Add    = SoftFloat.Sail.riscv_f32Add
  f32Sub    : _root_.riscv_f32Sub    = SoftFloat.Sail.riscv_f32Sub
  f32Mul    : _root_.riscv_f32Mul    = SoftFloat.Sail.riscv_f32Mul
  f32Div    : _root_.riscv_f32Div    = SoftFloat.Sail.riscv_f32Div
  f64Add    : _root_.riscv_f64Add    = SoftFloat.Sail.riscv_f64Add
  f64Sub    : _root_.riscv_f64Sub    = SoftFloat.Sail.riscv_f64Sub
  f64Mul    : _root_.riscv_f64Mul    = SoftFloat.Sail.riscv_f64Mul
  f64Div    : _root_.riscv_f64Div    = SoftFloat.Sail.riscv_f64Div
  f32MulAdd : _root_.riscv_f32MulAdd = SoftFloat.Sail.riscv_f32MulAdd
  f64MulAdd : _root_.riscv_f64MulAdd = SoftFloat.Sail.riscv_f64MulAdd
  f32Sqrt   : _root_.riscv_f32Sqrt   = SoftFloat.Sail.riscv_f32Sqrt
  f64Sqrt   : _root_.riscv_f64Sqrt   = SoftFloat.Sail.riscv_f64Sqrt
  f32Eq     : _root_.riscv_f32Eq     = SoftFloat.Sail.riscv_f32Eq
  f32Lt     : _root_.riscv_f32Lt     = SoftFloat.Sail.riscv_f32Lt
  f32Le     : _root_.riscv_f32Le     = SoftFloat.Sail.riscv_f32Le
  f64Eq     : _root_.riscv_f64Eq     = SoftFloat.Sail.riscv_f64Eq
  f64Lt     : _root_.riscv_f64Lt     = SoftFloat.Sail.riscv_f64Lt
  f64Le     : _root_.riscv_f64Le     = SoftFloat.Sail.riscv_f64Le
  f64ToF32  : _root_.riscv_f64ToF32  = SoftFloat.Sail.riscv_f64ToF32
  f32ToF64  : _root_.riscv_f32ToF64  = SoftFloat.Sail.riscv_f32ToF64
  f32ToI32  : _root_.riscv_f32ToI32  = SoftFloat.Sail.riscv_f32ToI32
  f32ToUi32 : _root_.riscv_f32ToUi32 = SoftFloat.Sail.riscv_f32ToUi32
  f32ToI64  : _root_.riscv_f32ToI64  = SoftFloat.Sail.riscv_f32ToI64
  f32ToUi64 : _root_.riscv_f32ToUi64 = SoftFloat.Sail.riscv_f32ToUi64
  f64ToI32  : _root_.riscv_f64ToI32  = SoftFloat.Sail.riscv_f64ToI32
  f64ToUi32 : _root_.riscv_f64ToUi32 = SoftFloat.Sail.riscv_f64ToUi32
  f64ToI64  : _root_.riscv_f64ToI64  = SoftFloat.Sail.riscv_f64ToI64
  f64ToUi64 : _root_.riscv_f64ToUi64 = SoftFloat.Sail.riscv_f64ToUi64
  i32ToF32  : _root_.riscv_i32ToF32  = SoftFloat.Sail.riscv_i32ToF32
  ui32ToF32 : _root_.riscv_ui32ToF32 = SoftFloat.Sail.riscv_ui32ToF32
  i64ToF32  : _root_.riscv_i64ToF32  = SoftFloat.Sail.riscv_i64ToF32
  ui64ToF32 : _root_.riscv_ui64ToF32 = SoftFloat.Sail.riscv_ui64ToF32
  i32ToF64  : _root_.riscv_i32ToF64  = SoftFloat.Sail.riscv_i32ToF64
  ui32ToF64 : _root_.riscv_ui32ToF64 = SoftFloat.Sail.riscv_ui32ToF64
  i64ToF64  : _root_.riscv_i64ToF64  = SoftFloat.Sail.riscv_i64ToF64
  ui64ToF64 : _root_.riscv_ui64ToF64 = SoftFloat.Sail.riscv_ui64ToF64

/-! ## Rounding mode resolution (`select_instr_or_fcsr_rm` ↔ `State.resolveRm`) -/

/-- Resolve rounding mode purely, matching `State.resolveRm`. -/
def resolveRmPure (frm rm : BitVec 3) : Option (BitVec 3) :=
  let r := if rm = 7 then frm else rm
  if r.toNat ≤ 4 then some r else none

theorem resolveRm_eq_pure (s : State) (rm : BitVec 3) :
    s.resolveRm rm = resolveRmPure s.frm rm := rfl

theorem select_instr_or_fcsr_rm_eq (rm : rounding_mode) :
    (Option.map encdec_rounding_mode_forwards <$> select_instr_or_fcsr_rm rm) =
    (if rm == rounding_mode.RM_DYN then do
       let fcsr_val ← LeanRV64D.readReg Register.fcsr
       pure (resolveRmPure (_get_Fcsr_FRM fcsr_val) 7#3)
     else
       pure (resolveRmPure 0#3 (encdec_rounding_mode_forwards rm))) := by
  cases rm with
  | RM_RNE | RM_RTZ | RM_RDN | RM_RUP | RM_RMM =>
    simp [select_instr_or_fcsr_rm, encdec_rounding_mode_forwards, resolveRmPure]
    rfl
  | RM_DYN =>
    have hdyn : (rounding_mode.RM_DYN == rounding_mode.RM_DYN) = true := rfl
    simp only [select_instr_or_fcsr_rm, hdyn, ↓reduceIte, fcsr_rm_reserved_behavior,
      map_eq_pure_bind, bind_assoc, pure_bind]
    apply bind_congr_right; intro fcsr_val
    generalize _get_Fcsr_FRM fcsr_val = frm
    have hfrm : frm = 0#3 ∨ frm = 1#3 ∨ frm = 2#3 ∨ frm = 3#3 ∨
                frm = 4#3 ∨ frm = 5#3 ∨ frm = 6#3 ∨ frm = 7#3 := by bv_decide
    rcases hfrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [valid_rounding_mode, encdec_rounding_mode_forwards, encdec_rounding_mode_backwards,
        resolveRmPure]

/-! ## Monadic skeletons for rounding-mode FP operations -/

def skeleton_fp_S_bin_rm (rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 32 → BitVec 32 → BitVec 5 × BitVec 32) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  let v2 ← rF_S rs2
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1 v2
    accrue_fflags fflags
    wF_S rd res
    pure RETIRE_SUCCESS

def skeleton_fp_D_bin_rm (rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 64 → BitVec 64 → BitVec 5 × BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  let v2 ← rF_D rs2
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1 v2
    accrue_fflags fflags
    wF_D rd res
    pure RETIRE_SUCCESS

def skeleton_fp_S_fma_rm (rs3 rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 5 × BitVec 32) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  let v2 ← rF_S rs2
  let v3 ← rF_S rs3
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1 v2 v3
    accrue_fflags fflags
    wF_S rd res
    pure RETIRE_SUCCESS

def skeleton_fp_D_fma_rm (rs3 rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 5 × BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  let v2 ← rF_D rs2
  let v3 ← rF_D rs3
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1 v2 v3
    accrue_fflags fflags
    wF_D rd res
    pure RETIRE_SUCCESS

def skeleton_fp_S_un_rm (rs1 : fregidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 32 → BitVec 5 × BitVec 32) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1
    accrue_fflags fflags
    wF_S rd res
    pure RETIRE_SUCCESS

def skeleton_fp_D_un_rm (rs1 : fregidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1
    accrue_fflags fflags
    wF_D rd res
    pure RETIRE_SUCCESS

def skeleton_fp_S_cmp (rs2 rs1 : fregidx) (rd : regidx)
    (f : BitVec 32 → BitVec 32 → BitVec 5 × Bool) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  let v2 ← rF_S rs2
  let (fflags, b) := f v1 v2
  accrue_fflags fflags
  wX_bits rd ((BitVec.ofBool b).setWidth 64)
  pure RETIRE_SUCCESS

def skeleton_fp_D_cmp (rs2 rs1 : fregidx) (rd : regidx)
    (f : BitVec 64 → BitVec 64 → BitVec 5 × Bool) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  let v2 ← rF_D rs2
  let (fflags, b) := f v1 v2
  accrue_fflags fflags
  wX_bits rd ((BitVec.ofBool b).setWidth 64)
  pure RETIRE_SUCCESS

def skeleton_fp_S_to_int_rm (rs1 : fregidx) (rm : rounding_mode) (rd : regidx)
    (f : BitVec 3 → BitVec 32 → BitVec 5 × BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1
    accrue_fflags fflags
    wX_bits rd res
    pure RETIRE_SUCCESS

def skeleton_fp_D_to_int_rm (rs1 : fregidx) (rm : rounding_mode) (rd : regidx)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1
    accrue_fflags fflags
    wX_bits rd res
    pure RETIRE_SUCCESS

def skeleton_int_to_fp_S_rm (rs1 : regidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 32) : SailM ExecutionResult := do
  let v1 ← rX_bits rs1
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1
    accrue_fflags fflags
    wF_S rd res
    pure RETIRE_SUCCESS

def skeleton_int_to_fp_D_rm (rs1 : regidx) (rm : rounding_mode) (rd : fregidx)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 64) : SailM ExecutionResult := do
  let v1 ← rX_bits rs1
  match ← select_instr_or_fcsr_rm rm with
  | none => pure (ExecutionResult.Illegal_Instruction ())
  | some rm' =>
    let (fflags, res) := f (encdec_rounding_mode_forwards rm') v1
    accrue_fflags fflags
    wF_D rd res
    pure RETIRE_SUCCESS

private theorem assert_xlen_ge_64 (msg : String) :
    LeanRV64D.assert (LeanRV64D.Functions.xlen ≥b 64) msg = pure () := by
  simp [LeanRV64D.Functions.xlen, LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert]

/-! ## Binary FP arithmetic (`fbinop`) -/

def toSailFBinOpS : FBinOp → f_bin_rm_op_S
  | .add => f_bin_rm_op_S.FADD_S
  | .sub => f_bin_rm_op_S.FSUB_S
  | .mul => f_bin_rm_op_S.FMUL_S
  | .div => f_bin_rm_op_S.FDIV_S

def toSailFBinOpD : FBinOp → f_bin_rm_op_D
  | .add => f_bin_rm_op_D.FADD_D
  | .sub => f_bin_rm_op_D.FSUB_D
  | .mul => f_bin_rm_op_D.FMUL_D
  | .div => f_bin_rm_op_D.FDIV_D

/-- Single-precision binary FP operation on unboxed 32-bit values, matching `fbinop op .s`. -/
def fbinopS (op : FBinOp) (rm : BitVec 3) (a b : BitVec 32) : BitVec 5 × BitVec 32 :=
  match op with
  | .add => SoftFloat.Sail.riscv_f32Add rm a b
  | .sub => SoftFloat.Sail.riscv_f32Sub rm a b
  | .mul => SoftFloat.Sail.riscv_f32Mul rm a b
  | .div => SoftFloat.Sail.riscv_f32Div rm a b

theorem fbinop_s_eq (op : FBinOp) (rm : BitVec 3) (a b : BitVec 64) :
    fbinop op .s rm a b = liftS (fun _ => fbinopS op rm (unboxS a) (unboxS b)) () := by
  cases op <;> rfl

theorem execute_F_BIN_RM_TYPE_S_eq (h : FPAxiomsEq)
    (rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) (op : FBinOp) :
    execute_F_BIN_RM_TYPE_S rs2 rs1 rm rd (toSailFBinOpS op) =
    skeleton_fp_S_bin_rm rs2 rs1 rm rd (fbinopS op) := by
  unfold execute_F_BIN_RM_TYPE_S skeleton_fp_S_bin_rm
  rw [rF_or_X_S_eq, rF_or_X_S_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro v2
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' =>
    cases op
    · dsimp only [toSailFBinOpS, fbinopS]; rw [h.f32Add, wF_or_X_S_eq]
    · dsimp only [toSailFBinOpS, fbinopS]; rw [h.f32Sub, wF_or_X_S_eq]
    · dsimp only [toSailFBinOpS, fbinopS]; rw [h.f32Mul, wF_or_X_S_eq]
    · dsimp only [toSailFBinOpS, fbinopS]; rw [h.f32Div, wF_or_X_S_eq]

theorem execute_F_BIN_RM_TYPE_D_eq (h : FPAxiomsEq)
    (rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) (op : FBinOp) :
    execute_F_BIN_RM_TYPE_D rs2 rs1 rm rd (toSailFBinOpD op) =
    skeleton_fp_D_bin_rm rs2 rs1 rm rd (fbinop op .d) := by
  unfold execute_F_BIN_RM_TYPE_D skeleton_fp_D_bin_rm
  rw [rF_or_X_D_eq, rF_or_X_D_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro v2
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' =>
    cases op
    · dsimp only [toSailFBinOpD, fbinop]; rw [h.f64Add, wF_or_X_D_eq]
    · dsimp only [toSailFBinOpD, fbinop]; rw [h.f64Sub, wF_or_X_D_eq]
    · dsimp only [toSailFBinOpD, fbinop]; rw [h.f64Mul, wF_or_X_D_eq]
    · dsimp only [toSailFBinOpD, fbinop]; rw [h.f64Div, wF_or_X_D_eq]

/-! ## Fused multiply-add (`fmaop`) -/

def toSailFmaOpS : FmaOp → f_madd_op_S
  | .fmadd  => f_madd_op_S.FMADD_S
  | .fmsub  => f_madd_op_S.FMSUB_S
  | .fnmsub => f_madd_op_S.FNMSUB_S
  | .fnmadd => f_madd_op_S.FNMADD_S

def toSailFmaOpD : FmaOp → f_madd_op_D
  | .fmadd  => f_madd_op_D.FMADD_D
  | .fmsub  => f_madd_op_D.FMSUB_D
  | .fnmsub => f_madd_op_D.FNMSUB_D
  | .fnmadd => f_madd_op_D.FNMADD_D

/-- Single-precision FMA on unboxed 32-bit values, matching `fmaop op .s`. -/
def fmaopS (op : FmaOp) (rm : BitVec 3) (a b c : BitVec 32) : BitVec 5 × BitVec 32 :=
  match op with
  | .fmadd  => SoftFloat.Sail.riscv_f32MulAdd rm a b c
  | .fmsub  => SoftFloat.Sail.riscv_f32MulAdd rm a b (negS c)
  | .fnmsub => SoftFloat.Sail.riscv_f32MulAdd rm (negS a) b c
  | .fnmadd => SoftFloat.Sail.riscv_f32MulAdd rm (negS a) b (negS c)

theorem fmaop_s_eq (op : FmaOp) (rm : BitVec 3) (a b c : BitVec 64) :
    fmaop op .s rm a b c = liftS (fun _ => fmaopS op rm (unboxS a) (unboxS b) (unboxS c)) () := by
  cases op <;> rfl

theorem execute_F_MADD_TYPE_S_eq (h : FPAxiomsEq)
    (rs3 rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) (op : FmaOp) :
    execute_F_MADD_TYPE_S rs3 rs2 rs1 rm rd (toSailFmaOpS op) =
    skeleton_fp_S_fma_rm rs3 rs2 rs1 rm rd (fmaopS op) := by
  unfold execute_F_MADD_TYPE_S skeleton_fp_S_fma_rm
  rw [rF_or_X_S_eq, rF_or_X_S_eq, rF_or_X_S_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro v2
  apply bind_congr_right; intro v3
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' =>
    cases op <;> (
      dsimp only [toSailFmaOpS, fmaopS]
      rw [h.f32MulAdd, wF_or_X_S_eq]
      try rw [negate_S_eq_negS]
      try rw [negate_S_eq_negS])

theorem execute_F_MADD_TYPE_D_eq (h : FPAxiomsEq)
    (rs3 rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) (op : FmaOp) :
    execute_F_MADD_TYPE_D rs3 rs2 rs1 rm rd (toSailFmaOpD op) =
    skeleton_fp_D_fma_rm rs3 rs2 rs1 rm rd (fmaop op .d) := by
  unfold execute_F_MADD_TYPE_D skeleton_fp_D_fma_rm
  rw [rF_or_X_D_eq, rF_or_X_D_eq, rF_or_X_D_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro v2
  apply bind_congr_right; intro v3
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' =>
    cases op <;> (
      dsimp only [toSailFmaOpD, fmaop]
      rw [h.f64MulAdd, wF_or_X_D_eq]
      try rw [negate_D_eq_negD]
      try rw [negate_D_eq_negD])

/-! ## Square root (`fsqrtop`) and float-to-float conversion (`fcvtFFop`) -/

theorem execute_FSQRT_S_eq (h : FPAxiomsEq)
    (rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) :
    execute_F_UN_RM_FF_TYPE_S rs1 rm rd f_un_rm_ff_op_S.FSQRT_S =
    skeleton_fp_S_un_rm rs1 rm rd SoftFloat.Sail.riscv_f32Sqrt := by
  unfold execute_F_UN_RM_FF_TYPE_S skeleton_fp_S_un_rm
  rw [rF_or_X_S_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' => dsimp only; rw [h.f32Sqrt, wF_or_X_S_eq]

theorem execute_FSQRT_D_eq (h : FPAxiomsEq)
    (rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) :
    execute_F_UN_RM_FF_TYPE_D rs1 rm rd f_un_rm_ff_op_D.FSQRT_D =
    skeleton_fp_D_un_rm rs1 rm rd (fsqrtop .d) := by
  unfold execute_F_UN_RM_FF_TYPE_D skeleton_fp_D_un_rm fsqrtop
  dsimp only
  rw [rF_or_X_D_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' => dsimp only; rw [h.f64Sqrt, wF_or_X_D_eq]

theorem execute_FCVT_S_D_eq (h : FPAxiomsEq)
    (rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) :
    execute_F_UN_RM_FF_TYPE_D rs1 rm rd f_un_rm_ff_op_D.FCVT_S_D =
    (do
      let v1 ← rF_D rs1
      match ← select_instr_or_fcsr_rm rm with
      | none => pure (ExecutionResult.Illegal_Instruction ())
      | some rm' =>
        let (fflags, res) := SoftFloat.Sail.riscv_f64ToF32 (encdec_rounding_mode_forwards rm') v1
        accrue_fflags fflags
        wF_S rd res
        pure RETIRE_SUCCESS) := by
  unfold execute_F_UN_RM_FF_TYPE_D
  dsimp only
  rw [rF_or_X_D_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' => dsimp only; rw [h.f64ToF32, wF_or_X_S_eq]

theorem execute_FCVT_D_S_eq (h : FPAxiomsEq)
    (rs1 : fregidx) (rm : rounding_mode) (rd : fregidx) :
    execute_F_UN_RM_FF_TYPE_D rs1 rm rd f_un_rm_ff_op_D.FCVT_D_S =
    (do
      let v1 ← rF_S rs1
      match ← select_instr_or_fcsr_rm rm with
      | none => pure (ExecutionResult.Illegal_Instruction ())
      | some rm' =>
        let (fflags, res) := SoftFloat.Sail.riscv_f32ToF64 (encdec_rounding_mode_forwards rm') v1
        accrue_fflags fflags
        wF_D rd res
        pure RETIRE_SUCCESS) := by
  unfold execute_F_UN_RM_FF_TYPE_D
  dsimp only
  rw [rF_or_X_S_eq]
  apply bind_congr_right; intro v1
  apply bind_congr_right; intro rmo
  cases rmo with
  | none => rfl
  | some rm' => dsimp only; rw [h.f32ToF64, wF_or_X_D_eq]

/-! ## Floating-point comparisons (`fcmpop`) -/

private theorem zero_extend_bool_to_bit_eq (b : Bool) :
    zero_extend (m := 64) (bool_to_bit b) = (BitVec.ofBool b).setWidth 64 := by
  cases b <;> decide

def toSailFCmpOpS : FCmpOp → f_bin_op_x_S
  | .feq => f_bin_op_x_S.FEQ_S
  | .flt => f_bin_op_x_S.FLT_S
  | .fle => f_bin_op_x_S.FLE_S

def toSailFCmpOpD : FCmpOp → f_bin_x_op_D
  | .feq => f_bin_x_op_D.FEQ_D
  | .flt => f_bin_x_op_D.FLT_D
  | .fle => f_bin_x_op_D.FLE_D

def fcmpopS (op : FCmpOp) (a b : BitVec 32) : BitVec 5 × Bool :=
  match op with
  | .feq => SoftFloat.Sail.riscv_f32Eq a b
  | .flt => SoftFloat.Sail.riscv_f32Lt a b
  | .fle => SoftFloat.Sail.riscv_f32Le a b

theorem fcmpop_s_eq (op : FCmpOp) (a b : BitVec 64) :
    fcmpop op .s a b = fcmpopS op (unboxS a) (unboxS b) := by
  cases op <;> rfl

theorem execute_F_BIN_TYPE_X_S_eq (h : FPAxiomsEq)
    (rs2 rs1 : fregidx) (rd : regidx) (op : FCmpOp) :
    execute_F_BIN_TYPE_X_S rs2 rs1 rd (toSailFCmpOpS op) =
    skeleton_fp_S_cmp rs2 rs1 rd (fcmpopS op) := by
  cases op <;> (
    unfold execute_F_BIN_TYPE_X_S toSailFCmpOpS skeleton_fp_S_cmp fcmpopS
    dsimp only
    rw [rF_or_X_S_eq, rF_or_X_S_eq]
    apply bind_congr_right; intro v1
    apply bind_congr_right; intro v2
    try rw [h.f32Eq]
    try rw [h.f32Lt]
    try rw [h.f32Le]
    simp only [zero_extend_bool_to_bit_eq])

theorem execute_F_BIN_X_TYPE_D_eq (h : FPAxiomsEq)
    (rs2 rs1 : fregidx) (rd : regidx) (op : FCmpOp) :
    execute_F_BIN_X_TYPE_D rs2 rs1 rd (toSailFCmpOpD op) =
    skeleton_fp_D_cmp rs2 rs1 rd (fcmpop op .d) := by
  cases op <;> (
    unfold execute_F_BIN_X_TYPE_D toSailFCmpOpD skeleton_fp_D_cmp fcmpop
    dsimp only
    rw [rF_or_X_D_eq, rF_or_X_D_eq]
    apply bind_congr_right; intro v1
    apply bind_congr_right; intro v2
    try rw [h.f64Eq]
    try rw [h.f64Lt]
    try rw [h.f64Le]
    simp only [zero_extend_bool_to_bit_eq])

/-! ## Float-to-integer conversions (`fcvtToIntop`) -/

def toSailFcvtToIntS (signed long : Bool) : f_un_rm_fx_op_S :=
  match signed, long with
  | true,  false => f_un_rm_fx_op_S.FCVT_W_S
  | false, false => f_un_rm_fx_op_S.FCVT_WU_S
  | true,  true  => f_un_rm_fx_op_S.FCVT_L_S
  | false, true  => f_un_rm_fx_op_S.FCVT_LU_S

def toSailFcvtToIntD (signed long : Bool) : f_un_rm_fx_op_D :=
  match signed, long with
  | true,  false => f_un_rm_fx_op_D.FCVT_W_D
  | false, false => f_un_rm_fx_op_D.FCVT_WU_D
  | true,  true  => f_un_rm_fx_op_D.FCVT_L_D
  | false, true  => f_un_rm_fx_op_D.FCVT_LU_D

def fcvtToIntopS (signed long : Bool) (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 64 :=
  let w32 (r : BitVec 5 × BitVec 32) : BitVec 5 × BitVec 64 := (r.1, r.2.signExtend 64)
  match signed, long with
  | true,  false => w32 (SoftFloat.Sail.riscv_f32ToI32 rm a)
  | false, false => w32 (SoftFloat.Sail.riscv_f32ToUi32 rm a)
  | true,  true  => SoftFloat.Sail.riscv_f32ToI64 rm a
  | false, true  => SoftFloat.Sail.riscv_f32ToUi64 rm a

theorem fcvtToIntop_s_eq (signed long : Bool) (rm : BitVec 3) (a : BitVec 64) :
    fcvtToIntop .s signed long rm a = fcvtToIntopS signed long rm (unboxS a) := by
  cases signed <;> cases long <;> rfl

theorem execute_F_UN_RM_FX_TYPE_S_eq (h : FPAxiomsEq)
    (rs1 : fregidx) (rm : rounding_mode) (rd : regidx) (signed long : Bool) :
    execute_F_UN_RM_FX_TYPE_S rs1 rm rd (toSailFcvtToIntS signed long) =
    skeleton_fp_S_to_int_rm rs1 rm rd (fcvtToIntopS signed long) := by
  cases signed <;> cases long <;> (
    unfold execute_F_UN_RM_FX_TYPE_S toSailFcvtToIntS skeleton_fp_S_to_int_rm fcvtToIntopS
    dsimp only
    try rw [assert_xlen_ge_64, pure_bind]
    rw [rF_or_X_S_eq]
    apply bind_congr_right; intro v1
    apply bind_congr_right; intro rmo
    cases rmo with
    | none => rfl
    | some rm' =>
      dsimp only
      try rw [h.f32ToI32]
      try rw [h.f32ToUi32]
      try rw [h.f32ToI64]
      try rw [h.f32ToUi64]
      simp only [sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq])

theorem execute_F_UN_RM_FX_TYPE_D_eq (h : FPAxiomsEq)
    (rs1 : fregidx) (rm : rounding_mode) (rd : regidx) (signed long : Bool) :
    execute_F_UN_RM_FX_TYPE_D rs1 rm rd (toSailFcvtToIntD signed long) =
    skeleton_fp_D_to_int_rm rs1 rm rd (fcvtToIntop .d signed long) := by
  cases signed <;> cases long <;> (
    unfold execute_F_UN_RM_FX_TYPE_D toSailFcvtToIntD skeleton_fp_D_to_int_rm fcvtToIntop
    dsimp only
    try rw [assert_xlen_ge_64, pure_bind]
    rw [rF_or_X_D_eq]
    apply bind_congr_right; intro v1
    apply bind_congr_right; intro rmo
    cases rmo with
    | none => rfl
    | some rm' =>
      dsimp only
      try rw [h.f64ToI32]
      try rw [h.f64ToUi32]
      try rw [h.f64ToI64]
      try rw [h.f64ToUi64]
      simp only [sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq])

/-! ## Integer-to-float conversions (`fcvtOfIntop`) -/

def toSailFcvtOfIntS (signed long : Bool) : f_un_rm_xf_op_S :=
  match signed, long with
  | true,  false => f_un_rm_xf_op_S.FCVT_S_W
  | false, false => f_un_rm_xf_op_S.FCVT_S_WU
  | true,  true  => f_un_rm_xf_op_S.FCVT_S_L
  | false, true  => f_un_rm_xf_op_S.FCVT_S_LU

def toSailFcvtOfIntD (signed long : Bool) : f_un_rm_xf_op_D :=
  match signed, long with
  | true,  false => f_un_rm_xf_op_D.FCVT_D_W
  | false, false => f_un_rm_xf_op_D.FCVT_D_WU
  | true,  true  => f_un_rm_xf_op_D.FCVT_D_L
  | false, true  => f_un_rm_xf_op_D.FCVT_D_LU

def fcvtOfIntopS (signed long : Bool) (rm : BitVec 3) (v : BitVec 64) : BitVec 5 × BitVec 32 :=
  let lo := v.extractLsb' 0 32
  match signed, long with
  | true,  false => SoftFloat.Sail.riscv_i32ToF32 rm lo
  | false, false => SoftFloat.Sail.riscv_ui32ToF32 rm lo
  | true,  true  => SoftFloat.Sail.riscv_i64ToF32 rm v
  | false, true  => SoftFloat.Sail.riscv_ui64ToF32 rm v

theorem fcvtOfIntop_s_eq (signed long : Bool) (rm : BitVec 3) (v : BitVec 64) :
    fcvtOfIntop .s signed long rm v = liftS (fun _ => fcvtOfIntopS signed long rm v) () := by
  cases signed <;> cases long <;> rfl

private theorem extractLsb_31_0_eq (v : BitVec 64) :
    Sail.BitVec.extractLsb v 31 0 = v.extractLsb' 0 32 := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

private theorem extractLsb_63_0_eq (v : BitVec 64) :
    Sail.BitVec.extractLsb v 63 0 = v := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

theorem execute_F_UN_RM_XF_TYPE_S_eq (h : FPAxiomsEq)
    (rs1 : regidx) (rm : rounding_mode) (rd : fregidx) (signed long : Bool) :
    execute_F_UN_RM_XF_TYPE_S rs1 rm rd (toSailFcvtOfIntS signed long) =
    skeleton_int_to_fp_S_rm rs1 rm rd (fcvtOfIntopS signed long) := by
  cases signed <;> cases long <;> (
    unfold execute_F_UN_RM_XF_TYPE_S toSailFcvtOfIntS skeleton_int_to_fp_S_rm fcvtOfIntopS
    dsimp only
    try rw [assert_xlen_ge_64, pure_bind]
    simp only [pure_bind]
    apply bind_congr_right; intro v1
    apply bind_congr_right; intro rmo
    cases rmo with
    | none => rfl
    | some rm' =>
      dsimp only
      try rw [h.i32ToF32]
      try rw [h.ui32ToF32]
      try rw [h.i64ToF32]
      try rw [h.ui64ToF32]
      try rw [extractLsb_31_0_eq]
      try rw [extractLsb_63_0_eq]
      rw [wF_or_X_S_eq])

theorem execute_F_UN_RM_XF_TYPE_D_eq (h : FPAxiomsEq)
    (rs1 : regidx) (rm : rounding_mode) (rd : fregidx) (signed long : Bool) :
    execute_F_UN_RM_XF_TYPE_D rs1 rm rd (toSailFcvtOfIntD signed long) =
    skeleton_int_to_fp_D_rm rs1 rm rd (fcvtOfIntop .d signed long) := by
  cases signed <;> cases long <;> (
    unfold execute_F_UN_RM_XF_TYPE_D toSailFcvtOfIntD skeleton_int_to_fp_D_rm fcvtOfIntop
    dsimp only
    try rw [assert_xlen_ge_64, pure_bind]
    simp only [pure_bind]
    apply bind_congr_right; intro v1
    apply bind_congr_right; intro rmo
    cases rmo with
    | none => rfl
    | some rm' =>
      dsimp only
      try rw [h.i32ToF64]
      try rw [h.ui32ToF64]
      try rw [h.i64ToF64]
      try rw [h.ui64ToF64]
      try rw [extractLsb_31_0_eq]
      try rw [extractLsb_63_0_eq]
      rw [wF_or_X_D_eq])

end RV64.User.SailEquiv
