import LeanRV64D.InstsEnd
import RISCV.User.Exec
import RISCV.User.SailEquiv.Base

/-!
# Sail equivalence proofs for pure floating-point operations (`F` / `D`)

Proves that the pure (axiom-free) floating-point operations in `RISCV.User.Exec` — NaN boxing and
unboxing, negation, sign injection (`fsgnj`/`fsgnjn`/`fsgnjx`), float moves (`fmv.x.w`, `fmv.x.d`,
`fmv.w.x`, `fmv.d.x`), classification (`fclass.s`, `fclass.d`), and `fmin`/`fmax` (`fmin.s`,
`fmax.s`, `fmin.d`, `fmax.d`) — are equivalent to their authoritative Sail definitions in
`LeanRV64D`.
-/

noncomputable section

namespace RV64.User.SailEquiv

open LeanRV64D.Functions
open LeanRV64D.Defs
open RV64.User

/-! ## NaN boxing, unboxing, and FP register accessors -/

theorem nan_unbox_32_eq_unboxS (v : BitVec 64) :
    nan_unbox (m := 32) v = unboxS v := by
  simp only [nan_unbox, Sail.BitVec.length, Sail.BitVec.extractLsb, ones, sail_ones,
    canonical_NaN, zeros, unboxS, canonicalNaNS, BitVec.allOnes, BitVec.zero_eq]
  bv_decide

theorem rF_or_X_S_eq (i : fregidx) :
    rF_or_X_S i = rF_S i := by
  simp [rF_or_X_S, LeanRV64D.Functions.flen, hartSupports, neq_bool, LeanRV64D.assert,
    Sail.ConcurrencyInterfaceV1.PreSail.assert]

theorem wF_or_X_S_eq (i : fregidx) (v : BitVec 32) :
    wF_or_X_S i v = wF_S i v := by
  simp [wF_or_X_S, LeanRV64D.Functions.flen, hartSupports, neq_bool, LeanRV64D.assert,
    Sail.ConcurrencyInterfaceV1.PreSail.assert]

theorem rF_or_X_D_eq (i : fregidx) :
    rF_or_X_D i = rF_D i := by
  simp [rF_or_X_D, LeanRV64D.Functions.flen, hartSupports, neq_bool, LeanRV64D.assert,
    Sail.ConcurrencyInterfaceV1.PreSail.assert]

theorem wF_or_X_D_eq (i : fregidx) (v : BitVec 64) :
    wF_or_X_D i v = wF_D i v := by
  simp [wF_or_X_D, LeanRV64D.Functions.flen, hartSupports, neq_bool, LeanRV64D.assert,
    Sail.ConcurrencyInterfaceV1.PreSail.assert]

/-! ## Negation (`negate_S`, `negate_D`) -/

theorem negate_S_eq_negS (x : BitVec 32) :
    negate_S x = negS x := by
  simp only [negate_S, fsplit_S, fmake_S, negS, Sail.BitVec.extractLsb]
  split <;> bv_decide

theorem negate_D_eq_negD (x : BitVec 64) :
    negate_D x = negD x := by
  simp only [negate_D, fsplit_D, fmake_D, negD, Sail.BitVec.extractLsb]
  split <;> bv_decide

/-! ## Monadic skeletons for FP instructions -/

def skeleton_fp_S_binary (rs2 rs1 rd : fregidx)
    (f : BitVec 32 → BitVec 32 → BitVec 32) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  let v2 ← rF_S rs2
  wF_S rd (f v1 v2)
  pure RETIRE_SUCCESS

def skeleton_fp_D_binary (rs2 rs1 rd : fregidx)
    (f : BitVec 64 → BitVec 64 → BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  let v2 ← rF_D rs2
  wF_D rd (f v1 v2)
  pure RETIRE_SUCCESS

def skeleton_fp_S_binary_flags (rs2 rs1 rd : fregidx)
    (f : BitVec 32 → BitVec 32 → BitVec 5 × BitVec 32) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  let v2 ← rF_S rs2
  let (fflags, res) := f v1 v2
  accrue_fflags fflags
  wF_S rd res
  pure RETIRE_SUCCESS

def skeleton_fp_D_binary_flags (rs2 rs1 rd : fregidx)
    (f : BitVec 64 → BitVec 64 → BitVec 5 × BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  let v2 ← rF_D rs2
  let (fflags, res) := f v1 v2
  accrue_fflags fflags
  wF_D rd res
  pure RETIRE_SUCCESS

def skeleton_fp_S_to_x (rs1 : fregidx) (rd : regidx)
    (f : BitVec 32 → BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_S rs1
  wX_bits rd (f v1)
  pure RETIRE_SUCCESS

def skeleton_fp_D_to_x (rs1 : fregidx) (rd : regidx)
    (f : BitVec 64 → BitVec 64) : SailM ExecutionResult := do
  let v1 ← rF_D rs1
  wX_bits rd (f v1)
  pure RETIRE_SUCCESS

/-! ## Sign injection (`fsgnj`, `fsgnjn`, `fsgnjx` for S and D) -/

theorem sgnj_S_eq (a b : BitVec 32) :
    let (_s1, e1, m1) := fsplit_S a
    let (s2, _e2, _m2) := fsplit_S b
    fmake_S s2 e1 m1 = sgnj .sgnj a b := by
  simp only [fsplit_S, fmake_S, sgnj, Sail.BitVec.extractLsb, BitVec.getMsbD]
  bv_decide

theorem sgnjn_S_eq (a b : BitVec 32) :
    let (_s1, e1, m1) := fsplit_S a
    let (s2, _e2, _m2) := fsplit_S b
    fmake_S (1#1 ^^^ s2) e1 m1 = sgnj .sgnjn a b := by
  simp only [fsplit_S, fmake_S, sgnj, Sail.BitVec.extractLsb, BitVec.getMsbD]
  bv_decide

theorem sgnjx_S_eq (a b : BitVec 32) :
    let (s1, e1, m1) := fsplit_S a
    let (s2, _e2, _m2) := fsplit_S b
    fmake_S (s1 ^^^ s2) e1 m1 = sgnj .sgnjx a b := by
  simp only [fsplit_S, fmake_S, sgnj, Sail.BitVec.extractLsb, BitVec.getMsbD]
  bv_decide

theorem sgnj_D_eq (a b : BitVec 64) :
    let (_s1, e1, m1) := fsplit_D a
    let (s2, _e2, _m2) := fsplit_D b
    fmake_D s2 e1 m1 = sgnj .sgnj a b := by
  simp only [fsplit_D, fmake_D, sgnj, Sail.BitVec.extractLsb, BitVec.getMsbD]
  bv_decide

theorem sgnjn_D_eq (a b : BitVec 64) :
    let (_s1, e1, m1) := fsplit_D a
    let (s2, _e2, _m2) := fsplit_D b
    fmake_D (1#1 ^^^ s2) e1 m1 = sgnj .sgnjn a b := by
  simp only [fsplit_D, fmake_D, sgnj, Sail.BitVec.extractLsb, BitVec.getMsbD]
  bv_decide

theorem sgnjx_D_eq (a b : BitVec 64) :
    let (s1, e1, m1) := fsplit_D a
    let (s2, _e2, _m2) := fsplit_D b
    fmake_D (s1 ^^^ s2) e1 m1 = sgnj .sgnjx a b := by
  simp only [fsplit_D, fmake_D, sgnj, Sail.BitVec.extractLsb, BitVec.getMsbD]
  bv_decide

theorem execute_FSGNJ_S_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_TYPE_F_S rs2 rs1 rd f_bin_op_f_S.FSGNJ_S =
    skeleton_fp_S_binary rs2 rs1 rd (sgnj .sgnj) := by
  unfold execute_F_BIN_TYPE_F_S skeleton_fp_S_binary
  dsimp only
  rw [rF_or_X_S_eq, rF_or_X_S_eq]
  congr 1; funext v1
  congr 1; funext v2
  rw [wF_or_X_S_eq, show fmake_S (fsplit_S v2).1 (fsplit_S v1).2.1 (fsplit_S v1).2.2 = sgnj .sgnj v1 v2 from sgnj_S_eq v1 v2]

theorem execute_FSGNJN_S_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_TYPE_F_S rs2 rs1 rd f_bin_op_f_S.FSGNJN_S =
    skeleton_fp_S_binary rs2 rs1 rd (sgnj .sgnjn) := by
  unfold execute_F_BIN_TYPE_F_S skeleton_fp_S_binary
  dsimp only
  rw [rF_or_X_S_eq, rF_or_X_S_eq]
  congr 1; funext v1
  congr 1; funext v2
  rw [wF_or_X_S_eq, show fmake_S (1#1 ^^^ (fsplit_S v2).1) (fsplit_S v1).2.1 (fsplit_S v1).2.2 = sgnj .sgnjn v1 v2 from sgnjn_S_eq v1 v2]

theorem execute_FSGNJX_S_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_TYPE_F_S rs2 rs1 rd f_bin_op_f_S.FSGNJX_S =
    skeleton_fp_S_binary rs2 rs1 rd (sgnj .sgnjx) := by
  unfold execute_F_BIN_TYPE_F_S skeleton_fp_S_binary
  dsimp only
  rw [rF_or_X_S_eq, rF_or_X_S_eq]
  congr 1; funext v1
  congr 1; funext v2
  rw [wF_or_X_S_eq, show fmake_S ((fsplit_S v1).1 ^^^ (fsplit_S v2).1) (fsplit_S v1).2.1 (fsplit_S v1).2.2 = sgnj .sgnjx v1 v2 from sgnjx_S_eq v1 v2]

theorem execute_FSGNJ_D_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_F_TYPE_D rs2 rs1 rd f_bin_f_op_D.FSGNJ_D =
    skeleton_fp_D_binary rs2 rs1 rd (fsgnjop .sgnj .d) := by
  unfold execute_F_BIN_F_TYPE_D skeleton_fp_D_binary fsgnjop
  dsimp only
  rw [rF_or_X_D_eq, rF_or_X_D_eq]
  congr 1; funext v1
  congr 1; funext v2
  rw [wF_or_X_D_eq, show fmake_D (fsplit_D v2).1 (fsplit_D v1).2.1 (fsplit_D v1).2.2 = sgnj .sgnj v1 v2 from sgnj_D_eq v1 v2]

theorem execute_FSGNJN_D_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_F_TYPE_D rs2 rs1 rd f_bin_f_op_D.FSGNJN_D =
    skeleton_fp_D_binary rs2 rs1 rd (fsgnjop .sgnjn .d) := by
  unfold execute_F_BIN_F_TYPE_D skeleton_fp_D_binary fsgnjop
  dsimp only
  rw [rF_or_X_D_eq, rF_or_X_D_eq]
  congr 1; funext v1
  congr 1; funext v2
  rw [wF_or_X_D_eq, show fmake_D (1#1 ^^^ (fsplit_D v2).1) (fsplit_D v1).2.1 (fsplit_D v1).2.2 = sgnj .sgnjn v1 v2 from sgnjn_D_eq v1 v2]

theorem execute_FSGNJX_D_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_F_TYPE_D rs2 rs1 rd f_bin_f_op_D.FSGNJX_D =
    skeleton_fp_D_binary rs2 rs1 rd (fsgnjop .sgnjx .d) := by
  unfold execute_F_BIN_F_TYPE_D skeleton_fp_D_binary fsgnjop
  dsimp only
  rw [rF_or_X_D_eq, rF_or_X_D_eq]
  congr 1; funext v1
  congr 1; funext v2
  rw [wF_or_X_D_eq, show fmake_D ((fsplit_D v1).1 ^^^ (fsplit_D v2).1) (fsplit_D v1).2.1 (fsplit_D v1).2.2 = sgnj .sgnjx v1 v2 from sgnjx_D_eq v1 v2]

/-! ## Floating-point moves (`fmv.x.w`, `fmv.x.d`, `fmv.w.x`, `fmv.d.x`) -/

theorem fmv_x_w_pure_eq (v : BitVec 64) :
    sign_extend (m := 64) (Sail.BitVec.extractLsb v 31 0) =
    (v.extractLsb' 0 32).signExtend 64 := by
  simp only [sign_extend, Sail.BitVec.signExtend, Sail.BitVec.extractLsb]
  bv_decide

theorem fmv_x_d_pure_eq (v : BitVec 64) :
    sign_extend (m := 64) (Sail.BitVec.extractLsb v 63 0) = v := by
  simp only [sign_extend, Sail.BitVec.signExtend, Sail.BitVec.extractLsb]
  bv_decide

theorem fmv_w_x_pure_eq (v : BitVec 64) :
    nan_box (n := 64) (Sail.BitVec.extractLsb v 31 0) = boxS (v.extractLsb' 0 32) := by
  rw [nan_box_32_eq_boxS]
  congr 1

theorem fmv_d_x_pure_eq (v : BitVec 64) :
    nan_box (n := 64) (Sail.BitVec.extractLsb v 63 0) = v := by
  rw [nan_box_64_eq_id]
  simp only [Sail.BitVec.extractLsb]
  bv_decide

/-! ## Floating-point classification (`fclass.s`, `fclass.d`) -/

private theorem testBit_eq_getLsbD {w : Nat} (v : BitVec w) (i : Nat) :
    v.toNat.testBit i = v.getLsbD i := rfl

private theorem fclassN_f32_bv (v : BitVec 32) :
    BitVec.ofNat 64 (fclassN .f32 v.toNat) =
    let s := v.getLsbD 31
    let ex := v.extractLsb' 23 8
    let frac := v.extractLsb' 0 23
    if ex == 0xFF#8 then
      if frac == 0#23 then (if s then 0x001#64 else 0x080#64)
      else if v.getLsbD 22 then 0x200#64 else 0x100#64
    else if ex == 0#8 then
      if frac == 0#23 then (if s then 0x008#64 else 0x010#64)
      else (if s then 0x004#64 else 0x020#64)
    else (if s then 0x002#64 else 0x040#64) := by
  have hs : v.toNat.testBit 31 = v.getLsbD 31 := rfl
  have hex : ((v.toNat >>> 23) % 2 ^ 8 == 255) = (v.extractLsb' 23 8 == 0xFF#8) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hex0 : ((v.toNat >>> 23) % 2 ^ 8 == 0) = (v.extractLsb' 23 8 == 0#8) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hfrac0 : (v.toNat % 2 ^ 23 == 0) = (v.extractLsb' 0 23 == 0#23) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hq : (v.toNat % 2 ^ 23).testBit 22 = v.getLsbD 22 := by
    rw [Nat.testBit_mod_two_pow]; rfl
  simp only [fclassN, SoftFloat.Fmt.f32, SoftFloat.Fmt.expMax, hs, hex, hex0, hfrac0, hq]
  split <;> (try split) <;> (try split) <;> (try cases v.getLsbD 31) <;> rfl

private theorem fclassN_f64_bv (v : BitVec 64) :
    BitVec.ofNat 64 (fclassN .f64 v.toNat) =
    let s := v.getLsbD 63
    let ex := v.extractLsb' 52 11
    let frac := v.extractLsb' 0 52
    if ex == 0x7FF#11 then
      if frac == 0#52 then (if s then 0x001#64 else 0x080#64)
      else if v.getLsbD 51 then 0x200#64 else 0x100#64
    else if ex == 0#11 then
      if frac == 0#52 then (if s then 0x008#64 else 0x010#64)
      else (if s then 0x004#64 else 0x020#64)
    else (if s then 0x002#64 else 0x040#64) := by
  have hs : v.toNat.testBit 63 = v.getLsbD 63 := rfl
  have hex : ((v.toNat >>> 52) % 2 ^ 11 == 2047) = (v.extractLsb' 52 11 == 0x7FF#11) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hex0 : ((v.toNat >>> 52) % 2 ^ 11 == 0) = (v.extractLsb' 52 11 == 0#11) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hfrac0 : (v.toNat % 2 ^ 52 == 0) = (v.extractLsb' 0 52 == 0#52) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hq : (v.toNat % 2 ^ 52).testBit 51 = v.getLsbD 51 := by
    rw [Nat.testBit_mod_two_pow]; rfl
  simp only [fclassN, SoftFloat.Fmt.f64, SoftFloat.Fmt.expMax, hs, hex, hex0, hfrac0, hq]
  split <;> (try split) <;> (try split) <;> (try cases v.getLsbD 63) <;> rfl

/-- Pure classification function matching Sail's `float_classify` for 32-bit floats. -/
private def classifyPure32 (v : BitVec 32) : float_class :=
  let s := v.getLsbD 31
  let ex := v.extractLsb' 23 8
  let frac := v.extractLsb' 0 23
  if ex == 0xFF#8 then
    if frac == 0#23 then (if s then .float_class_negative_inf else .float_class_positive_inf)
    else if v.getLsbD 22 then .float_class_qnan else .float_class_snan
  else if ex == 0#8 then
    if frac == 0#23 then (if s then .float_class_negative_zero else .float_class_positive_zero)
    else (if s then .float_class_negative_subnormal else .float_class_positive_subnormal)
  else (if s then .float_class_negative_normal else .float_class_positive_normal)

/-- Pure classification function matching Sail's `float_classify` for 64-bit floats. -/
private def classifyPure64 (v : BitVec 64) : float_class :=
  let s := v.getLsbD 63
  let ex := v.extractLsb' 52 11
  let frac := v.extractLsb' 0 52
  if ex == 0x7FF#11 then
    if frac == 0#52 then (if s then .float_class_negative_inf else .float_class_positive_inf)
    else if v.getLsbD 51 then .float_class_qnan else .float_class_snan
  else if ex == 0#11 then
    if frac == 0#52 then (if s then .float_class_negative_zero else .float_class_positive_zero)
    else (if s then .float_class_negative_subnormal else .float_class_positive_subnormal)
  else (if s then .float_class_negative_normal else .float_class_positive_normal)

private theorem float_classify_32_eq (v : BitVec 32) :
    float_classify v = pure (classifyPure32 v) := by
  have hsnan : float_is_snan v = (v.extractLsb' 23 8 == 0xFF#8 && !(v.extractLsb' 0 23 == 0#23) && !v.getLsbD 22) := by
    simp [float_is_snan, float_is_nan, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, is_highest_zero, Sail.BitVec.access, sail_ones, BitVec.zero_eq,
      GetElem?.getElem!, decidableGetElem?]
    bv_decide
  have hqnan : float_is_qnan v = (v.extractLsb' 23 8 == 0xFF#8 && !(v.extractLsb' 0 23 == 0#23) && v.getLsbD 22) := by
    simp [float_is_qnan, float_is_nan, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, is_highest_one, Sail.BitVec.access, sail_ones, BitVec.zero_eq,
      GetElem?.getElem!, decidableGetElem?]
    bv_decide
  have hzero : float_is_zero v = (v.extractLsb' 23 8 == 0#8 && v.extractLsb' 0 23 == 0#23) := by
    simp only [float_is_zero, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_zeros, BitVec.zero_eq]
    bv_decide
  have hsub : float_is_subnormal v = (v.extractLsb' 23 8 == 0#8 && !(v.extractLsb' 0 23 == 0#23)) := by
    simp only [float_is_subnormal, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_zeros, BitVec.zero_eq]
    bv_decide
  have hnorm : float_is_normal v = (!(v.extractLsb' 23 8 == 0xFF#8) && !(v.extractLsb' 23 8 == 0#8)) := by
    simp only [float_is_normal, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, sail_ones, BitVec.zero_eq]
    bv_decide
  have hinf : float_is_inf v = (v.extractLsb' 23 8 == 0xFF#8 && v.extractLsb' 0 23 == 0#23) := by
    simp only [float_is_inf, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, sail_ones, BitVec.zero_eq]
    bv_decide
  have hpos : float_is_positive v = !v.getLsbD 31 := by
    simp [float_is_positive, is_highest_zero, Sail.BitVec.access, Sail.BitVec.length]
    bv_decide
  unfold float_classify classifyPure32
  rw [hsnan, hqnan, hzero, hsub, hnorm, hinf, hpos]
  cases h1 : (v.extractLsb' 23 8 == 0xFF#8) <;>
    cases h2 : (v.extractLsb' 23 8 == 0#8) <;>
    cases h3 : (v.extractLsb' 0 23 == 0#23) <;>
    cases h4 : v.getLsbD 22 <;>
    cases h5 : v.getLsbD 31 <;>
    simp_all

private theorem float_classify_64_eq (v : BitVec 64) :
    float_classify v = pure (classifyPure64 v) := by
  have hsnan : float_is_snan v = (v.extractLsb' 52 11 == 0x7FF#11 && !(v.extractLsb' 0 52 == 0#52) && !v.getLsbD 51) := by
    simp [float_is_snan, float_is_nan, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, is_highest_zero, Sail.BitVec.access, sail_ones, BitVec.zero_eq,
      GetElem?.getElem!, decidableGetElem?]
    bv_decide
  have hqnan : float_is_qnan v = (v.extractLsb' 52 11 == 0x7FF#11 && !(v.extractLsb' 0 52 == 0#52) && v.getLsbD 51) := by
    simp [float_is_qnan, float_is_nan, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, is_highest_one, Sail.BitVec.access, sail_ones, BitVec.zero_eq,
      GetElem?.getElem!, decidableGetElem?]
    bv_decide
  have hzero : float_is_zero v = (v.extractLsb' 52 11 == 0#11 && v.extractLsb' 0 52 == 0#52) := by
    simp only [float_is_zero, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_zeros, BitVec.zero_eq]
    bv_decide
  have hsub : float_is_subnormal v = (v.extractLsb' 52 11 == 0#11 && !(v.extractLsb' 0 52 == 0#52)) := by
    simp only [float_is_subnormal, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_zeros, BitVec.zero_eq]
    bv_decide
  have hnorm : float_is_normal v = (!(v.extractLsb' 52 11 == 0x7FF#11) && !(v.extractLsb' 52 11 == 0#11)) := by
    simp only [float_is_normal, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, sail_ones, BitVec.zero_eq]
    bv_decide
  have hinf : float_is_inf v = (v.extractLsb' 52 11 == 0x7FF#11 && v.extractLsb' 0 52 == 0#52) := by
    simp only [float_is_inf, float_decompose, Sail.BitVec.length, Sail.BitVec.extractLsb,
      is_all_ones, is_all_zeros, sail_ones, BitVec.zero_eq]
    bv_decide
  have hpos : float_is_positive v = !v.getLsbD 63 := by
    simp [float_is_positive, is_highest_zero, Sail.BitVec.access, Sail.BitVec.length]
    bv_decide
  unfold float_classify classifyPure64
  rw [hsnan, hqnan, hzero, hsub, hnorm, hinf, hpos]
  cases h1 : (v.extractLsb' 52 11 == 0x7FF#11) <;>
    cases h2 : (v.extractLsb' 52 11 == 0#11) <;>
    cases h3 : (v.extractLsb' 0 52 == 0#52) <;>
    cases h4 : v.getLsbD 51 <;>
    cases h5 : v.getLsbD 63 <;>
    simp_all

theorem fclass_S_onehot_eq (v : BitVec 32) :
    zero_extend (m := 64) (float_class_onehot_bits_forwards (classifyPure32 v)) =
    BitVec.ofNat 64 (fclassN .f32 v.toNat) := by
  rw [fclassN_f32_bv]
  unfold classifyPure32
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> decide

theorem fclass_D_onehot_eq (v : BitVec 64) :
    zero_extend (m := 64) (float_class_onehot_bits_forwards (classifyPure64 v)) =
    fclassop .d v := by
  simp only [fclassop]
  rw [fclassN_f64_bv]
  unfold classifyPure64
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> decide

theorem execute_FCLASS_S_eq (rs1 : fregidx) (rd : regidx) :
    execute_F_UN_TYPE_X_S rs1 rd f_un_op_x_S.FCLASS_S =
    skeleton_fp_S_to_x rs1 rd (fun v => BitVec.ofNat 64 (fclassN .f32 v.toNat)) := by
  unfold execute_F_UN_TYPE_X_S skeleton_fp_S_to_x
  dsimp only
  rw [rF_or_X_S_eq]
  congr 1; funext v
  rw [float_classify_32_eq, pure_bind, fclass_S_onehot_eq]

theorem execute_FCLASS_D_eq (rs1 : fregidx) (rd : regidx) :
    execute_F_UN_X_TYPE_D rs1 rd f_un_x_op_D.FCLASS_D =
    skeleton_fp_D_to_x rs1 rd (fclassop .d) := by
  unfold execute_F_UN_X_TYPE_D skeleton_fp_D_to_x
  dsimp only
  rw [rF_or_X_D_eq]
  congr 1; funext v
  rw [float_classify_64_eq, pure_bind, fclass_D_onehot_eq]

/-! ## Floating-point min/max (`fmin.s`, `fmax.s`, `fmin.d`, `fmax.d`) -/

private theorem toNatInt_lt_iff {w : Nat} (x y : BitVec w) :
    ((Sail.BitVec.toNatInt x <b Sail.BitVec.toNatInt y) : Bool) = x.ult y := by
  simp [Sail.BitVec.toNatInt, BitVec.ult]

private theorem toNatInt_le_iff {w : Nat} (x y : BitVec w) :
    ((Sail.BitVec.toNatInt x ≤b Sail.BitVec.toNatInt y) : Bool) = x.ule y := by
  simp [Sail.BitVec.toNatInt, BitVec.ule]

private theorem toNatInt_gt_iff {w : Nat} (x y : BitVec w) :
    ((Sail.BitVec.toNatInt x >b Sail.BitVec.toNatInt y) : Bool) = y.ult x := by
  simp [Sail.BitVec.toNatInt, BitVec.ult]

private theorem toNatInt_ge_iff {w : Nat} (x y : BitVec w) :
    ((Sail.BitVec.toNatInt x ≥b Sail.BitVec.toNatInt y) : Bool) = y.ule x := by
  simp [Sail.BitVec.toNatInt, BitVec.ule]

private theorem classify_f32_bv (a : BitVec 32) :
    classify .f32 a.toNat =
    let isNaN := a.extractLsb' 23 8 == 0xFF#8 && !(a.extractLsb' 0 23 == 0#23)
    (isNaN, isNaN && !a.getLsbD 22, if isNaN then false else a.getLsbD 31,
      a.extractLsb' 23 8 == 0#8 && a.extractLsb' 0 23 == 0#23) := by
  have hex : ((a.toNat >>> 23) % 2 ^ 8 == 255) = (a.extractLsb' 23 8 == 0xFF#8) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hex0 : ((a.toNat >>> 23) % 2 ^ 8 == 0) = (a.extractLsb' 23 8 == 0#8) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hfrac0 : (a.toNat % 2 ^ 23 == 0) = (a.extractLsb' 0 23 == 0#23) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hq : (a.toNat % 2 ^ 23).testBit 22 = a.getLsbD 22 := by
    rw [Nat.testBit_mod_two_pow]; rfl
  simp only [classify, SoftFloat.decode, SoftFloat.Fmt.f32, SoftFloat.Fmt.expMax,
    testBit_eq_getLsbD, hex, hex0, hfrac0, hq]
  cases h1 : (a.extractLsb' 23 8 == 0xFF#8) <;>
    cases h2 : (a.extractLsb' 23 8 == 0#8) <;>
    cases h3 : (a.extractLsb' 0 23 == 0#23) <;>
    simp [SoftFloat.Val.sign] <;>
    bv_decide

private theorem classify_f64_bv (a : BitVec 64) :
    classify .f64 a.toNat =
    let isNaN := a.extractLsb' 52 11 == 0x7FF#11 && !(a.extractLsb' 0 52 == 0#52)
    (isNaN, isNaN && !a.getLsbD 51, if isNaN then false else a.getLsbD 63,
      a.extractLsb' 52 11 == 0#11 && a.extractLsb' 0 52 == 0#52) := by
  have hex : ((a.toNat >>> 52) % 2 ^ 11 == 2047) = (a.extractLsb' 52 11 == 0x7FF#11) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hex0 : ((a.toNat >>> 52) % 2 ^ 11 == 0) = (a.extractLsb' 52 11 == 0#11) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hfrac0 : (a.toNat % 2 ^ 52 == 0) = (a.extractLsb' 0 52 == 0#52) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hq : (a.toNat % 2 ^ 52).testBit 51 = a.getLsbD 51 := by
    rw [Nat.testBit_mod_two_pow]; rfl
  simp only [classify, SoftFloat.decode, SoftFloat.Fmt.f64, SoftFloat.Fmt.expMax,
    testBit_eq_getLsbD, hex, hex0, hfrac0, hq]
  cases h1 : (a.extractLsb' 52 11 == 0x7FF#11) <;>
    cases h2 : (a.extractLsb' 52 11 == 0#11) <;>
    cases h3 : (a.extractLsb' 0 52 == 0#52) <;>
    simp [SoftFloat.Val.sign] <;>
    bv_decide

private theorem decode_sign_f32 (a : BitVec 32)
    (hna : (a.extractLsb' 23 8 == 0xFF#8 && !(a.extractLsb' 0 23 == 0#23)) = false) :
    (SoftFloat.decode .f32 a.toNat).sign = a.getLsbD 31 := by
  have h := congrArg (fun x => x.2.2.1) (classify_f32_bv a)
  simp only [hna, Bool.false_eq_true, ↓reduceIte] at h
  simp only [classify] at h
  cases hd : SoftFloat.decode .f32 a.toNat <;> simp [hd, SoftFloat.Val.sign] at h ⊢
  · exfalso
    have hna' := congrArg (fun x => x.1) (classify_f32_bv a)
    simp only [classify, hd, hna] at hna'
    exact Bool.noConfusion hna'
  · exact h
  · exact h
  · exact h

private theorem decode_sign_f64 (a : BitVec 64)
    (hna : (a.extractLsb' 52 11 == 0x7FF#11 && !(a.extractLsb' 0 52 == 0#52)) = false) :
    (SoftFloat.decode .f64 a.toNat).sign = a.getLsbD 63 := by
  have h := congrArg (fun x => x.2.2.1) (classify_f64_bv a)
  simp only [hna, Bool.false_eq_true, ↓reduceIte] at h
  simp only [classify] at h
  cases hd : SoftFloat.decode .f64 a.toNat <;> simp [hd, SoftFloat.Val.sign] at h ⊢
  · exfalso
    have hna' := congrArg (fun x => x.1) (classify_f64_bv a)
    simp only [classify, hd, hna] at hna'
    exact Bool.noConfusion hna'
  · exact h
  · exact h
  · exact h

private theorem eqVal_f32_bv (a b : BitVec 32) :
    SoftFloat.eqVal .f32 a.toNat b.toNat =
    (a == b || (a.extractLsb' 0 31 == 0#31 && b.extractLsb' 0 31 == 0#31)) := by
  have h1 : (a.toNat == b.toNat) = (a == b) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h2 : (a.toNat % 2 ^ 31 == 0) = (a.extractLsb' 0 31 == 0#31) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have h3 : (b.toNat % 2 ^ 31 == 0) = (b.extractLsb' 0 31 == 0#31) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  simp only [SoftFloat.eqVal, SoftFloat.mag, SoftFloat.Fmt.f32, h1, h2, h3]

private theorem eqVal_f64_bv (a b : BitVec 64) :
    SoftFloat.eqVal .f64 a.toNat b.toNat =
    (a == b || (a.extractLsb' 0 63 == 0#63 && b.extractLsb' 0 63 == 0#63)) := by
  have h1 : (a.toNat == b.toNat) = (a == b) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
  have h2 : (a.toNat % 2 ^ 63 == 0) = (a.extractLsb' 0 63 == 0#63) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have h3 : (b.toNat % 2 ^ 63 == 0) = (b.extractLsb' 0 63 == 0#63) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  simp only [SoftFloat.eqVal, SoftFloat.mag, SoftFloat.Fmt.f64, h1, h2, h3]

private theorem ltVal_f32_bv (a b : BitVec 32)
    (hna : (a.extractLsb' 23 8 == 0xFF#8 && !(a.extractLsb' 0 23 == 0#23)) = false)
    (hnb : (b.extractLsb' 23 8 == 0xFF#8 && !(b.extractLsb' 0 23 == 0#23)) = false) :
    SoftFloat.ltVal .f32 a.toNat b.toNat =
    if a.getLsbD 31 != b.getLsbD 31 then
      a.getLsbD 31 && !(a.extractLsb' 0 31 == 0#31 && b.extractLsb' 0 31 == 0#31)
    else if a.getLsbD 31 then (b.extractLsb' 0 31).ult (a.extractLsb' 0 31)
    else (a.extractLsb' 0 31).ult (b.extractLsb' 0 31) := by
  have hma : (a.toNat % 2 ^ 31 == 0) = (a.extractLsb' 0 31 == 0#31) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hmb : (b.toNat % 2 ^ 31 == 0) = (b.extractLsb' 0 31 == 0#31) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hgt : decide (a.toNat % 2 ^ 31 > b.toNat % 2 ^ 31) = (b.extractLsb' 0 31).ult (a.extractLsb' 0 31) := by
    simp [BitVec.ult, BitVec.extractLsb'_toNat]
  have hlt : decide (a.toNat % 2 ^ 31 < b.toNat % 2 ^ 31) = (a.extractLsb' 0 31).ult (b.extractLsb' 0 31) := by
    simp [BitVec.ult, BitVec.extractLsb'_toNat]
  simp only [SoftFloat.ltVal]
  rw [decode_sign_f32 a hna, decode_sign_f32 b hnb]
  simp only [SoftFloat.mag, SoftFloat.Fmt.f32, show (8 + 23 : Nat) = 31 from rfl, hma, hmb, hgt, hlt]

private theorem ltVal_f64_bv (a b : BitVec 64)
    (hna : (a.extractLsb' 52 11 == 0x7FF#11 && !(a.extractLsb' 0 52 == 0#52)) = false)
    (hnb : (b.extractLsb' 52 11 == 0x7FF#11 && !(b.extractLsb' 0 52 == 0#52)) = false) :
    SoftFloat.ltVal .f64 a.toNat b.toNat =
    if a.getLsbD 63 != b.getLsbD 63 then
      a.getLsbD 63 && !(a.extractLsb' 0 63 == 0#63 && b.extractLsb' 0 63 == 0#63)
    else if a.getLsbD 63 then (b.extractLsb' 0 63).ult (a.extractLsb' 0 63)
    else (a.extractLsb' 0 63).ult (b.extractLsb' 0 63) := by
  have hma : (a.toNat % 2 ^ 63 == 0) = (a.extractLsb' 0 63 == 0#63) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hmb : (b.toNat % 2 ^ 63 == 0) = (b.extractLsb' 0 63 == 0#63) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.extractLsb'_toNat]
  have hgt : decide (a.toNat % 2 ^ 63 > b.toNat % 2 ^ 63) = (b.extractLsb' 0 63).ult (a.extractLsb' 0 63) := by
    simp [BitVec.ult, BitVec.extractLsb'_toNat]
  have hlt : decide (a.toNat % 2 ^ 63 < b.toNat % 2 ^ 63) = (a.extractLsb' 0 63).ult (b.extractLsb' 0 63) := by
    simp [BitVec.ult, BitVec.extractLsb'_toNat]
  simp only [SoftFloat.ltVal]
  rw [decode_sign_f64 a hna, decode_sign_f64 b hnb]
  simp only [SoftFloat.mag, SoftFloat.Fmt.f64, show (11 + 52 : Nat) = 63 from rfl, hma, hmb, hgt, hlt]

/-- Pure Sail `fmin.s`/`fmax.s` computation matching `execute_F_BIN_TYPE_F_S`. -/
def fminmaxS (isMax : Bool) (a b : BitVec 32) : BitVec 5 × BitVec 32 :=
  let (fl, r) := fminmaxN .f32 isMax a.toNat b.toNat
  (BitVec.ofNat 5 fl, BitVec.ofNat 32 r)

private theorem fle_S_bv (v1 v2 : BitVec 32) :
    fle_S v1 v2 true =
    (let (s1, e1, m1) := fsplit_S v1
     let (s2, e2, m2) := fsplit_S v2
     let v1Is0 := f_is_neg_zero_S v1 || f_is_pos_zero_S v1
     let v2Is0 := f_is_neg_zero_S v2 || f_is_pos_zero_S v2
     let res :=
       if (s1 == 0#1 && s2 == 0#1) then (if e1 == e2 then m1.ule m2 else e1.ult e2)
       else if (s1 == 0#1 && s2 == 1#1) then (v1Is0 && v2Is0)
       else if (s1 == 1#1 && s2 == 0#1) then true
       else (if e1 == e2 then m2.ule m1 else e2.ult e1)
     (res, if f_is_SNaN_S v1 || f_is_SNaN_S v2 then nvFlag () else zeros (n := 5))) := by
  simp only [fle_S, toNatInt_lt_iff, toNatInt_le_iff, ↓reduceIte]

private theorem fle_D_bv (v1 v2 : BitVec 64) :
    fle_D v1 v2 true =
    (let (s1, e1, m1) := fsplit_D v1
     let (s2, e2, m2) := fsplit_D v2
     let v1Is0 := f_is_neg_zero_D v1 || f_is_pos_zero_D v1
     let v2Is0 := f_is_neg_zero_D v2 || f_is_pos_zero_D v2
     let res :=
       if (s1 == 0#1 && s2 == 0#1) then (if e1 == e2 then m1.ule m2 else e1.ult e2)
       else if (s1 == 0#1 && s2 == 1#1) then (v1Is0 && v2Is0)
       else if (s1 == 1#1 && s2 == 0#1) then true
       else (if e1 == e2 then m2.ule m1 else e2.ult e1)
     (res, if f_is_SNaN_D v1 || f_is_SNaN_D v2 then nvFlag () else zeros (n := 5))) := by
  simp only [fle_D, toNatInt_lt_iff, toNatInt_le_iff, ↓reduceIte]

private theorem fminmaxS_eq_sail (isMax : Bool) (a b : BitVec 32) :
    let (cmp, fflags) := if isMax then fle_S b a true else fle_S a b true
    let res :=
      if (f_is_NaN_S a && f_is_NaN_S b) then canonical_NaN_S ()
      else if f_is_NaN_S a then b
      else if f_is_NaN_S b then a
      else if (f_is_neg_zero_S a && f_is_pos_zero_S b) then (if isMax then b else a)
      else if (f_is_neg_zero_S b && f_is_pos_zero_S a) then (if isMax then a else b)
      else if cmp then a else b
    (fflags, res) = fminmaxS isMax a b := by
  have hqnan : BitVec.ofNat 32 SoftFloat.Fmt.f32.qnan = 0x7FC00000#32 := by decide
  have hcnan : canonical_NaN_S () = 0x7FC00000#32 := by decide
  have hnv : ∀ x : Bool, BitVec.ofNat 5 (SoftFloat.nvIf x) = if x then 0b10000#5 else 0#5 := by
    intro x; cases x <;> decide
  have hnat32 : ∀ x : BitVec 32, BitVec.ofNat 32 x.toNat = x := fun x => by simp
  simp only [fminmaxS, fminmaxN, classify_f32_bv, fle_S_bv]
  cases hna : (a.extractLsb' 23 8 == 0xFF#8 && !(a.extractLsb' 0 23 == 0#23)) <;>
    cases hnb : (b.extractLsb' 23 8 == 0xFF#8 && !(b.extractLsb' 0 23 == 0#23))
  · -- neither NaN
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ltVal_f32_bv a b hna hnb, ltVal_f32_bv b a hnb hna, eqVal_f32_bv]
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_S, f_is_NaN_S, f_is_SNaN_S, f_is_neg_zero_S,
        f_is_pos_zero_S, hcnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.false_eq_true, ↓reduceIte, apply_ite (BitVec.ofNat 32), hnat32]
       constructor <;> bv_decide)
  · -- b is NaN, a is not
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_S, f_is_NaN_S, f_is_SNaN_S, f_is_neg_zero_S,
        f_is_pos_zero_S, hcnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hnat32]
       constructor <;> bv_decide)
  · -- a is NaN, b is not
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_S, f_is_NaN_S, f_is_SNaN_S, f_is_neg_zero_S,
        f_is_pos_zero_S, hcnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hnat32]
       constructor <;> bv_decide)
  · -- both NaN
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_S, f_is_NaN_S, f_is_SNaN_S, f_is_neg_zero_S,
        f_is_pos_zero_S, hcnan, hqnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.and_self, Bool.true_and, ↓reduceIte]
       constructor <;> bv_decide)

private theorem fminmaxD_eq_sail (isMax : Bool) (a b : BitVec 64) :
    let (cmp, fflags) := if isMax then fle_D b a true else fle_D a b true
    let res :=
      if (f_is_NaN_D a && f_is_NaN_D b) then canonical_NaN_D ()
      else if f_is_NaN_D a then b
      else if f_is_NaN_D b then a
      else if (f_is_neg_zero_D a && f_is_pos_zero_D b) then (if isMax then b else a)
      else if (f_is_neg_zero_D b && f_is_pos_zero_D a) then (if isMax then a else b)
      else if cmp then a else b
    (fflags, res) = fminmaxop isMax .d a b := by
  have hqnan : BitVec.ofNat 64 SoftFloat.Fmt.f64.qnan = 0x7FF8000000000000#64 := by decide
  have hcnan : canonical_NaN_D () = 0x7FF8000000000000#64 := by decide
  have hnv : ∀ x : Bool, BitVec.ofNat 5 (SoftFloat.nvIf x) = if x then 0b10000#5 else 0#5 := by
    intro x; cases x <;> decide
  have hnat64 : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  simp only [fminmaxop, fminmaxN, classify_f64_bv, fle_D_bv]
  cases hna : (a.extractLsb' 52 11 == 0x7FF#11 && !(a.extractLsb' 0 52 == 0#52)) <;>
    cases hnb : (b.extractLsb' 52 11 == 0x7FF#11 && !(b.extractLsb' 0 52 == 0#52))
  · -- neither NaN
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ltVal_f64_bv a b hna hnb, ltVal_f64_bv b a hnb hna, eqVal_f64_bv]
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_D, f_is_NaN_D, f_is_SNaN_D, f_is_neg_zero_D,
        f_is_pos_zero_D, hcnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.false_eq_true, ↓reduceIte, apply_ite (BitVec.ofNat 64), hnat64]
       constructor <;> bv_decide)
  · -- b is NaN, a is not
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_D, f_is_NaN_D, f_is_SNaN_D, f_is_neg_zero_D,
        f_is_pos_zero_D, hcnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hnat64]
       constructor <;> bv_decide)
  · -- a is NaN, b is not
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_D, f_is_NaN_D, f_is_SNaN_D, f_is_neg_zero_D,
        f_is_pos_zero_D, hcnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hnat64]
       constructor <;> bv_decide)
  · -- both NaN
    cases isMax <;>
      (simp only [Prod.mk.injEq, fsplit_D, f_is_NaN_D, f_is_SNaN_D, f_is_neg_zero_D,
        f_is_pos_zero_D, hcnan, hqnan, hnv, nvFlag, ones, sail_ones, zeros, BitVec.zero_eq,
        Sail.BitVec.extractLsb, Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?,
        Bool.and_self, Bool.true_and, ↓reduceIte]
       constructor <;> bv_decide)

theorem execute_FMIN_S_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_TYPE_F_S rs2 rs1 rd f_bin_op_f_S.FMIN_S =
    skeleton_fp_S_binary_flags rs2 rs1 rd (fminmaxS false) := by
  unfold execute_F_BIN_TYPE_F_S skeleton_fp_S_binary_flags
  dsimp only
  rw [rF_or_X_S_eq, rF_or_X_S_eq]
  congr 1; funext v1
  congr 1; funext v2
  have h := fminmaxS_eq_sail false v1 v2
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h, wF_or_X_S_eq]

theorem execute_FMAX_S_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_TYPE_F_S rs2 rs1 rd f_bin_op_f_S.FMAX_S =
    skeleton_fp_S_binary_flags rs2 rs1 rd (fminmaxS true) := by
  unfold execute_F_BIN_TYPE_F_S skeleton_fp_S_binary_flags
  dsimp only
  rw [rF_or_X_S_eq, rF_or_X_S_eq]
  congr 1; funext v1
  congr 1; funext v2
  have h := fminmaxS_eq_sail true v1 v2
  simp only [↓reduceIte] at h
  rw [← h, wF_or_X_S_eq]

theorem execute_FMIN_D_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_F_TYPE_D rs2 rs1 rd f_bin_f_op_D.FMIN_D =
    skeleton_fp_D_binary_flags rs2 rs1 rd (fminmaxop false .d) := by
  unfold execute_F_BIN_F_TYPE_D skeleton_fp_D_binary_flags
  dsimp only
  rw [rF_or_X_D_eq, rF_or_X_D_eq]
  congr 1; funext v1
  congr 1; funext v2
  have h := fminmaxD_eq_sail false v1 v2
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h, wF_or_X_D_eq]

theorem execute_FMAX_D_eq (rs2 rs1 rd : fregidx) :
    execute_F_BIN_F_TYPE_D rs2 rs1 rd f_bin_f_op_D.FMAX_D =
    skeleton_fp_D_binary_flags rs2 rs1 rd (fminmaxop true .d) := by
  unfold execute_F_BIN_F_TYPE_D skeleton_fp_D_binary_flags
  dsimp only
  rw [rF_or_X_D_eq, rF_or_X_D_eq]
  congr 1; funext v1
  congr 1; funext v2
  have h := fminmaxD_eq_sail true v1 v2
  simp only [↓reduceIte] at h
  rw [← h, wF_or_X_D_eq]

end RV64.User.SailEquiv
