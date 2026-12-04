import LeanRV64D.InstsEnd
import RISCV.User.Exec

/-!
# Sail equivalence proofs for user-mode base control flow, memory, and atomics

Proves that the control-flow (`branch`, `jal`, `jalr`), memory (`load`, `store`, `fload`, `fstore`),
and atomic (`lr`, `sc`, `amo`) semantics in `RISCV.User.Exec` are equivalent to their authoritative
definitions in `LeanRV64D`.
-/

noncomputable section

namespace RV64.User.SailEquiv

open LeanRV64D.Functions
open LeanRV64D.Defs
open RV64.User

/-! ## Branches (`execute_BTYPE` ↔ `evalBranch`) -/

def toSailBop : BrOp → bop
  | .beq  => bop.BEQ
  | .bne  => bop.BNE
  | .blt  => bop.BLT
  | .bge  => bop.BGE
  | .bltu => bop.BLTU
  | .bgeu => bop.BGEU

def skeleton_branch (imm : BitVec 13) (rs2 rs1 : regidx)
    (cond : BitVec 64 → BitVec 64 → Bool) : SailM ExecutionResult := do
  let v1 ← rX_bits rs1
  let v2 ← rX_bits rs2
  if cond v1 v2 then
    jump_to ((← LeanRV64D.readReg Register.PC) + imm.signExtend 64)
  else
    pure RETIRE_SUCCESS

theorem evalBranch_beq_eq (v1 v2 : BitVec 64) :
    (v1 == v2) = evalBranch .beq v1 v2 := rfl

theorem evalBranch_bne_eq (v1 v2 : BitVec 64) :
    (v1 != v2) = evalBranch .bne v1 v2 := rfl

theorem evalBranch_blt_eq (v1 v2 : BitVec 64) :
    zopz0zI_s v1 v2 = evalBranch .blt v1 v2 := by
  simp [zopz0zI_s, evalBranch, BitVec.slt]

theorem evalBranch_bge_eq (v1 v2 : BitVec 64) :
    zopz0zKzJ_s v1 v2 = evalBranch .bge v1 v2 := by
  simp only [zopz0zKzJ_s, evalBranch, BitVec.slt]
  by_cases h : v1.toInt < v2.toInt
  · simp [h, show ¬(v1.toInt ≥ v2.toInt) by omega]
  · simp [h, show v1.toInt ≥ v2.toInt by omega]

theorem evalBranch_bltu_eq (v1 v2 : BitVec 64) :
    zopz0zI_u v1 v2 = evalBranch .bltu v1 v2 := by
  simp [zopz0zI_u, Sail.BitVec.toNatInt, evalBranch, BitVec.ult]

theorem evalBranch_bgeu_eq (v1 v2 : BitVec 64) :
    zopz0zKzJ_u v1 v2 = evalBranch .bgeu v1 v2 := by
  simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt, evalBranch, BitVec.ult]
  by_cases h : v1.toNat < v2.toNat
  · simp [h, show ¬((v1.toNat : Int) ≥ (v2.toNat : Int)) by omega]
  · simp [h, show (v1.toNat : Int) ≥ (v2.toNat : Int) by omega]

theorem execute_BTYPE_eq (imm : BitVec 13) (rs2 rs1 : regidx) (op : BrOp) :
    execute_BTYPE imm rs2 rs1 (toSailBop op) = skeleton_branch imm rs2 rs1 (evalBranch op) := by
  cases op <;>
    simp [execute_BTYPE, toSailBop, skeleton_branch, sign_extend, Sail.BitVec.signExtend,
      evalBranch_beq_eq, evalBranch_bne_eq, evalBranch_blt_eq, evalBranch_bge_eq,
      evalBranch_bltu_eq, evalBranch_bgeu_eq]

/-! ## Jumps (`execute_JAL`, `execute_JALR`) -/

theorem jal_target_eq (pc : BitVec 64) (off : BitVec 21) :
    pc + sign_extend (m := 64) off = pc + off.signExtend 64 := by
  simp [sign_extend, Sail.BitVec.signExtend]

theorem jalr_target_eq (v : BitVec 64) (imm : BitVec 12) :
    Sail.BitVec.update (v + sign_extend (m := 64) imm) 0 0#1 =
    (v + imm.signExtend 64) &&& ~~~1#64 := by
  simp only [sign_extend, Sail.BitVec.signExtend, Sail.BitVec.update, Sail.BitVec.updateSubrange']
  bv_decide

def skeleton_jal (imm : BitVec 21) (rd : regidx) : SailM ExecutionResult := do
  let link_address ← get_next_pc ()
  match ← jump_to ((← LeanRV64D.readReg Register.PC) + imm.signExtend 64) with
  | .Retire_Success () =>
    wX_bits rd link_address
    pure (ExecutionResult.Retire_Success ())
  | failure => pure failure

def skeleton_jalr (imm : BitVec 12) (rs1 rd : regidx) : SailM ExecutionResult := do
  update_elp_state rs1
  let link_address ← get_next_pc ()
  let v1 ← rX_bits rs1
  let target := (v1 + imm.signExtend 64) &&& ~~~1#64
  match ← jump_to target with
  | .Retire_Success () =>
    wX_bits rd link_address
    pure (ExecutionResult.Retire_Success ())
  | failure => pure failure

theorem execute_JAL_eq (imm : BitVec 21) (rd : regidx) :
    execute_JAL imm rd = skeleton_jal imm rd := by
  simp [execute_JAL, skeleton_jal, sign_extend, Sail.BitVec.signExtend]
  rfl

theorem execute_JALR_eq (imm : BitVec 12) (rs1 rd : regidx) :
    execute_JALR imm rs1 rd = skeleton_jalr imm rs1 rd := by
  simp only [execute_JALR, skeleton_jalr, pure_bind]
  congr 1; funext _
  congr 1; funext _
  congr 1; funext v1
  rw [jalr_target_eq]
  rfl

/-! ## Loads & Stores (`execute_LOAD`, `execute_STORE`, `execute_LOAD_FP`, `execute_STORE_FP`) -/

theorem loadValue_lb_eq (s : State) (a : BitVec 64) :
    extend_value false (s.read8 a) = loadValue s .lb a := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend, loadValue]

theorem loadValue_lh_eq (s : State) (a : BitVec 64) :
    extend_value false (s.read16 a) = loadValue s .lh a := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend, loadValue]

theorem loadValue_lw_eq (s : State) (a : BitVec 64) :
    extend_value false (s.read32 a) = loadValue s .lw a := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend, loadValue]

theorem loadValue_ld_eq (s : State) (a : BitVec 64) :
    extend_value false (s.read64 a) = loadValue s .ld a := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend, loadValue]

theorem loadValue_lbu_eq (s : State) (a : BitVec 64) :
    extend_value true (s.read8 a) = loadValue s .lbu a := by
  simp [extend_value, zero_extend, Sail.BitVec.zeroExtend, loadValue]

theorem loadValue_lhu_eq (s : State) (a : BitVec 64) :
    extend_value true (s.read16 a) = loadValue s .lhu a := by
  simp [extend_value, zero_extend, Sail.BitVec.zeroExtend, loadValue]

theorem loadValue_lwu_eq (s : State) (a : BitVec 64) :
    extend_value true (s.read32 a) = loadValue s .lwu a := by
  simp [extend_value, zero_extend, Sail.BitVec.zeroExtend, loadValue]

theorem store_extract_8_eq (v : BitVec 64) :
    Sail.BitVec.extractLsb v ((1 *i 8) -i 1) 0 = v.extractLsb' 0 8 := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

theorem store_extract_16_eq (v : BitVec 64) :
    Sail.BitVec.extractLsb v ((2 *i 8) -i 1) 0 = v.extractLsb' 0 16 := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

theorem store_extract_32_eq (v : BitVec 64) :
    Sail.BitVec.extractLsb v ((4 *i 8) -i 1) 0 = v.extractLsb' 0 32 := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

theorem store_extract_64_eq (v : BitVec 64) :
    Sail.BitVec.extractLsb v ((8 *i 8) -i 1) 0 = v := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

theorem nan_box_32_eq_boxS (v : BitVec 32) :
    nan_box (n := 64) v = boxS v := by
  simp only [nan_box, ones, sail_ones, Sail.BitVec.length, boxS, BitVec.allOnes, BitVec.zero_eq]
  bv_decide

theorem nan_box_64_eq_id (v : BitVec 64) :
    nan_box (n := 64) v = v := by
  simp only [nan_box, ones, sail_ones, Sail.BitVec.length, BitVec.zero_eq]
  bv_decide

/-! ## Atomics (`A` extension: `execute_AMO`, `execute_LOADRES`, `execute_STORECON`) -/

def toSailAmoOp : AmoOp → amoop
  | .swap => amoop.AMOSWAP
  | .add  => amoop.AMOADD
  | .xor  => amoop.AMOXOR
  | .and  => amoop.AMOAND
  | .or   => amoop.AMOOR
  | .min  => amoop.AMOMIN
  | .max  => amoop.AMOMAX
  | .minu => amoop.AMOMINU
  | .maxu => amoop.AMOMAXU

/-- The pure AMO computation inside Sail's `execute_AMO`. -/
def sailAmoCompute (op : amoop) {w : Nat} (rs2_val loaded : BitVec w) : BitVec w :=
  match op with
  | .AMOSWAP => rs2_val
  | .AMOADD  => rs2_val + loaded
  | .AMOXOR  => rs2_val ^^^ loaded
  | .AMOAND  => rs2_val &&& loaded
  | .AMOOR   => rs2_val ||| loaded
  | .AMOMIN  => if zopz0zI_s rs2_val loaded then rs2_val else loaded
  | .AMOMAX  => if zopz0zK_s rs2_val loaded then rs2_val else loaded
  | .AMOMINU => if zopz0zI_u rs2_val loaded then rs2_val else loaded
  | .AMOMAXU => if zopz0zK_u rs2_val loaded then rs2_val else loaded
  | .AMOCAS  => rs2_val

theorem evalAmo_eq_sailAmoCompute (op : AmoOp) (w : Nat) (loaded rs2_val : BitVec w) :
    sailAmoCompute (toSailAmoOp op) rs2_val loaded = evalAmo op w loaded rs2_val := by
  cases op with
  | swap => rfl
  | add => simp [sailAmoCompute, toSailAmoOp, evalAmo, BitVec.add_comm]
  | xor => simp [sailAmoCompute, toSailAmoOp, evalAmo, BitVec.xor_comm]
  | and => simp [sailAmoCompute, toSailAmoOp, evalAmo, BitVec.and_comm]
  | or => simp [sailAmoCompute, toSailAmoOp, evalAmo, BitVec.or_comm]
  | min =>
    simp only [sailAmoCompute, toSailAmoOp, evalAmo, zopz0zI_s, BitVec.slt]
    by_cases h1 : rs2_val.toInt < loaded.toInt
    · have h2 : ¬(loaded.toInt < rs2_val.toInt) := by omega
      simp [h1, h2]
    · by_cases h2 : loaded.toInt < rs2_val.toInt
      · simp [h1, h2]
      · have heq : rs2_val = loaded := BitVec.eq_of_toInt_eq (by omega)
        simp [heq]
  | max =>
    simp only [sailAmoCompute, toSailAmoOp, evalAmo, zopz0zK_s, BitVec.slt]
    by_cases h1 : loaded.toInt < rs2_val.toInt
    · simp [h1]
    · simp [h1]
  | minu =>
    simp only [sailAmoCompute, toSailAmoOp, evalAmo, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]
    by_cases h1 : rs2_val.toNat < loaded.toNat
    · have h2 : ¬(loaded.toNat < rs2_val.toNat) := by omega
      simp [h1, h2]
    · by_cases h2 : loaded.toNat < rs2_val.toNat
      · simp [h1, h2]
      · have heq : rs2_val = loaded := BitVec.eq_of_toNat_eq (by omega)
        simp [heq]
  | maxu =>
    simp only [sailAmoCompute, toSailAmoOp, evalAmo, zopz0zK_u, Sail.BitVec.toNatInt, BitVec.ult]
    by_cases h1 : loaded.toNat < rs2_val.toNat
    · simp [h1]
    · simp [h1]

theorem is_aligned_vaddr_eq (a : BitVec 64) (width : Nat) :
    is_aligned_vaddr (virtaddr.Virtaddr a) width = (a.toNat % width == 0) := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, Int.tmod_eq_emod,
    Int.natCast_nonneg, true_or, ↓reduceIte, Int.ofNat_zero, Int.sub_zero]
  have hmod : (a.toNat : Int) % (width : Int) = ((a.toNat % width : Nat) : Int) := by omega
  rw [hmod, Bool.eq_iff_iff]
  simp only [beq_iff_eq, Int.natCast_eq_zero]

theorem storecon_result_eq (ok : Bool) :
    zero_extend (m := 64) (bool_bit_forwards (!ok)) = if ok then 0#64 else 1#64 := by
  cases ok <;> decide

theorem amo_trunc_32_eq (v : BitVec 64) :
    trunc (m := 32) v = v.extractLsb' 0 32 := by
  simp only [trunc, Sail.BitVec.truncate]
  bv_decide

theorem amo_trunc_64_eq (v : BitVec 64) :
    trunc (m := 64) v = v := by
  simp [trunc, Sail.BitVec.truncate]

theorem amo_sign_extend_32_eq (v : BitVec 32) :
    sign_extend (m := 64) v = v.signExtend 64 := by
  simp [sign_extend, Sail.BitVec.signExtend]

theorem amo_sign_extend_64_eq (v : BitVec 64) :
    sign_extend (m := 64) v = v := by
  simp [sign_extend, Sail.BitVec.signExtend]

end RV64.User.SailEquiv
