import RISCV.User.SailEquiv.Spec
import RISCV.User.SailEquiv.StateHelpers
import RISCV.SailToRV64
import RISCV.SailPureToInstructions

/-!
# Sail ↔ User Execution Equivalence Proofs: M Extension (Integer Multiplication and Division)

Per-instruction execution equivalence proofs verified against `Generated/CheckStatements.lean`.
-/

set_option linter.unusedVariables false

namespace RV64.User.SailEquiv

open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

theorem exec_op_mulh_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_MUL (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) { result_part := VectorHalf.High, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Signed }) (exec (Instr.op ROp.mulh rd rs1 rs2) len u) len u σ := by
  rw [_root_.mul_eq]
  simpa [exec, evalOp, pure, Except.pure, RV64.mulh_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.mul val2 val1 { result_part := VectorHalf.High, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Signed })

theorem exec_op_mulhsu_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_MUL (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) { result_part := VectorHalf.High, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Unsigned }) (exec (Instr.op ROp.mulhsu rd rs1 rs2) len u) len u σ := by
  rw [_root_.mul_eq]
  simpa [exec, evalOp, pure, Except.pure, RV64.mulhsu_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.mul val2 val1 { result_part := VectorHalf.High, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Unsigned })

theorem exec_op_mulhu_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_MUL (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) { result_part := VectorHalf.High, signed_rs1 := Signedness.Unsigned, signed_rs2 := Signedness.Unsigned }) (exec (Instr.op ROp.mulhu rd rs1 rs2) len u) len u σ := by
  rw [_root_.mul_eq]
  simpa [exec, evalOp, pure, Except.pure, RV64.mulhu_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.mul val2 val1 { result_part := VectorHalf.High, signed_rs1 := Signedness.Unsigned, signed_rs2 := Signedness.Unsigned })

theorem exec_op_mul_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_MUL (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) { result_part := VectorHalf.Low, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Signed }) (exec (Instr.op ROp.mul rd rs1 rs2) len u) len u σ := by
  rw [_root_.mul_eq]
  simpa [exec, evalOp, pure, Except.pure, RV64.mul_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.mul val2 val1 { result_part := VectorHalf.Low, signed_rs1 := Signedness.Signed, signed_rs2 := Signedness.Signed })

theorem exec_op_div_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_DIV (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false) (exec (Instr.op ROp.div rd rs1 rs2) len u) len u σ := by
  rw [_root_.div_eq]
  have h : SailRV64.div (u.getX rs2) (u.getX rs1) false = RV64.div (u.getX rs2) (u.getX rs1) :=
    RV64.div_eq (u.getX rs1) (u.getX rs2)
  simpa [exec, evalOp, pure, Except.pure, h] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.div val2 val1 Bool.false)

theorem exec_op_divu_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_DIV (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.true) (exec (Instr.op ROp.divu rd rs1 rs2) len u) len u σ := by
  rw [_root_.div_eq]
  have h : SailRV64.div (u.getX rs2) (u.getX rs1) true = RV64.divu (u.getX rs2) (u.getX rs1) :=
    RV64.divu_eq (u.getX rs1) (u.getX rs2)
  simpa [exec, evalOp, pure, Except.pure, h] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.div val2 val1 Bool.true)

theorem exec_op_rem_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_REM (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false) (exec (Instr.op ROp.rem rd rs1 rs2) len u) len u σ := by
  rw [rem_signed_eq]
  simpa [exec, evalOp, pure, Except.pure, RV64.rem_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.rem Bool.false val2 val1)

theorem exec_op_remu_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_REM (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.true) (exec (Instr.op ROp.remu rd rs1 rs2) len u) len u σ := by
  rw [rem_unsigned_eq]
  simpa [exec, evalOp, pure, Except.pure, RV64.remu_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.rem Bool.true val2 val1)

theorem exec_op_mulw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_MULW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.op ROp.mulw rd rs1 rs2) len u) len u σ := by
  rw [_root_.mulw_eq]
  simpa [exec, evalOp, pure, Except.pure, RV64.mulw_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.mulw val2 val1)

theorem exec_op_divw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_DIVW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false) (exec (Instr.op ROp.divw rd rs1 rs2) len u) len u σ := by
  rw [_root_.divw_eq]
  have h : SailRV64.divw (u.getX rs2) (u.getX rs1) false = RV64.divw (u.getX rs2) (u.getX rs1) :=
    RV64.divw_eq (u.getX rs1) (u.getX rs2)
  simpa [exec, evalOp, pure, Except.pure, h] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.divw val2 val1 Bool.false)

theorem exec_op_divuw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_DIVW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.true) (exec (Instr.op ROp.divuw rd rs1 rs2) len u) len u σ := by
  rw [_root_.divw_eq]
  have h : SailRV64.divw (u.getX rs2) (u.getX rs1) true = RV64.divuw (u.getX rs2) (u.getX rs1) :=
    RV64.divuw_eq (u.getX rs1) (u.getX rs2)
  simpa [exec, evalOp, pure, Except.pure, h] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.divw val2 val1 Bool.true)

theorem exec_op_remw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_REMW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false) (exec (Instr.op ROp.remw rd rs1 rs2) len u) len u σ := by
  rw [remw_signed_eq]
  have h : SailRV64.remw false (u.getX rs2) (u.getX rs1) = RV64.remw (u.getX rs2) (u.getX rs1) :=
    RV64.remw_eq (u.getX rs1) (u.getX rs2)
  simpa [exec, evalOp, pure, Except.pure, h] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.remw Bool.false val2 val1)

theorem exec_op_remuw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_REMW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) Bool.true) (exec (Instr.op ROp.remuw rd rs1 rs2) len u) len u σ := by
  rw [remw_unsigned_eq]
  have h : SailRV64.remw true (u.getX rs2) (u.getX rs1) = RV64.remuw (u.getX rs2) (u.getX rs1) :=
    RV64.remuw_eq (u.getX rs1) (u.getX rs2)
  simpa [exec, evalOp, pure, Except.pure, h] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd
      (fun val1 val2 => SailRV64.remw Bool.true val2 val1)

end RV64.User.SailEquiv
