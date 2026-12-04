import RISCV.User.SailEquiv.Spec
import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.ControlHelpers
import RISCV.User.SailEquiv.MemHelpers
import RISCV.User.SailEquiv.Base
import RISCV.SailToRV64
import RISCV.SailPureToInstructions

/-!
# Sail ↔ User Execution Equivalence Proofs: RV64I Base Integer (including Zifencei & Hints)

Per-instruction execution equivalence proofs verified against `Generated/CheckStatements.lean`.
-/

set_option linter.unusedVariables false

namespace RV64.User.SailEquiv

open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

private theorem setX_zero (u : State) (v : BitVec 64) : u.setX (BitVec.ofNat 5 0) v = u := by
  simp [State.setX]

private theorem execEquiv_pure_retire {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len) :
    ExecEquiv (Pure.pure RETIRE_SUCCESS) (.ok (u.next len)) len u σ :=
  execEquiv_of_retire hrel rfl (setSailReg_get?_self _ .nextPC _)
    (next_pc_aligned hrel.pc_aligned hlen) (hrel.setSailReg_nextPC (u.pc + len))

private theorem exec_branch_eq (op : BrOp) (rs1 rs2 : Reg) (off : BitVec 13) (len : BitVec 64) (u : State) :
    exec (Instr.branch op rs1 rs2 off) len u =
      .ok (if evalBranch op (u.getX rs1) (u.getX rs2) then { u with pc := u.pc + sign_extend off } else u.next len) := by
  simp only [exec, pure, Except.pure, sign_extend, Sail.BitVec.signExtend]
  split <;> rfl

private theorem setX_pc_eq (u : State) (rd : Reg) (v : BitVec 64) :
    (u.setX rd v).pc = u.pc := by
  simp [State.setX]; split <;> rfl

private theorem execEquiv_load_aux {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (imm : BitVec 12) (rs1 rd : Reg) (is_unsigned : Bool) (width : Nat)
    (hw : (width ≤b LeanRV64D.Functions.xlen_bytes) = true)
    {data : BitVec (8 * width)}
    (hread : (vmem_read (.Regidx rs1) (sign_extend (m := 64) imm) width (.Load .Data) false false false).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok (.Ok data) (setSailReg σ .nextPC (u.pc + len))) :
    ExecEquiv (execute_LOAD imm (.Regidx rs1) (.Regidx rd) is_unsigned width)
      (.ok ((u.setX rd (extend_value is_unsigned data)).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw_run, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (extend_value is_unsigned data)
  have hact : (execute_LOAD imm (.Regidx rs1) (.Regidx rd) is_unsigned width).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
    unfold execute_LOAD
    simp only [LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, hw, ↓reduceIte, pure_bind]
    rw [sailM_bind_run _ _ _ hread]
    dsimp only
    rw [sailM_bind_run _ _ _ hw_run]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simpa [State.next, setX_pc_eq] using hres

private theorem execEquiv_store_aux {u u' : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (imm : BitVec 12) (rs1 rs2 : Reg) (width : Nat)
    (hw : (width ≤b LeanRV64D.Functions.xlen_bytes) = true)
    {data : BitVec (8 * width)}
    (hdata : BitVec.setWidth (8 * width)
      (Sail.BitVec.extractLsb (u.getX rs2) ((width *i 8) -i 1) 0) = data)
    (hwrite : ∃ σ2,
      (vmem_write (.Regidx rs1) (sign_extend (m := 64) imm) width data (.Store .Data) false false false).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Ok true) σ2 ∧
      StateRel u' σ2 ∧
      σ2.regs.get? .nextPC = (setSailReg σ .nextPC (u.pc + len)).regs.get? .nextPC)
    (hpc : u'.pc = u.pc) :
    ExecEquiv (execute_STORE imm (.Regidx rs2) (.Regidx rs1) width)
      (.ok (u'.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hwr, hrel2, hnpc2⟩ := hwrite
  have hact : (execute_STORE imm (.Regidx rs2) (.Regidx rs1) width).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
    unfold execute_STORE
    simp only [LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, hw, ↓reduceIte, pure_bind]
    rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
    rw [hdata]
    rw [sailM_bind_run _ _ _ hwr]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simpa [State.next, hpc] using hres

theorem exec_op_add_via_NTL_NTL_P1_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_NTL ntl_type.NTL_P1)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 2)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_op_add_via_NTL_NTL_PALL_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_NTL ntl_type.NTL_PALL)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 3)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_op_add_via_NTL_NTL_S1_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_NTL ntl_type.NTL_S1)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 4)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_op_add_via_NTL_NTL_ALL_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_NTL ntl_type.NTL_ALL)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 5)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_op_add_via_C_NTL_NTL_P1_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_C_NTL ntl_type.NTL_P1)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 2)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_C_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_op_add_via_C_NTL_NTL_PALL_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_C_NTL ntl_type.NTL_PALL)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 3)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_C_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_op_add_via_C_NTL_NTL_S1_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_C_NTL ntl_type.NTL_S1)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 4)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_C_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_op_add_via_C_NTL_NTL_ALL_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_C_NTL ntl_type.NTL_ALL)) (exec (Instr.op ROp.add (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.ofNat 5 5)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_C_NTL] using execEquiv_pure_retire hrel hlen

theorem exec_fence_via_PAUSE_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_PAUSE Unit.unit)) (exec (Instr.fence) len u) len u σ := by
  exact execEquiv_pause hrel hlen

theorem exec_opImm_ori_via_ZICBOP_equiv (u : State) (hres : ReservationAxioms u) (cbop : cbop_zicbop) (rs1 : Reg) (imm : BitVec 12) (off : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZICBOP cbop (regidx.Regidx rs1) off) (exec (Instr.opImm IOp.ori (BitVec.ofNat 5 0) rs1 imm) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero] using execEquiv_zicbop hrel hlen cbop rs1 off

theorem exec_lui_equiv (rd : Reg) (imm : BitVec 20) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_UTYPE imm (regidx.Regidx rd) uop.LUI) (exec (Instr.lui rd imm) len u) len u σ := by
  rw [_root_.utype_lui_eq]
  simpa [exec, pure, Except.pure, RV64.utype_lui_eq] using
    execEquiv_of_skeleton_utype_lui hrel hlen imm rd (fun imm' pc => SailRV64.utype imm' pc uop.LUI)

theorem exec_auipc_equiv (rd : Reg) (imm : BitVec 20) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_UTYPE imm (regidx.Regidx rd) uop.AUIPC) (exec (Instr.auipc rd imm) len u) len u σ := by
  rw [_root_.utype_auipc_eq]
  simpa [exec, pure, Except.pure, RV64.utype_auipc_eq] using
    execEquiv_of_skeleton_utype_auipc hrel hlen imm rd (fun imm' pc => SailRV64.utype imm' pc uop.AUIPC)

theorem exec_jal_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (off : BitVec 21) (hoff : Eq (BitVec.extractLsb' 0 1 off) (BitVec.ofNat 1 0)) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_JAL off (regidx.Regidx rd)) (exec (Instr.jal rd off) len u) len u σ := by
  rw [execute_JAL_eq]
  simpa [exec, pure, Except.pure, jal_target_eq] using execEquiv_of_skeleton_jal hrel off hoff rd

theorem exec_jalr_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_JALR imm (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.jalr rd rs1 imm) len u) len u σ := by
  rw [execute_JALR_eq]
  simpa [exec, pure, Except.pure, sign_extend, Sail.BitVec.signExtend] using execEquiv_of_skeleton_jalr hrel imm rs1 rd

theorem exec_branch_beq_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (off : BitVec 13) (hoff : Eq (BitVec.extractLsb' 0 1 off) (BitVec.ofNat 1 0)) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_BTYPE off (regidx.Regidx rs2) (regidx.Regidx rs1) bop.BEQ) (exec (Instr.branch BrOp.beq rs1 rs2 off) len u) len u σ := by
  rw [show bop.BEQ = toSailBop BrOp.beq from rfl, execute_BTYPE_eq, exec_branch_eq]
  exact execEquiv_of_skeleton_branch hrel hlen off hoff rs2 rs1 (evalBranch BrOp.beq)

theorem exec_branch_bne_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (off : BitVec 13) (hoff : Eq (BitVec.extractLsb' 0 1 off) (BitVec.ofNat 1 0)) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_BTYPE off (regidx.Regidx rs2) (regidx.Regidx rs1) bop.BNE) (exec (Instr.branch BrOp.bne rs1 rs2 off) len u) len u σ := by
  rw [show bop.BNE = toSailBop BrOp.bne from rfl, execute_BTYPE_eq, exec_branch_eq]
  exact execEquiv_of_skeleton_branch hrel hlen off hoff rs2 rs1 (evalBranch BrOp.bne)

theorem exec_branch_blt_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (off : BitVec 13) (hoff : Eq (BitVec.extractLsb' 0 1 off) (BitVec.ofNat 1 0)) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_BTYPE off (regidx.Regidx rs2) (regidx.Regidx rs1) bop.BLT) (exec (Instr.branch BrOp.blt rs1 rs2 off) len u) len u σ := by
  rw [show bop.BLT = toSailBop BrOp.blt from rfl, execute_BTYPE_eq, exec_branch_eq]
  exact execEquiv_of_skeleton_branch hrel hlen off hoff rs2 rs1 (evalBranch BrOp.blt)

theorem exec_branch_bge_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (off : BitVec 13) (hoff : Eq (BitVec.extractLsb' 0 1 off) (BitVec.ofNat 1 0)) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_BTYPE off (regidx.Regidx rs2) (regidx.Regidx rs1) bop.BGE) (exec (Instr.branch BrOp.bge rs1 rs2 off) len u) len u σ := by
  rw [show bop.BGE = toSailBop BrOp.bge from rfl, execute_BTYPE_eq, exec_branch_eq]
  exact execEquiv_of_skeleton_branch hrel hlen off hoff rs2 rs1 (evalBranch BrOp.bge)

theorem exec_branch_bltu_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (off : BitVec 13) (hoff : Eq (BitVec.extractLsb' 0 1 off) (BitVec.ofNat 1 0)) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_BTYPE off (regidx.Regidx rs2) (regidx.Regidx rs1) bop.BLTU) (exec (Instr.branch BrOp.bltu rs1 rs2 off) len u) len u σ := by
  rw [show bop.BLTU = toSailBop BrOp.bltu from rfl, execute_BTYPE_eq, exec_branch_eq]
  exact execEquiv_of_skeleton_branch hrel hlen off hoff rs2 rs1 (evalBranch BrOp.bltu)

theorem exec_branch_bgeu_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (off : BitVec 13) (hoff : Eq (BitVec.extractLsb' 0 1 off) (BitVec.ofNat 1 0)) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_BTYPE off (regidx.Regidx rs2) (regidx.Regidx rs1) bop.BGEU) (exec (Instr.branch BrOp.bgeu rs1 rs2 off) len u) len u σ := by
  rw [show bop.BGEU = toSailBop BrOp.bgeu from rfl, execute_BTYPE_eq, exec_branch_eq]
  exact execEquiv_of_skeleton_branch hrel hlen off hoff rs2 rs1 (evalBranch BrOp.bgeu)

theorem exec_opImm_addi_equiv (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ITYPE imm (regidx.Regidx rs1) (regidx.Regidx rd) iop.ADDI) (exec (Instr.opImm IOp.addi rd rs1 imm) len u) len u σ := by
  rw [_root_.itype_addi_eq]
  simpa [exec, pure, Except.pure, evalOpImm, RV64.itype_addi_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val1 => SailRV64.itype imm val1 iop.ADDI)

theorem exec_opImm_slti_equiv (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ITYPE imm (regidx.Regidx rs1) (regidx.Regidx rd) iop.SLTI) (exec (Instr.opImm IOp.slti rd rs1 imm) len u) len u σ := by
  rw [_root_.itype_slti_eq]
  simpa [exec, pure, Except.pure, evalOpImm, RV64.itype_slti_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val1 => SailRV64.itype imm val1 iop.SLTI)

theorem exec_opImm_sltiu_equiv (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ITYPE imm (regidx.Regidx rs1) (regidx.Regidx rd) iop.SLTIU) (exec (Instr.opImm IOp.sltiu rd rs1 imm) len u) len u σ := by
  rw [_root_.itype_sltiu_eq]
  simpa [exec, pure, Except.pure, evalOpImm, RV64.itype_sltiu_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val1 => SailRV64.itype imm val1 iop.SLTIU)

theorem exec_opImm_xori_equiv (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ITYPE imm (regidx.Regidx rs1) (regidx.Regidx rd) iop.XORI) (exec (Instr.opImm IOp.xori rd rs1 imm) len u) len u σ := by
  rw [_root_.itype_xori_eq]
  simpa [exec, pure, Except.pure, evalOpImm, RV64.itype_xori_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val1 => SailRV64.itype imm val1 iop.XORI)

theorem exec_opImm_ori_equiv (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ITYPE imm (regidx.Regidx rs1) (regidx.Regidx rd) iop.ORI) (exec (Instr.opImm IOp.ori rd rs1 imm) len u) len u σ := by
  rw [_root_.itype_ori_eq]
  simpa [exec, pure, Except.pure, evalOpImm, RV64.itype_ori_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val1 => SailRV64.itype imm val1 iop.ORI)

theorem exec_opImm_andi_equiv (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ITYPE imm (regidx.Regidx rs1) (regidx.Regidx rd) iop.ANDI) (exec (Instr.opImm IOp.andi rd rs1 imm) len u) len u σ := by
  rw [_root_.itype_andi_eq]
  simpa [exec, pure, Except.pure, evalOpImm, RV64.itype_andi_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val1 => SailRV64.itype imm val1 iop.ANDI)

theorem exec_shiftImm_slli_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_SHIFTIOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) sop.SLLI) (exec (Instr.shiftImm ShOp.slli rd rs1 shamt) len u) len u σ := by
  rw [_root_.shiftiop_slli_eq]
  simpa [exec, pure, Except.pure, evalShift, RV64.shiftiop_slli_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val => SailRV64.shiftiop shamt sop.SLLI val)

theorem exec_shiftImm_srli_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_SHIFTIOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) sop.SRLI) (exec (Instr.shiftImm ShOp.srli rd rs1 shamt) len u) len u σ := by
  rw [_root_.shiftiop_srli_eq]
  simpa [exec, pure, Except.pure, evalShift, RV64.shiftiop_srli_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val => SailRV64.shiftiop shamt sop.SRLI val)

theorem exec_shiftImm_srai_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_SHIFTIOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) sop.SRAI) (exec (Instr.shiftImm ShOp.srai rd rs1 shamt) len u) len u σ := by
  rw [_root_.shiftiop_srai_eq]
  simpa [exec, pure, Except.pure, evalShift, RV64.shiftiop_srai_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val => SailRV64.shiftiop shamt sop.SRAI val)

theorem exec_op_add_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.ADD) (exec (Instr.op ROp.add rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_add_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_add_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.ADD val2 val1)

theorem exec_op_sub_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.SUB) (exec (Instr.op ROp.sub rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_sub_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_sub_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SUB val2 val1)

theorem exec_op_sll_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.SLL) (exec (Instr.op ROp.sll rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_sll_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_sll_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SLL val2 val1)

theorem exec_op_slt_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.SLT) (exec (Instr.op ROp.slt rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_slt_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_slt_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SLT val2 val1)

theorem exec_op_sltu_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.SLTU) (exec (Instr.op ROp.sltu rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_sltu_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_sltu_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SLTU val2 val1)

theorem exec_op_xor_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.XOR) (exec (Instr.op ROp.xor rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_xor_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_xor_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.XOR val2 val1)

theorem exec_op_srl_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.SRL) (exec (Instr.op ROp.srl rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_srl_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_srl_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SRL val2 val1)

theorem exec_op_sra_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.SRA) (exec (Instr.op ROp.sra rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_sra_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_sra_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SRA val2 val1)

theorem exec_op_or_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.OR) (exec (Instr.op ROp.or rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_or_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_or_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.OR val2 val1)

theorem exec_op_and_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) rop.AND) (exec (Instr.op ROp.and rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtype_and_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtype_and_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.AND val2 val1)

theorem exec_load_lb_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 1) :
    ExecEquiv (execute_LOAD imm (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false 1) (exec (Instr.load LdOp.lb rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_1_run hrel1 rs1 (sign_extend (m := 64) imm) hmem
  simpa [exec, pure, Except.pure, loadValue_lb_eq, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_load_aux hrel hlen imm rs1 rd false 1 rfl hread

theorem exec_load_lbu_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 1) :
    ExecEquiv (execute_LOAD imm (regidx.Regidx rs1) (regidx.Regidx rd) Bool.true 1) (exec (Instr.load LdOp.lbu rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_1_run hrel1 rs1 (sign_extend (m := 64) imm) hmem
  simpa [exec, pure, Except.pure, loadValue_lbu_eq, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_load_aux hrel hlen imm rs1 rd true 1 rfl hread

theorem exec_load_lh_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 2) :
    ExecEquiv (execute_LOAD imm (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false 2) (exec (Instr.load LdOp.lh rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_2_run hrel1 rs1 (sign_extend (m := 64) imm) hmem
  simpa [exec, pure, Except.pure, loadValue_lh_eq, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_load_aux hrel hlen imm rs1 rd false 2 rfl hread

theorem exec_load_lhu_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 2) :
    ExecEquiv (execute_LOAD imm (regidx.Regidx rs1) (regidx.Regidx rd) Bool.true 2) (exec (Instr.load LdOp.lhu rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_2_run hrel1 rs1 (sign_extend (m := 64) imm) hmem
  simpa [exec, pure, Except.pure, loadValue_lhu_eq, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_load_aux hrel hlen imm rs1 rd true 2 rfl hread

theorem exec_load_lw_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 4) :
    ExecEquiv (execute_LOAD imm (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false 4) (exec (Instr.load LdOp.lw rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_4_run hrel1 rs1 (sign_extend (m := 64) imm) hmem
  simpa [exec, pure, Except.pure, loadValue_lw_eq, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_load_aux hrel hlen imm rs1 rd false 4 rfl hread

theorem exec_load_lwu_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 4) :
    ExecEquiv (execute_LOAD imm (regidx.Regidx rs1) (regidx.Regidx rd) Bool.true 4) (exec (Instr.load LdOp.lwu rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_4_run hrel1 rs1 (sign_extend (m := 64) imm) hmem
  simpa [exec, pure, Except.pure, loadValue_lwu_eq, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_load_aux hrel hlen imm rs1 rd true 4 rfl hread

theorem exec_load_ld_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 8) :
    ExecEquiv (execute_LOAD imm (regidx.Regidx rs1) (regidx.Regidx rd) Bool.false 8) (exec (Instr.load LdOp.ld rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_8_run hrel1 rs1 (sign_extend (m := 64) imm) hmem
  simpa [exec, pure, Except.pure, loadValue_ld_eq, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_load_aux hrel hlen imm rs1 rd false 8 rfl hread

theorem exec_store_sb_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 1) :
    ExecEquiv (execute_STORE imm (regidx.Regidx rs2) (regidx.Regidx rs1) 1) (exec (Instr.store StOp.sb rs1 rs2 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hwrite := vmem_write_data_1_run hrel1 rs1 (sign_extend (m := 64) imm) hmem ((u.getX rs2).extractLsb' 0 8)
  have hdata : BitVec.setWidth (8 * 1) (Sail.BitVec.extractLsb (u.getX rs2) ((1 *i 8) -i 1) 0) =
      (u.getX rs2).extractLsb' 0 8 := by
    simpa using store_extract_8_eq (u.getX rs2)
  simpa [exec, pure, Except.pure, storeValue, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_store_aux hrel hlen imm rs1 rs2 1 rfl hdata hwrite (by simp [State.write8])

theorem exec_store_sh_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 2) :
    ExecEquiv (execute_STORE imm (regidx.Regidx rs2) (regidx.Regidx rs1) 2) (exec (Instr.store StOp.sh rs1 rs2 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hwrite := vmem_write_data_2_run hrel1 rs1 (sign_extend (m := 64) imm) hmem ((u.getX rs2).extractLsb' 0 16)
  have hdata : BitVec.setWidth (8 * 2) (Sail.BitVec.extractLsb (u.getX rs2) ((2 *i 8) -i 1) 0) =
      (u.getX rs2).extractLsb' 0 16 := by
    simpa using store_extract_16_eq (u.getX rs2)
  simpa [exec, pure, Except.pure, storeValue, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_store_aux hrel hlen imm rs1 rs2 2 rfl hdata hwrite (by simp [State.write16, State.write8])

theorem exec_store_sw_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 4) :
    ExecEquiv (execute_STORE imm (regidx.Regidx rs2) (regidx.Regidx rs1) 4) (exec (Instr.store StOp.sw rs1 rs2 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hwrite := vmem_write_data_4_run hrel1 rs1 (sign_extend (m := 64) imm) hmem ((u.getX rs2).extractLsb' 0 32)
  have hdata : BitVec.setWidth (8 * 4) (Sail.BitVec.extractLsb (u.getX rs2) ((4 *i 8) -i 1) 0) =
      (u.getX rs2).extractLsb' 0 32 := by
    simpa using store_extract_32_eq (u.getX rs2)
  simpa [exec, pure, Except.pure, storeValue, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_store_aux hrel hlen imm rs1 rs2 4 rfl hdata hwrite (by simp [State.write32, State.write16, State.write8])

theorem exec_store_sd_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 8) :
    ExecEquiv (execute_STORE imm (regidx.Regidx rs2) (regidx.Regidx rs1) 8) (exec (Instr.store StOp.sd rs1 rs2 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hwrite := vmem_write_data_8_run hrel1 rs1 (sign_extend (m := 64) imm) hmem (u.getX rs2)
  have hdata : BitVec.setWidth (8 * 8) (Sail.BitVec.extractLsb (u.getX rs2) ((8 *i 8) -i 1) 0) =
      u.getX rs2 := by
    simpa using store_extract_64_eq (u.getX rs2)
  simpa [exec, pure, Except.pure, storeValue, sign_extend, Sail.BitVec.signExtend] using
    execEquiv_store_aux hrel hlen imm rs1 rs2 8 rfl hdata hwrite (by simp [State.write64, State.write32, State.write16, State.write8])

theorem exec_opImm_addiw_equiv (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ADDIW imm (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.opImm IOp.addiw rd rs1 imm) len u) len u σ := by
  rw [_root_.addiw_eq]
  simpa [exec, pure, Except.pure, evalOpImm, RV64.addiw_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (SailRV64.addiw imm)

theorem exec_op_addw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPEW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) ropw.ADDW) (exec (Instr.op ROp.addw rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtypew_add_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtypew_addw_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.ADDW val2 val1)

theorem exec_op_subw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPEW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) ropw.SUBW) (exec (Instr.op ROp.subw rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtypew_sub_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtypew_subw_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SUBW val2 val1)

theorem exec_op_sllw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPEW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) ropw.SLLW) (exec (Instr.op ROp.sllw rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtypew_sllw_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtypew_sllw_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SLLW val2 val1)

theorem exec_op_srlw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPEW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) ropw.SRLW) (exec (Instr.op ROp.srlw rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtypew_srlw_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtypew_srlw_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SRLW val2 val1)

theorem exec_op_sraw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RTYPEW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) ropw.SRAW) (exec (Instr.op ROp.sraw rd rs1 rs2) len u) len u σ := by
  rw [_root_.rtypew_sraw_eq]
  simpa [exec, pure, Except.pure, evalOp, RV64.rtypew_sraw_eq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SRAW val2 val1)

theorem exec_shiftImmW_slliw_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 5) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_SHIFTIWOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) sopw.SLLIW) (exec (Instr.shiftImmW ShWOp.slliw rd rs1 shamt) len u) len u σ := by
  rw [_root_.shiftiwop_slliw_eq]
  simpa [exec, pure, Except.pure, evalShiftW, RV64.shiftiwop_slliw_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val => SailRV64.shiftiwop shamt sopw.SLLIW val)

theorem exec_shiftImmW_srliw_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 5) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_SHIFTIWOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) sopw.SRLIW) (exec (Instr.shiftImmW ShWOp.srliw rd rs1 shamt) len u) len u σ := by
  rw [_root_.shiftiwop_srliw_eq]
  simpa [exec, pure, Except.pure, evalShiftW, RV64.shiftiwop_srliw_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val => SailRV64.shiftiwop shamt sopw.SRLIW val)

theorem exec_shiftImmW_sraiw_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 5) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_SHIFTIWOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) sopw.SRAIW) (exec (Instr.shiftImmW ShWOp.sraiw rd rs1 shamt) len u) len u σ := by
  rw [_root_.shiftiwop_sraiw_eq]
  simpa [exec, pure, Except.pure, evalShiftW, RV64.shiftiwop_sraiw_eq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val => SailRV64.shiftiwop shamt sopw.SRAIW val)

theorem exec_fence_via_FENCE_TSO_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_FENCE_TSO Unit.unit) (exec (Instr.fence) len u) len u σ := by
  exact execEquiv_fence_tso hrel hlen

theorem exec_fence_equiv (fm : BitVec 4) (pred : BitVec 4) (succ : BitVec 4) (rs : Reg) (rd : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_FENCE fm pred succ (regidx.Regidx rs) (regidx.Regidx rd)) (exec (Instr.fence) len u) len u σ := by
  exact execEquiv_fence hrel hlen fm pred succ (.Regidx rs) (.Regidx rd)

theorem exec_ecall_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ECALL Unit.unit) (exec (Instr.ecall) len u) len u σ := by
  exact execEquiv_ecall hrel

theorem exec_ebreak_equiv (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_EBREAK Unit.unit) (exec (Instr.ebreak) len u) len u σ := by
  exact execEquiv_ebreak hrel

theorem exec_opImm_addi_via_C_NOP_equiv (imm : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_C_NOP imm)) (exec (Instr.opImm IOp.addi (BitVec.ofNat 5 0) (BitVec.ofNat 5 0) (BitVec.signExtend 12 imm)) len u) len u σ := by
  simpa [exec, pure, Except.pure, setX_zero, execute_C_NOP] using execEquiv_pure_retire hrel hlen

theorem exec_fencei_equiv (imm : BitVec 12) (rs : Reg) (rd : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_FENCEI imm (regidx.Regidx rs) (regidx.Regidx rd)) (exec (Instr.fencei) len u) len u σ := by
  exact execEquiv_fencei hrel hlen imm (.Regidx rs) (.Regidx rd)

end RV64.User.SailEquiv
