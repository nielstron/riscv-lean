import RISCV.User.SailEquiv.Spec
import RISCV.User.SailEquiv.StateHelpers
import RISCV.SailToRV64
import RISCV.SailPureToInstructions

/-!
# Sail ↔ User Execution Equivalence Proofs: B & Zicond Extensions (Zba, Zbb, Zbs, Zbkb, Zicond)

Per-instruction execution equivalence proofs verified against `Generated/CheckStatements.lean`.
-/

set_option linter.unusedVariables false

namespace RV64.User.SailEquiv

open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

private theorem bv_shiftLeft_intCast {w : Nat} (x : BitVec w) (m : Nat) :
    x <<< (↑m : Int) = x <<< m := rfl

private theorem zbb_rori6_eq (shamt : BitVec 6) (rs1_val : BitVec 64) :
    SailRV64.zbb_rori shamt rs1_val = RV64.rori shamt rs1_val := by
  have hlt : shamt.toNat < 64 := shamt.isLt
  simp only [SailRV64.zbb_rori, LeanRV64D.Functions.rotate_bits_right, LeanRV64D.Functions.rotater,
    Sail.BitVec.toNatInt, LeanRV64D.Functions.log2_xlen, Int.cast_ofNat_Int,
    Int.reduceSub, Int.reduceToNat, Nat.sub_zero, Nat.reduceAdd, Sail.BitVec.extractLsb,
    BitVec.extractLsb_toNat, Nat.reducePow, Nat.shiftRight_zero,
    Int.ofNat_eq_natCast, Int.natCast_emod,
    RV64.rori, BitVec.ushiftRight_eq', BitVec.ofNat_eq_ofNat, BitVec.shiftLeft_eq',
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reduceMod]
  rw [show (↑shamt.toNat % (64 : Int)).toNat = shamt.toNat from by omega,
      show ((64 : Int) - (↑shamt.toNat : Int)) = ((64 - shamt.toNat : Nat) : Int) from by omega,
      bv_shiftLeft_intCast]
  by_cases hzero : shamt.toNat = 0
  · have h64 : rs1_val <<< (64 : Nat) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hzero]
    simp [h64]
  · congr 2 <;> omega

private theorem zexth_eq_packw_zero (v : BitVec 64) :
    RV64.zexth v = RV64.packw 0#64 v := by
  simp only [RV64.zexth, RV64.packw]
  bv_decide

private theorem exec_binary_of_eq {act : SailM ExecutionResult} {op : ROp}
    {rd rs1 rs2 : Reg} {len : BitVec 64} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (f : BitVec 64 → BitVec 64 → BitVec 64)
    (hsk : act = skeleton_binary (.Regidx rs2) (.Regidx rs1) (.Regidx rd) f)
    (heq : ∀ v1 v2, f v1 v2 = evalOp op v1 v2) :
    ExecEquiv act (exec (Instr.op op rd rs1 rs2) len u) len u σ := by
  rw [hsk]
  simpa [exec, pure, Except.pure, heq] using
    execEquiv_of_skeleton_binary hrel hlen rs2 rs1 rd f

private theorem exec_unary_of_eq {act : SailM ExecutionResult} {op : UOp}
    {rd rs1 : Reg} {len : BitVec 64} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (f : BitVec 64 → BitVec 64)
    (hsk : act = skeleton_unary (.Regidx rs1) (.Regidx rd) f)
    (heq : ∀ v1, f v1 = evalUnary op v1) :
    ExecEquiv act (exec (Instr.unary op rd rs1) len u) len u σ := by
  rw [hsk]
  simpa [exec, pure, Except.pure, heq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd f

private theorem exec_shiftImm_of_eq {act : SailM ExecutionResult} {op : ShOp}
    {rd rs1 : Reg} {shamt : BitVec 6} {len : BitVec 64} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (f : BitVec 64 → BitVec 64)
    (hsk : act = skeleton_unary (.Regidx rs1) (.Regidx rd) f)
    (heq : ∀ v1, f v1 = evalShift op shamt v1) :
    ExecEquiv act (exec (Instr.shiftImm op rd rs1 shamt) len u) len u σ := by
  rw [hsk]
  simpa [exec, pure, Except.pure, heq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd f

private theorem exec_shiftImmW_of_eq {act : SailM ExecutionResult} {op : ShWOp}
    {rd rs1 : Reg} {shamt : BitVec 5} {len : BitVec 64} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (f : BitVec 64 → BitVec 64)
    (hsk : act = skeleton_unary (.Regidx rs1) (.Regidx rd) f)
    (heq : ∀ v1, f v1 = evalShiftW op shamt v1) :
    ExecEquiv act (exec (Instr.shiftImmW op rd rs1 shamt) len u) len u σ := by
  rw [hsk]
  simpa [exec, pure, Except.pure, heq] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd f

private theorem execEquiv_of_run_eq {act1 act2 : SailM ExecutionResult} {res : Result}
    {len : BitVec 64} {u : State} {σ : SailState} (hrel : StateRel u σ)
    (hrun : act1.run (setSailReg σ .nextPC (u.pc + len)) = act2.run (setSailReg σ .nextPC (u.pc + len)))
    (h : ExecEquiv act2 res len u σ) :
    ExecEquiv act1 res len u σ := by
  unfold ExecEquiv ExecOutcomeRel sailExec at h ⊢
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC σ hrel.pc_eq)] at h ⊢
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .nextPC (u.pc + len) σ)] at h ⊢
  simp only [EStateM.run, bind, EStateM.bind] at hrun h ⊢
  rw [hrun]
  exact h

private theorem exec_zicond_of_eq {zop : zicondop} {op : ROp}
    {rd rs1 rs2 : Reg} {len : BitVec 64} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (heq : ∀ v1 v2, SailRV64.zicond_rtype v2 v1 zop = evalOp op v1 v2) :
    ExecEquiv (execute_ZICOND_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) zop)
      (exec (Instr.op op rd rs1 rs2) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hr1 : (rX_bits (.Regidx rs1)).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok (rX_pure (setSailReg σ .nextPC (u.pc + len)) (.Regidx rs1)) (setSailReg σ .nextPC (u.pc + len)) := by
    have h1 := hrel1.xreg_eq rs1
    unfold rX_pure
    rw [h1]
  have hrun := zicond_rtype_eq (op := zop) (.Regidx rs2) (.Regidx rs1) (.Regidx rd)
    (setSailReg σ .nextPC (u.pc + len)) hr1
  exact execEquiv_of_run_eq hrel hrun (exec_binary_of_eq hrel hlen _ rfl heq)

theorem exec_shiftImm_slliuw_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_SLLIUW shamt (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.shiftImm ShOp.slliuw rd rs1 shamt) len u) len u σ :=
  exec_shiftImm_of_eq hrel hlen _ (zba_slliuw_eq _ _ _) (fun v1 => RV64.zba_rtypew_slliuw v1 shamt)

theorem exec_op_adduw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBA_RTYPEUW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) (BitVec.ofNat 2 0)) (exec (Instr.op ROp.adduw rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zba_rtypeuw_eq _ _ _ _) (fun v1 v2 => RV64.zba_rtypeuw_adduw v2 v1)

theorem exec_op_sh1adduw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBA_RTYPEUW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) (BitVec.ofNat 2 1)) (exec (Instr.op ROp.sh1adduw rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zba_rtypeuw_eq _ _ _ _) (fun v1 v2 => RV64.zba_rtypeuw_sh1adduw v2 v1)

theorem exec_op_sh2adduw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBA_RTYPEUW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) (BitVec.ofNat 2 2)) (exec (Instr.op ROp.sh2adduw rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zba_rtypeuw_eq _ _ _ _) (fun v1 v2 => RV64.zba_rtypeuw_sh2adduw v2 v1)

theorem exec_op_sh3adduw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBA_RTYPEUW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) (BitVec.ofNat 2 3)) (exec (Instr.op ROp.sh3adduw rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zba_rtypeuw_eq _ _ _ _) (fun v1 v2 => RV64.zba_rtypeuw_sh3adduw v2 v1)

theorem exec_op_sh1add_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBA_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) (BitVec.ofNat 2 1)) (exec (Instr.op ROp.sh1add rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zba_rtype_eq _ _ _ _) (fun v1 v2 => RV64.zba_rtypeuw_sh1add v2 v1)

theorem exec_op_sh2add_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBA_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) (BitVec.ofNat 2 2)) (exec (Instr.op ROp.sh2add rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zba_rtype_eq _ _ _ _) (fun v1 v2 => RV64.zba_rtype_sh2add v2 v1)

theorem exec_op_sh3add_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBA_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) (BitVec.ofNat 2 3)) (exec (Instr.op ROp.sh3add rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zba_rtype_eq _ _ _ _) (fun v1 v2 => RV64.zba_rtype_sh3add v2 v1)

theorem exec_shiftImmW_roriw_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 5) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RORIW shamt (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.shiftImmW ShWOp.roriw rd rs1 shamt) len u) len u σ :=
  exec_shiftImmW_of_eq hrel hlen _ (_root_.zbb_roriw_eq _ _ _) (fun v1 => RV64.zbb_roriw_eq shamt v1)

theorem exec_shiftImm_rori_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_RORI shamt (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.shiftImm ShOp.rori rd rs1 shamt) len u) len u σ :=
  exec_shiftImm_of_eq hrel hlen _ (_root_.zbb_rori_eq _ _ _) (fun v1 => zbb_rori6_eq shamt v1)

theorem exec_op_rolw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPEW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) bropw_zbb.ROLW) (exec (Instr.op ROp.rolw rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtypew_eq _ _ _) (fun v1 v2 => RV64.zbb_rtypew_rolw_eq v1 v2)

theorem exec_op_rorw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPEW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) bropw_zbb.RORW) (exec (Instr.op ROp.rorw rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtypew_eq _ _ _) (fun v1 v2 => RV64.zbb_rtypew_rorw_eq v1 v2)

theorem exec_op_andn_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.ANDN) (exec (Instr.op ROp.andn rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_andn_eq v1 v2)

theorem exec_op_orn_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.ORN) (exec (Instr.op ROp.orn rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_orn_eq v1 v2)

theorem exec_op_xnor_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.XNOR) (exec (Instr.op ROp.xnor rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_xorn_eq v1 v2)

theorem exec_op_max_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.MAX) (exec (Instr.op ROp.max rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_max_eq v1 v2)

theorem exec_op_maxu_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.MAXU) (exec (Instr.op ROp.maxu rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_maxu_eq v1 v2)

theorem exec_op_min_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.MIN) (exec (Instr.op ROp.min rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_min_eq v1 v2)

theorem exec_op_minu_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.MINU) (exec (Instr.op ROp.minu rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_minu_eq v1 v2)

theorem exec_op_rol_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.ROL) (exec (Instr.op ROp.rol rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_rol_eq v1 v2)

theorem exec_op_ror_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbb.ROR) (exec (Instr.op ROp.ror rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbb_rtype_ror_eq v1 v2)

theorem exec_unary_sextb_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_EXTOP (regidx.Regidx rs1) (regidx.Regidx rd) extop_zbb.SEXTB) (exec (Instr.unary UOp.sextb rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (zbb_extop_eq _ _) RV64.zbb_extop_sextb_eq

theorem exec_unary_sexth_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_EXTOP (regidx.Regidx rs1) (regidx.Regidx rd) extop_zbb.SEXTH) (exec (Instr.unary UOp.sexth rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (zbb_extop_eq _ _) RV64.zbb_extop_sexth_eq

theorem exec_op_packw_via_ZBB_EXTOP_ZEXTH_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBB_EXTOP (regidx.Regidx rs1) (regidx.Regidx rd) extop_zbb.ZEXTH) (exec (Instr.op ROp.packw rd rs1 (BitVec.ofNat 5 0)) len u) len u σ := by
  rw [zbb_extop_eq]
  have hget0 : u.getX (BitVec.ofNat 5 0) = 0#64 := rfl
  simpa [exec, evalOp, pure, Except.pure, hget0, RV64.zbb_extop_zexth_eq, zexth_eq_packw_zero] using
    execEquiv_of_skeleton_unary hrel hlen rs1 rd (fun val1 => SailRV64.zbb_extop val1 extop_zbb.ZEXTH)

theorem exec_unary_rev8_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_REV8 (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.rev8 rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_rev8_eq _ _) RV64.zbb_rev8_eq

theorem exec_unary_orcb_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ORCB (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.orcb rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_orcb_eq _ _) RV64.zbb_orcb_eq

theorem exec_unary_cpop_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CPOP (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.cpop rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_cpop_eq _ _) RV64.zbb_cpop_eq

theorem exec_unary_cpopw_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CPOPW (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.cpopw rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_cpopw_eq _ _) RV64.zbb_cpopw_eq

theorem exec_unary_clz_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CLZ (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.clz rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_clz_eq _ _) RV64.zbb_clz_eq

theorem exec_unary_clzw_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CLZW (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.clzw rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_clzw_eq _ _) RV64.zbb_clzw_eq

theorem exec_unary_ctz_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CTZ (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.ctz rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_ctz_eq _ _) RV64.zbb_ctz_eq

theorem exec_unary_ctzw_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CTZW (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.ctzw rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbb_ctzw_eq _ _) RV64.zbb_ctzw_eq

theorem exec_shiftImm_bclri_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_IOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) biop_zbs.BCLRI) (exec (Instr.shiftImm ShOp.bclri rd rs1 shamt) len u) len u σ :=
  exec_shiftImm_of_eq hrel hlen _ (zbs_iop_eq _ _ _) (fun v1 => RV64.zbs_iop_bclri_eq shamt v1)

theorem exec_shiftImm_bexti_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_IOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) biop_zbs.BEXTI) (exec (Instr.shiftImm ShOp.bexti rd rs1 shamt) len u) len u σ :=
  exec_shiftImm_of_eq hrel hlen _ (zbs_iop_eq _ _ _) (fun v1 => RV64.zbs_iop_bexti_eq shamt v1)

theorem exec_shiftImm_binvi_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_IOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) biop_zbs.BINVI) (exec (Instr.shiftImm ShOp.binvi rd rs1 shamt) len u) len u σ :=
  exec_shiftImm_of_eq hrel hlen _ (zbs_iop_eq _ _ _) (fun v1 => RV64.zbs_iop_binvi_eq shamt v1)

theorem exec_shiftImm_bseti_equiv (rd : Reg) (rs1 : Reg) (shamt : BitVec 6) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_IOP shamt (regidx.Regidx rs1) (regidx.Regidx rd) biop_zbs.BSETI) (exec (Instr.shiftImm ShOp.bseti rd rs1 shamt) len u) len u σ :=
  exec_shiftImm_of_eq hrel hlen _ (zbs_iop_eq _ _ _) (fun v1 => RV64.zbs_iop_bseti_eq shamt v1)

theorem exec_op_bclr_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbs.BCLR) (exec (Instr.op ROp.bclr rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbs_rtype_eq _ _ _) (fun v1 v2 => RV64.zbs_bclr_eq v1 v2)

theorem exec_op_bext_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbs.BEXT) (exec (Instr.op ROp.bext rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbs_rtype_eq _ _ _) (fun v1 v2 => RV64.zbs_bext_eq v1 v2)

theorem exec_op_binv_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbs.BINV) (exec (Instr.op ROp.binv rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbs_rtype_eq _ _ _) (fun v1 v2 => RV64.zbs_binv_eq v1 v2)

theorem exec_op_bset_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBS_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbs.BSET) (exec (Instr.op ROp.bset rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbs_rtype_eq _ _ _) (fun v1 v2 => RV64.zbs_bset_eq v1 v2)

theorem exec_op_pack_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBKB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbkb.PACK) (exec (Instr.op ROp.pack rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbkb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbkb_rtype_pack_eq v1 v2)

theorem exec_op_packh_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBKB_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) brop_zbkb.PACKH) (exec (Instr.op ROp.packh rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbkb_rtype_eq _ _ _) (fun v1 v2 => RV64.zbkb_rtype_packh_eq v1 v2)

theorem exec_op_packw_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZBKB_PACKW (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.op ROp.packw rd rs1 rs2) len u) len u σ :=
  exec_binary_of_eq hrel hlen _ (zbkb_packw_eq _ _ _) (fun v1 v2 => RV64.zbkb_rtype_packw_eq v1 v2)

theorem exec_unary_brev8_equiv (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_BREV8 (regidx.Regidx rs1) (regidx.Regidx rd)) (exec (Instr.unary UOp.brev8 rd rs1) len u) len u σ :=
  exec_unary_of_eq hrel hlen _ (_root_.zbkb_brev8_eq _ _) RV64.zbkb_brev8_eq

theorem exec_op_czeroeqz_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZICOND_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) zicondop.CZERO_EQZ) (exec (Instr.op ROp.czeroeqz rd rs1 rs2) len u) len u σ :=
  exec_zicond_of_eq hrel hlen (fun v1 v2 => RV64.zicond_czeroeqz_eq v2 v1)

theorem exec_op_czeronez_equiv (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_ZICOND_RTYPE (regidx.Regidx rs2) (regidx.Regidx rs1) (regidx.Regidx rd) zicondop.CZERO_NEZ) (exec (Instr.op ROp.czeronez rd rs1 rs2) len u) len u σ :=
  exec_zicond_of_eq hrel hlen (fun v1 v2 => RV64.zicond_czeronez_eq v2 v1)

end RV64.User.SailEquiv
