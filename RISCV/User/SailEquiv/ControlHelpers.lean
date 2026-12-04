import RISCV.User.SailEquiv.StateHelpers

/-!
# Control-flow and System/Fence `ExecEquiv` helpers

Provides `StateRel`-based execution lemmas for `currentlyEnabled`, `jump_to`, `update_elp_state`,
`sail_barrier`, and `ExecEquiv` lifting theorems for:
- Branches (`skeleton_branch`)
- Jumps (`skeleton_jal`, `skeleton_jalr`)
- System traps (`execute_ECALL`, `execute_EBREAK`)
- Memory ordering & hint instructions (`execute_FENCE`, `execute_FENCE_TSO`, `execute_FENCEI`,
  `execute_PAUSE`, `execute_NTL`, `execute_C_NTL`, `execute_LPAD`).
-/

noncomputable section

namespace RV64.User.SailEquiv

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-! ## Barriers and extension enablement -/

theorem sail_barrier_run {α : Type} (b : α) (σ : SailState) :
    (LeanRV64D.ConcurrencyInterfaceV1.sail_barrier b).run σ = .ok () σ := rfl

theorem currentlyEnabled_Zca_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zca).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports, Bool.true_and, Bool.and_true]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ)]
  rfl

theorem currentlyEnabled_S_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_S).run σ = .ok false σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

theorem currentlyEnabled_Zicfilp_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zicfilp).run σ = .ok false σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_pure_run true σ)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  simp only [get_xLPE]
  rw [bind_assoc, sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .menvcfg σ hrel.menvcfg_eq)]
  rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ)]
  rfl

theorem update_elp_state_run {u : State} {σ : SailState} (hrel : StateRel u σ) (rs1 : regidx) :
    (update_elp_state rs1).run σ = .ok () σ := by
  unfold update_elp_state
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicfilp_run hrel)]
  rfl

/-! ## `set_next_pc` and `jump_to` -/

theorem set_next_pc_run (target : BitVec 64) (σ : SailState) :
    (set_next_pc target).run σ = .ok () (setSailReg σ .nextPC target) := by
  unfold set_next_pc
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .nextPC target σ)]
  rfl

private theorem access0_eq_zero_of_extractLsb' {x : BitVec 64} (h : x.extractLsb' 0 1 = 0#1) :
    (Sail.BitVec.access x 0 == 0#1) = true := by
  simp [Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?]
  bv_decide

theorem jump_to_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    {target : BitVec 64} (halign : target.extractLsb' 0 1 = 0#1) :
    (jump_to target).run σ = .ok RETIRE_SUCCESS (setSailReg σ .nextPC target) := by
  unfold jump_to ext_control_check_pc LeanRV64D.SailME.run PreSailME.run
  dsimp only
  have hacc : (Sail.BitVec.access target 0 == 0#1) = true := access0_eq_zero_of_extractLsb' halign
  simp only [ExceptT.run, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    LeanRV64D.assert, PreSail.assert, hacc, ↓reduceIte, bind, ExceptT.bind, ExceptT.bindCont,
    pure, ExceptT.pure, Functor.map, EStateM.map, EStateM.bind, EStateM.pure, EStateM.run]
  have hzca := currentlyEnabled_Zca_run hrel
  have hset := set_next_pc_run target σ
  simp only [EStateM.run] at hzca hset
  rw [hzca]
  simp only [LeanRV64D.Functions.not, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    EStateM.bind, EStateM.map, hset]
  rfl

/-! ## `ExecEquiv` for Branches, JAL, and JALR -/

theorem execEquiv_of_skeleton_branch {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (imm : BitVec 13) (himm : imm.extractLsb' 0 1 = 0#1)
    (rs2 rs1 : BitVec 5) (cond : BitVec 64 → BitVec 64 → Bool) :
    ExecEquiv (skeleton_branch imm (.Regidx rs2) (.Regidx rs1) cond)
      (.ok (if cond (u.getX rs1) (u.getX rs2)
            then { u with pc := u.pc + sign_extend imm }
            else u.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  by_cases hc : cond (u.getX rs1) (u.getX rs2) = true
  · simp only [hc, ↓reduceIte]
    have htarget_align : (u.pc + sign_extend imm).extractLsb' 0 1 = 0#1 := by
      have hpc := hrel.pc_aligned
      unfold sign_extend Sail.BitVec.signExtend
      bv_decide
    have hact : (skeleton_branch imm (.Regidx rs2) (.Regidx rs1) cond).run
        (setSailReg σ .nextPC (u.pc + len)) =
        .ok RETIRE_SUCCESS (setSailReg (setSailReg σ .nextPC (u.pc + len)) .nextPC (u.pc + sign_extend imm)) := by
      unfold skeleton_branch
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
      simp only [hc, ↓reduceIte]
      rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC _ hrel1.pc_eq)]
      exact jump_to_run hrel1 htarget_align
    exact execEquiv_of_retire hrel hact (setSailReg_get?_self _ .nextPC _)
      htarget_align (hrel1.setSailReg_nextPC (u.pc + sign_extend imm))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hact : (skeleton_branch imm (.Regidx rs2) (.Regidx rs1) cond).run
        (setSailReg σ .nextPC (u.pc + len)) =
        .ok RETIRE_SUCCESS (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_branch
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    exact execEquiv_of_retire hrel hact (setSailReg_get?_self _ .nextPC _)
      (next_pc_aligned hrel.pc_aligned hlen) hrel1

theorem execEquiv_of_skeleton_jal {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ)
    (imm : BitVec 21) (himm : imm.extractLsb' 0 1 = 0#1) (rd : BitVec 5) :
    ExecEquiv (skeleton_jal imm (.Regidx rd))
      (.ok { (u.setX rd (u.pc + len)) with pc := u.pc + sign_extend imm }) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have htarget_align : (u.pc + sign_extend imm).extractLsb' 0 1 = 0#1 := by
    have hpc := hrel.pc_aligned
    unfold sign_extend Sail.BitVec.signExtend
    bv_decide
  have hrel_j := hrel1.setSailReg_nextPC (u.pc + sign_extend imm)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel_j.wX_bits_run rd (u.pc + len)
  have hact : (skeleton_jal imm (.Regidx rd)).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_jal get_next_pc
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .nextPC _ (setSailReg_get?_self σ .nextPC _))]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC _ hrel1.pc_eq)]
    have hse : BitVec.signExtend 64 imm = sign_extend imm := rfl
    rw [hse]
    rw [sailM_bind_run _ _ _ (jump_to_run hrel1 htarget_align)]
    dsimp only [RETIRE_SUCCESS]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + sign_extend imm) := by
    rw [hnpc2]; exact setSailReg_get?_self _ .nextPC _
  exact execEquiv_of_retire hrel hact hnpc2' htarget_align hrel2

theorem execEquiv_of_skeleton_jalr {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ)
    (imm : BitVec 12) (rs1 rd : BitVec 5) :
    ExecEquiv (skeleton_jalr imm (.Regidx rs1) (.Regidx rd))
      (.ok { (u.setX rd (u.pc + len)) with
        pc := (u.getX rs1 + sign_extend imm) &&& ~~~1#64 }) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have htarget_eq : (Sail.BitVec.update (u.getX rs1 + sign_extend imm) 0 0#1) =
      ((u.getX rs1 + sign_extend imm) &&& ~~~1#64) := by
    unfold Sail.BitVec.update Sail.BitVec.updateSubrange'
    bv_decide
  have htarget_align : ((u.getX rs1 + sign_extend imm) &&& ~~~1#64).extractLsb' 0 1 = 0#1 := by
    bv_decide
  have hrel_j := hrel1.setSailReg_nextPC ((u.getX rs1 + sign_extend imm) &&& ~~~1#64)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel_j.wX_bits_run rd (u.pc + len)
  have hact : (skeleton_jalr imm (.Regidx rs1) (.Regidx rd)).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_jalr get_next_pc
    rw [sailM_bind_run _ _ _ (update_elp_state_run hrel1 (.Regidx rs1))]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .nextPC _ (setSailReg_get?_self σ .nextPC _))]
    rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
    have hse : BitVec.signExtend 64 imm = sign_extend imm := rfl
    rw [hse]
    rw [sailM_bind_run _ _ _ (jump_to_run hrel1 htarget_align)]
    dsimp only [RETIRE_SUCCESS]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some ((u.getX rs1 + sign_extend imm) &&& ~~~1#64) := by
    rw [hnpc2]; exact setSailReg_get?_self _ .nextPC _
  exact execEquiv_of_retire hrel hact hnpc2' htarget_align hrel2

/-! ## `ExecEquiv` for System and Fence/Hint instructions -/

theorem execEquiv_ecall {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) :
    ExecEquiv (execute_ECALL ()) (.error .ecall) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  unfold ExecEquiv ExecOutcomeRel sailExec
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .nextPC (u.pc + len) σ)]
  have hact : (execute_ECALL ()).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok (.Trap (.User, { trap := .E_U_EnvCall (), excinfo := none, ext := none }, u.pc))
        (setSailReg σ .nextPC (u.pc + len)) := by
    unfold execute_ECALL trap
    rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege _ hrel1.priv_user)]
    dsimp only
    rw [sailM_bind_run _ _ _ (sailM_pure_run (ExceptionType.E_U_EnvCall ()) _)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege _ hrel1.priv_user)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC _ hrel1.pc_eq)]
    rfl
  rw [sailM_bind_run _ _ _ hact]
  exact ⟨setSailReg σ .nextPC (u.pc + len), { trap := .E_U_EnvCall (), excinfo := none, ext := none },
    rfl, rfl, hrel1⟩

theorem execEquiv_ebreak {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) :
    ExecEquiv (execute_EBREAK ()) (.error .ebreak) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  unfold ExecEquiv ExecOutcomeRel sailExec
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .nextPC (u.pc + len) σ)]
  have hact : (execute_EBREAK ()).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok (.Trap (.User, make_sync_exception (.E_Breakpoint .Brk_Software) u.pc, u.pc))
        (setSailReg σ .nextPC (u.pc + len)) := by
    unfold execute_EBREAK trap
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC _ hrel1.pc_eq)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege _ hrel1.priv_user)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC _ hrel1.pc_eq)]
    rfl
  rw [sailM_bind_run _ _ _ hact]
  exact ⟨setSailReg σ .nextPC (u.pc + len), make_sync_exception (.E_Breakpoint .Brk_Software) u.pc,
    rfl, rfl, hrel1⟩

theorem execEquiv_fence_tso {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len) :
    ExecEquiv (execute_FENCE_TSO ()) (.ok (u.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hact : (execute_FENCE_TSO ()).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS (setSailReg σ .nextPC (u.pc + len)) := rfl
  exact execEquiv_of_retire hrel hact (setSailReg_get?_self _ .nextPC _)
    (next_pc_aligned hrel.pc_aligned hlen) hrel1

theorem execEquiv_fencei {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len) (imm : BitVec 12) (rs rd : regidx) :
    ExecEquiv (execute_FENCEI imm rs rd) (.ok (u.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hact : (execute_FENCEI imm rs rd).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS (setSailReg σ .nextPC (u.pc + len)) := rfl
  exact execEquiv_of_retire hrel hact (setSailReg_get?_self _ .nextPC _)
    (next_pc_aligned hrel.pc_aligned hlen) hrel1

theorem execEquiv_pause {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len) :
    ExecEquiv (pure (execute_PAUSE ())) (.ok (u.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  exact execEquiv_of_retire hrel rfl (setSailReg_get?_self _ .nextPC _)
    (next_pc_aligned hrel.pc_aligned hlen) hrel1

theorem execEquiv_fence {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (fm pred succ : BitVec 4) (rs rd : regidx) :
    ExecEquiv (execute_FENCE fm pred succ rs rd) (.ok (u.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hfiom : (is_fiom_active ()).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok false (setSailReg σ .nextPC (u.pc + len)) := by
    unfold is_fiom_active
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege _ hrel1.priv_user)]
    dsimp only
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .menvcfg _ hrel1.menvcfg_eq)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .senvcfg _ hrel1.senvcfg_eq)]
    rfl
  have hact : (execute_FENCE fm pred succ rs rd).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS (setSailReg σ .nextPC (u.pc + len)) := by
    unfold execute_FENCE
    rw [sailM_bind_run _ _ _ hfiom]
    dsimp only
    split <;> rfl
  exact execEquiv_of_retire hrel hact (setSailReg_get?_self _ .nextPC _)
    (next_pc_aligned hrel.pc_aligned hlen) hrel1

theorem execEquiv_lpad {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len) (lpl : BitVec 20) :
    ExecEquiv (execute_LPAD lpl) (.ok (u.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hact : (execute_LPAD lpl).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS (setSailReg σ .nextPC (u.pc + len)) := by
    unfold execute_LPAD is_landing_pad_expected
    rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .elp _ hrel1.elp_eq)]
    rfl
  exact execEquiv_of_retire hrel hact (setSailReg_get?_self _ .nextPC _)
    (next_pc_aligned hrel.pc_aligned hlen) hrel1

end RV64.User.SailEquiv
