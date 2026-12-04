import RISCV.User.SailEquiv.Spec
import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.CsrHelpers
import RISCV.User.SailEquiv.MemHelpers
import RISCV.User.SailEquiv.Base
import RISCV.User.SailEquiv.FloatPure
import RISCV.User.SailEquiv.FloatOps

/-!
# Sail ↔ User Execution Equivalence Proofs: F & D Extensions (Single- & Double-Precision FP)

Per-instruction execution equivalence proofs verified against `Generated/CheckStatements.lean`.
-/

set_option linter.unusedVariables false

namespace RV64.User.SailEquiv

open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-! ## Private `StateRel` and skeleton lifting helpers for F & D -/

private theorem bv5_cases (i : BitVec 5) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 6#5 ∨ i = 7#5 ∨
    i = 8#5 ∨ i = 9#5 ∨ i = 10#5 ∨ i = 11#5 ∨ i = 12#5 ∨ i = 13#5 ∨ i = 14#5 ∨ i = 15#5 ∨
    i = 16#5 ∨ i = 17#5 ∨ i = 18#5 ∨ i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨
    i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by
  bv_decide

private theorem isXReg_fRegOf (i : BitVec 5) : isXReg (fRegOf i) = false := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fRegOf_ne_nonFReg (i : BitVec 5) (r : Register) (h : isFReg r = false) :
    fRegOf i ≠ r := fun heq => by
  have hf := isFReg_fRegOf i; rw [heq, h] at hf; exact Bool.noConfusion hf

private theorem fRegOf_ne_of_ne {i j : BitVec 5} (hne : i ≠ j) :
    fRegOf i ≠ fRegOf j := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    rcases bv5_cases j with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide)

private theorem rF_bits_setSailReg_of_ne (σ : SailState) (r : Register) (v : RegisterType r)
    (i : BitVec 5) (hne : r ≠ fRegOf i) {val : BitVec 64}
    (hr : (rF_bits (.Fregidx i)).run σ = .ok val σ) :
    (rF_bits (.Fregidx i)).run (setSailReg σ r v) = .ok val (setSailReg σ r v) := by
  rw [rF_bits_eq i] at hr ⊢
  rw [setSailReg_get?_ne σ r (fRegOf i) v hne]
  cases hget : σ.regs.get? (fRegOf i) <;> simp_all

private theorem flen_ge_32 : (LeanRV64D.Functions.flen ≥b 32) = true := rfl
private theorem flen_ge_64 : (LeanRV64D.Functions.flen ≥b 64) = true := rfl
private theorem xlen_ge_64 : (LeanRV64D.Functions.xlen ≥b 64) = true := rfl
private theorem flen_bytes_ge_4 : ((4 : Nat) ≤b LeanRV64D.Functions.flen_bytes) = true := rfl
private theorem flen_bytes_ge_8 : ((8 : Nat) ≤b LeanRV64D.Functions.flen_bytes) = true := rfl

private theorem StateRel.rF_S_run {u : State} {σ : SailState} (h : StateRel u σ) (i : BitVec 5) :
    (rF_S (.Fregidx i)).run σ = .ok (unboxS (u.getF i)) σ := by
  unfold rF_S
  simp only [flen_ge_32, hartSupports, LeanRV64D.Functions.not,
    LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
    show (true && !false) = true from rfl, ↓reduceIte, pure_bind]
  rw [sailM_bind_run _ _ _ (h.freg_eq i)]
  exact congrArg (fun x => EStateM.Result.ok x σ) (nan_unbox_32_eq_unboxS (u.getF i))

private theorem StateRel.rF_D_run {u : State} {σ : SailState} (h : StateRel u σ) (i : BitVec 5) :
    (rF_D (.Fregidx i)).run σ = .ok (u.getF i) σ := by
  unfold rF_D
  simp only [flen_ge_64, hartSupports, LeanRV64D.Functions.not,
    LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
    show (true && !false) = true from rfl, ↓reduceIte, pure_bind]
  exact h.freg_eq i

private theorem dirty_fd_context_eq_if_present :
    dirty_fd_context () = dirty_fd_context_if_present () := by
  unfold dirty_fd_context_if_present
  simp only [hartSupports, neq_bool, LeanRV64D.assert,
    Sail.ConcurrencyInterfaceV1.PreSail.assert,
    show (!true == false) = true from rfl, ↓reduceIte, pure_bind]

private theorem StateRel.dirty_fd_context_run {u : State} {σ : SailState} (h : StateRel u σ) :
    ∃ σ', (dirty_fd_context ()).run σ = .ok () σ' ∧
      StateRel u σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  rw [dirty_fd_context_eq_if_present]
  exact h.dirty_fd_context_if_present_run

private theorem StateRel.setSailReg_fReg {u : State} {σ : SailState} (h : StateRel u σ)
    (rd : BitVec 5) (v : BitVec 64) :
    StateRel (u.setF rd v) (setSailReg σ (fRegOf rd) (cast (fRegOf_type rd).symm v)) := by
  let r := fRegOf rd
  let vr : RegisterType r := cast (fRegOf_type rd).symm v
  refine
    { regs_populated := fun r' => setSailReg_isSome σ r r' vr (h.regs_populated r')
      pc_eq          := by
        rw [setSailReg_get?_ne σ r .PC vr (fRegOf_ne_nonFReg rd .PC rfl)]
        exact h.pc_eq
      pc_aligned     := h.pc_aligned
      xreg_eq        := fun i =>
        rX_bits_setSailReg_of_not_isXReg σ r vr (isXReg_fRegOf rd) i (h.xreg_eq i)
      freg_eq        := fun i => by
        by_cases hi : i = rd
        · subst hi
          rw [rF_bits_eq i, setSailReg_get?_self]
          have hget : (u.setF i v).getF i = v := by
            simp [State.setF, State.getF]
          rw [hget]
          simp only [cast_cast]
          rfl
        · have hget : (u.setF rd v).getF i = u.getF i := by
            dsimp only [State.setF, State.getF]
            exact Vector.getElem_set_ne _ _ (fun heq => hi (BitVec.eq_of_toNat_eq heq.symm))
          rw [hget]
          exact rF_bits_setSailReg_of_ne σ r vr i (fRegOf_ne_of_ne (Ne.symm hi)) (h.freg_eq i)
      fcsr_eq        := by
        rw [setSailReg_get?_ne σ r .fcsr vr (fRegOf_ne_nonFReg rd .fcsr rfl)]
        exact h.fcsr_eq
      mem_eq         := h.mem_eq
      hart_active    := by rw [setSailReg_get?_ne σ r .hart_state vr (fRegOf_ne_nonFReg rd .hart_state rfl)]; exact h.hart_active
      priv_user      := by rw [setSailReg_get?_ne σ r .cur_privilege vr (fRegOf_ne_nonFReg rd .cur_privilege rfl)]; exact h.priv_user
      misa_eq        := by rw [setSailReg_get?_ne σ r .misa vr (fRegOf_ne_nonFReg rd .misa rfl)]; exact h.misa_eq
      mstatus_ok     := by rw [setSailReg_get?_ne σ r .mstatus vr (fRegOf_ne_nonFReg rd .mstatus rfl)]; exact h.mstatus_ok
      satp_eq        := by rw [setSailReg_get?_ne σ r .satp vr (fRegOf_ne_nonFReg rd .satp rfl)]; exact h.satp_eq
      menvcfg_eq     := by rw [setSailReg_get?_ne σ r .menvcfg vr (fRegOf_ne_nonFReg rd .menvcfg rfl)]; exact h.menvcfg_eq
      senvcfg_eq     := by rw [setSailReg_get?_ne σ r .senvcfg vr (fRegOf_ne_nonFReg rd .senvcfg rfl)]; exact h.senvcfg_eq
      mseccfg_eq     := by rw [setSailReg_get?_ne σ r .mseccfg vr (fRegOf_ne_nonFReg rd .mseccfg rfl)]; exact h.mseccfg_eq
      mcounteren_eq  := by rw [setSailReg_get?_ne σ r .mcounteren vr (fRegOf_ne_nonFReg rd .mcounteren rfl)]; exact h.mcounteren_eq
      mstateen0_eq   := by rw [setSailReg_get?_ne σ r .mstateen0 vr (fRegOf_ne_nonFReg rd .mstateen0 rfl)]; exact h.mstateen0_eq
      elp_eq         := by rw [setSailReg_get?_ne σ r .elp vr (fRegOf_ne_nonFReg rd .elp rfl)]; exact h.elp_eq
      mie_eq         := by rw [setSailReg_get?_ne σ r .mie vr (fRegOf_ne_nonFReg rd .mie rfl)]; exact h.mie_eq
      htif_off       := by rw [setSailReg_get?_ne σ r .htif_tohost_base vr (fRegOf_ne_nonFReg rd .htif_tohost_base rfl)]; exact h.htif_off
      pma_eq         := by rw [setSailReg_get?_ne σ r .pma_regions vr (fRegOf_ne_nonFReg rd .pma_regions rfl)]; exact h.pma_eq
      pmpcfg_eq      := by rw [setSailReg_get?_ne σ r .pmpcfg_n vr (fRegOf_ne_nonFReg rd .pmpcfg_n rfl)]; exact h.pmpcfg_eq
      pmpaddr_eq     := by rw [setSailReg_get?_ne σ r .pmpaddr_n vr (fRegOf_ne_nonFReg rd .pmpaddr_n rfl)]; exact h.pmpaddr_eq }

set_option maxHeartbeats 400000 in
private theorem wF_bits_eq (rd : BitVec 5) (v : BitVec 64) (σ : SailState) :
    (wF_bits (.Fregidx rd) v).run σ =
      (dirty_fd_context ()).run (setSailReg σ (fRegOf rd) (cast (fRegOf_type rd).symm v)) := by
  rcases bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    simp [wF_bits, wF, Sail.BitVec.toNatInt, hartSupports, LeanRV64D.assert,
      Sail.ConcurrencyInterfaceV1.PreSail.assert, fregval_into_freg, fRegOf, fRegOfNat,
      sailM_writeReg_run]; rfl)

private theorem StateRel.wF_bits_run {u : State} {σ : SailState} (h : StateRel u σ)
    (rd : BitVec 5) (v : BitVec 64) :
    ∃ σ', (wF_bits (.Fregidx rd) v).run σ = .ok () σ' ∧
      StateRel (u.setF rd v) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  have h1 := h.setSailReg_fReg rd v
  obtain ⟨σ', hdirty, hrel', hnpc'⟩ := h1.dirty_fd_context_run
  refine ⟨σ', ?_, hrel', ?_⟩
  · rw [wF_bits_eq rd v σ]; exact hdirty
  · rw [hnpc', setSailReg_get?_ne σ (fRegOf rd) .nextPC _ (fRegOf_ne_nonFReg rd .nextPC rfl)]

private theorem StateRel.wF_S_run {u : State} {σ : SailState} (h : StateRel u σ)
    (rd : BitVec 5) (v : BitVec 32) :
    ∃ σ', (wF_S (.Fregidx rd) v).run σ = .ok () σ' ∧
      StateRel (u.setF rd (boxS v)) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  obtain ⟨σ', hw, hrel', hnpc'⟩ := h.wF_bits_run rd (boxS v)
  refine ⟨σ', ?_, hrel', hnpc'⟩
  unfold wF_S
  simp only [flen_ge_32, hartSupports, LeanRV64D.Functions.not,
    LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
    show (true && !false) = true from rfl, ↓reduceIte, pure_bind]
  change (wF_bits (.Fregidx rd) (nan_box (n := 64) v)).run σ = .ok () σ'
  rw [nan_box_32_eq_boxS]
  exact hw

private theorem StateRel.wF_D_run {u : State} {σ : SailState} (h : StateRel u σ)
    (rd : BitVec 5) (v : BitVec 64) :
    ∃ σ', (wF_D (.Fregidx rd) v).run σ = .ok () σ' ∧
      StateRel (u.setF rd v) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  obtain ⟨σ', hw, hrel', hnpc'⟩ := h.wF_bits_run rd v
  refine ⟨σ', ?_, hrel', hnpc'⟩
  unfold wF_D
  simp only [flen_ge_64, hartSupports, LeanRV64D.Functions.not,
    LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
    show (true && !false) = true from rfl, ↓reduceIte, pure_bind]
  exact hw

private theorem fcsr_get_frm (frm : BitVec 3) (fflags : BitVec 5) :
    _get_Fcsr_FRM ((frm ++ fflags).setWidth 32) = frm := by
  unfold _get_Fcsr_FRM Sail.BitVec.extractLsb
  bv_decide

private theorem StateRel.select_instr_or_fcsr_rm_run {u : State} {σ : SailState} (h : StateRel u σ)
    (rm : rounding_mode) :
    (u.resolveRm (encdec_rounding_mode_forwards rm) = none ∧
      (select_instr_or_fcsr_rm rm).run σ = .ok none σ) ∨
    (∃ rm' : rounding_mode,
      u.resolveRm (encdec_rounding_mode_forwards rm) = some (encdec_rounding_mode_forwards rm') ∧
      (select_instr_or_fcsr_rm rm).run σ = .ok (some rm') σ) := by
  cases rm with
  | RM_RNE | RM_RTZ | RM_RDN | RM_RUP | RM_RMM =>
    right
    refine ⟨_, rfl, rfl⟩
  | RM_DYN =>
    have hdyn : (rounding_mode.RM_DYN == rounding_mode.RM_DYN) = true := rfl
    have hfrm : u.frm = 0#3 ∨ u.frm = 1#3 ∨ u.frm = 2#3 ∨ u.frm = 3#3 ∨
                u.frm = 4#3 ∨ u.frm = 5#3 ∨ u.frm = 6#3 ∨ u.frm = 7#3 := by bv_decide
    rcases hfrm with hf | hf | hf | hf | hf | hf | hf | hf
    · right; refine ⟨.RM_RNE, ?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl
    · right; refine ⟨.RM_RTZ, ?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl
    · right; refine ⟨.RM_RDN, ?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl
    · right; refine ⟨.RM_RUP, ?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl
    · right; refine ⟨.RM_RMM, ?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl
    · left; refine ⟨?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl
    · left; refine ⟨?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl
    · left; refine ⟨?_, ?_⟩
      · simp [State.resolveRm, encdec_rounding_mode_forwards, hf]
      · unfold select_instr_or_fcsr_rm; simp only [hdyn, ↓reduceIte, fcsr_rm_reserved_behavior]
        rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq), fcsr_get_frm, hf]; rfl

private theorem execEquiv_of_skeleton_fp_S_binary {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (f : BitVec 32 → BitVec 32 → BitVec 32) :
    ExecEquiv (skeleton_fp_S_binary (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f)
      (.ok ((u.setF rd (boxS (f (unboxS (u.getF rs1)) (unboxS (u.getF rs2))))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wF_S_run rd (f (unboxS (u.getF rs1)) (unboxS (u.getF rs2)))
  have hact : (skeleton_fp_S_binary (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_fp_S_binary
    rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
    rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs2)]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2

private theorem execEquiv_of_skeleton_fp_D_binary {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ExecEquiv (skeleton_fp_D_binary (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f)
      (.ok ((u.setF rd (f (u.getF rs1) (u.getF rs2))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wF_D_run rd (f (u.getF rs1) (u.getF rs2))
  have hact : (skeleton_fp_D_binary (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_fp_D_binary
    rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
    rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs2)]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2

private theorem execEquiv_of_skeleton_fp_S_binary_flags {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (f : BitVec 32 → BitVec 32 → BitVec 5 × BitVec 32) :
    let (fl, r) := f (unboxS (u.getF rs1)) (unboxS (u.getF rs2))
    ExecEquiv (skeleton_fp_S_binary_flags (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f)
      (.ok ((u.fpResult rd (fl, boxS r)).next len)) len u σ := by
  dsimp only
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let res := f (unboxS (u.getF rs1)) (unboxS (u.getF rs2))
  obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
  obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_S_run rd res.2
  have hact : (skeleton_fp_S_binary_flags (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
    unfold skeleton_fp_S_binary_flags
    rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
    rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs2)]
    rw [sailM_bind_run _ _ _ hacc]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_D_binary_flags {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64 → BitVec 5 × BitVec 64) :
    ExecEquiv (skeleton_fp_D_binary_flags (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f)
      (.ok ((u.fpResult rd (f (u.getF rs1) (u.getF rs2))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let res := f (u.getF rs1) (u.getF rs2)
  obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
  obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_D_run rd res.2
  have hact : (skeleton_fp_D_binary_flags (.Fregidx rs2) (.Fregidx rs1) (.Fregidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
    unfold skeleton_fp_D_binary_flags
    rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
    rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs2)]
    rw [sailM_bind_run _ _ _ hacc]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_S_to_x {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (f : BitVec 32 → BitVec 64) :
    ExecEquiv (skeleton_fp_S_to_x (.Fregidx rs1) (.Regidx rd) f)
      (.ok ((u.setX rd (f (unboxS (u.getF rs1)))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (f (unboxS (u.getF rs1)))
  have hact : (skeleton_fp_S_to_x (.Fregidx rs1) (.Regidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_fp_S_to_x
    rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  have hpc : (u.setX rd (f (unboxS (u.getF rs1)))).pc = u.pc := by simp [State.setX]; split <;> rfl
  simpa [State.next, hpc] using hres

private theorem execEquiv_of_skeleton_fp_D_to_x {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64) :
    ExecEquiv (skeleton_fp_D_to_x (.Fregidx rs1) (.Regidx rd) f)
      (.ok ((u.setX rd (f (u.getF rs1))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (f (u.getF rs1))
  have hact : (skeleton_fp_D_to_x (.Fregidx rs1) (.Regidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_fp_D_to_x
    rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  have hpc : (u.setX rd (f (u.getF rs1))).pc = u.pc := by simp [State.setX]; split <;> rfl
  simpa [State.next, hpc] using hres

private theorem setX_pc_eq (u : State) (rd : BitVec 5) (v : BitVec 64) :
    (u.setX rd v).pc = u.pc := by
  simp [State.setX]; split <;> rfl

private theorem execEquiv_of_skeleton_fp_S_cmp {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (f : BitVec 32 → BitVec 32 → BitVec 5 × Bool) :
    let (fl, b) := f (unboxS (u.getF rs1)) (unboxS (u.getF rs2))
    ExecEquiv (skeleton_fp_S_cmp (.Fregidx rs2) (.Fregidx rs1) (.Regidx rd) f)
      (.ok (((u.raise fl).setX rd ((BitVec.ofBool b).setWidth 64)).next len)) len u σ := by
  dsimp only
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let res := f (unboxS (u.getF rs1)) (unboxS (u.getF rs2))
  obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
  obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd ((BitVec.ofBool res.2).setWidth 64)
  have hact : (skeleton_fp_S_cmp (.Fregidx rs2) (.Fregidx rs1) (.Regidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
    unfold skeleton_fp_S_cmp
    rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
    rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs2)]
    rw [sailM_bind_run _ _ _ hacc]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3
  simp only [State.next, setX_pc_eq, State.raise]
  exact hres

private theorem execEquiv_of_skeleton_fp_D_cmp {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64 → BitVec 5 × Bool) :
    let (fl, b) := f (u.getF rs1) (u.getF rs2)
    ExecEquiv (skeleton_fp_D_cmp (.Fregidx rs2) (.Fregidx rs1) (.Regidx rd) f)
      (.ok (((u.raise fl).setX rd ((BitVec.ofBool b).setWidth 64)).next len)) len u σ := by
  dsimp only
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let res := f (u.getF rs1) (u.getF rs2)
  obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
  obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd ((BitVec.ofBool res.2).setWidth 64)
  have hact : (skeleton_fp_D_cmp (.Fregidx rs2) (.Fregidx rs1) (.Regidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
    unfold skeleton_fp_D_cmp
    rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
    rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs2)]
    rw [sailM_bind_run _ _ _ hacc]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3
  simp only [State.next, setX_pc_eq, State.raise]
  exact hres

private theorem execEquiv_of_skeleton_fp_S_bin_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 32 → BitVec 32 → BitVec 5 × BitVec 32) :
    ExecEquiv (skeleton_fp_S_bin_rm (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' =>
         let (fl, r) := f rm' (unboxS (u.getF rs1)) (unboxS (u.getF rs2))
         .ok ((u.fpResult rd (fl, boxS r)).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_S_bin_rm (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_S_bin_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs2)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (unboxS (u.getF rs1)) (unboxS (u.getF rs2))
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_S_run rd res.2
    have hact : (skeleton_fp_S_bin_rm (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_S_bin_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs2)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_D_bin_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 64 → BitVec 64 → BitVec 5 × BitVec 64) :
    ExecEquiv (skeleton_fp_D_bin_rm (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' => .ok ((u.fpResult rd (f rm' (u.getF rs1) (u.getF rs2))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_D_bin_rm (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_D_bin_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs2)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (u.getF rs1) (u.getF rs2)
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_D_run rd res.2
    have hact : (skeleton_fp_D_bin_rm (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_D_bin_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs2)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_S_fma_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs3 rs2 rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 5 × BitVec 32) :
    ExecEquiv (skeleton_fp_S_fma_rm (.Fregidx rs3) (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' =>
         let (fl, r) := f rm' (unboxS (u.getF rs1)) (unboxS (u.getF rs2)) (unboxS (u.getF rs3))
         .ok ((u.fpResult rd (fl, boxS r)).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_S_fma_rm (.Fregidx rs3) (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_S_fma_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs2)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs3)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (unboxS (u.getF rs1)) (unboxS (u.getF rs2)) (unboxS (u.getF rs3))
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_S_run rd res.2
    have hact : (skeleton_fp_S_fma_rm (.Fregidx rs3) (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_S_fma_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs2)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs3)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_D_fma_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs3 rs2 rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 5 × BitVec 64) :
    ExecEquiv (skeleton_fp_D_fma_rm (.Fregidx rs3) (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' => .ok ((u.fpResult rd (f rm' (u.getF rs1) (u.getF rs2) (u.getF rs3))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_D_fma_rm (.Fregidx rs3) (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_D_fma_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs2)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs3)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (u.getF rs1) (u.getF rs2) (u.getF rs3)
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_D_run rd res.2
    have hact : (skeleton_fp_D_fma_rm (.Fregidx rs3) (.Fregidx rs2) (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_D_fma_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs2)]
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs3)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_S_un_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 32 → BitVec 5 × BitVec 32) :
    ExecEquiv (skeleton_fp_S_un_rm (.Fregidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' =>
         let (fl, r) := f rm' (unboxS (u.getF rs1))
         .ok ((u.fpResult rd (fl, boxS r)).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_S_un_rm (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_S_un_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (unboxS (u.getF rs1))
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_S_run rd res.2
    have hact : (skeleton_fp_S_un_rm (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_S_un_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_D_un_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 64) :
    ExecEquiv (skeleton_fp_D_un_rm (.Fregidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' => .ok ((u.fpResult rd (f rm' (u.getF rs1))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_D_un_rm (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_D_un_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (u.getF rs1)
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_D_run rd res.2
    have hact : (skeleton_fp_D_un_rm (.Fregidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_D_un_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_fp_S_to_int_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 32 → BitVec 5 × BitVec 64) :
    ExecEquiv (skeleton_fp_S_to_int_rm (.Fregidx rs1) rm (.Regidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' =>
         let (fl, v) := f rm' (unboxS (u.getF rs1))
         .ok (((u.raise fl).setX rd v).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_S_to_int_rm (.Fregidx rs1) rm (.Regidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_S_to_int_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (unboxS (u.getF rs1))
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd res.2
    have hact : (skeleton_fp_S_to_int_rm (.Fregidx rs1) rm (.Regidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_S_to_int_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hres := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3
    simp only [State.next, setX_pc_eq, State.raise]
    exact hres

private theorem execEquiv_of_skeleton_fp_D_to_int_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 64) :
    ExecEquiv (skeleton_fp_D_to_int_rm (.Fregidx rs1) rm (.Regidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' =>
         let (fl, v) := f rm' (u.getF rs1)
         .ok (((u.raise fl).setX rd v).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_fp_D_to_int_rm (.Fregidx rs1) rm (.Regidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_fp_D_to_int_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (u.getF rs1)
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd res.2
    have hact : (skeleton_fp_D_to_int_rm (.Fregidx rs1) rm (.Regidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_fp_D_to_int_rm
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hres := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3
    simp only [State.next, setX_pc_eq, State.raise]
    exact hres

private theorem execEquiv_of_skeleton_int_to_fp_S_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 32) :
    ExecEquiv (skeleton_int_to_fp_S_rm (.Regidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' =>
         let (fl, r) := f rm' (u.getX rs1)
         .ok ((u.fpResult rd (fl, boxS r)).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_int_to_fp_S_rm (.Regidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_int_to_fp_S_rm
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (u.getX rs1)
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_S_run rd res.2
    have hact : (skeleton_int_to_fp_S_rm (.Regidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_int_to_fp_S_rm
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem execEquiv_of_skeleton_int_to_fp_D_rm {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (rm : rounding_mode)
    (f : BitVec 3 → BitVec 64 → BitVec 5 × BitVec 64) :
    ExecEquiv (skeleton_int_to_fp_D_rm (.Regidx rs1) rm (.Fregidx rd) f)
      (match u.resolveRm (encdec_rounding_mode_forwards rm) with
       | none => .error .illegal
       | some rm' => .ok ((u.fpResult rd (f rm' (u.getX rs1))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · rw [hnone]
    have hact : (skeleton_int_to_fp_D_rm (.Regidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold skeleton_int_to_fp_D_rm
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · rw [hsome]
    let res := f (encdec_rounding_mode_forwards rm') (u.getX rs1)
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_D_run rd res.2
    have hact : (skeleton_int_to_fp_D_rm (.Regidx rs1) rm (.Fregidx rd) f).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ3 := by
      unfold skeleton_int_to_fp_D_rm
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

private theorem sign_extend_imm12 (imm : BitVec 12) :
    sign_extend (m := 64) imm = imm.signExtend 64 := by
  simp [sign_extend, Sail.BitVec.signExtend]

private theorem extractLsb_31_0_bv (v : BitVec 64) :
    Sail.BitVec.extractLsb v 31 0 = v.extractLsb' 0 32 := by
  simp only [Sail.BitVec.extractLsb]; bv_decide

private theorem extractLsb_63_0_bv (v : BitVec 64) :
    Sail.BitVec.extractLsb v 63 0 = v := by
  simp only [Sail.BitVec.extractLsb]; bv_decide

private theorem write16_pc (u : State) (a : BitVec 64) (v : BitVec 16) :
    (u.write16 a v).pc = u.pc := rfl

private theorem write32_pc (u : State) (a : BitVec 64) (v : BitVec 32) :
    (u.write32 a v).pc = u.pc := by
  simp only [State.write32, write16_pc]

private theorem write64_pc (u : State) (a : BitVec 64) (v : BitVec 64) :
    (u.write64 a v).pc = u.pc := by
  simp only [State.write64, write32_pc]

theorem exec_fload_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 4) :
    ExecEquiv (execute_LOAD_FP imm (regidx.Regidx rs1) (fregidx.Fregidx rd) 4) (exec (Instr.fload Width.w rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_4_run hrel1 rs1 (imm.signExtend 64) hmem
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wF_bits_run rd (boxS (u.read32 (u.getX rs1 + imm.signExtend 64)))
  have hact : (execute_LOAD_FP imm (.Regidx rs1) (.Fregidx rd) 4).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_LOAD_FP
    simp only [flen_bytes_ge_4, LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      ↓reduceIte, pure_bind, sign_extend_imm12]
    rw [sailM_bind_run _ _ _ hread]
    change (do wF_bits (.Fregidx rd) (nan_box (n := 64) (u.read32 (u.getX rs1 + imm.signExtend 64))); pure RETIRE_SUCCESS).run _ = _
    rw [nan_box_32_eq_boxS]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2

theorem exec_fload_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 8) :
    ExecEquiv (execute_LOAD_FP imm (regidx.Regidx rs1) (fregidx.Fregidx rd) 8) (exec (Instr.fload Width.d rd rs1 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hread := vmem_read_data_8_run hrel1 rs1 (imm.signExtend 64) hmem
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wF_bits_run rd (u.read64 (u.getX rs1 + imm.signExtend 64))
  have hact : (execute_LOAD_FP imm (.Regidx rs1) (.Fregidx rd) 8).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_LOAD_FP
    simp only [flen_bytes_ge_8, LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      ↓reduceIte, pure_bind, sign_extend_imm12]
    rw [sailM_bind_run _ _ _ hread]
    change (do wF_bits (.Fregidx rd) (nan_box (n := 64) (u.read64 (u.getX rs1 + imm.signExtend 64))); pure RETIRE_SUCCESS).run _ = _
    rw [nan_box_64_eq_id]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2

theorem exec_fstore_w_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 4) :
    ExecEquiv (execute_STORE_FP imm (fregidx.Fregidx rs2) (regidx.Regidx rs1) 4) (exec (Instr.fstore Width.w rs1 rs2 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := vmem_write_data_4_run hrel1 rs1 (imm.signExtend 64) hmem ((u.getF rs2).extractLsb' 0 32)
  have hact : (execute_STORE_FP imm (.Fregidx rs2) (.Regidx rs1) 4).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_STORE_FP
    simp only [flen_bytes_ge_4, LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      ↓reduceIte, pure_bind, sign_extend_imm12]
    rw [sailM_bind_run _ _ _ (hrel1.freg_eq rs2)]
    have hd : (Sail.BitVec.extractLsb (u.getF rs2) 31 0).setWidth 32 = (u.getF rs2).extractLsb' 0 32 := by
      rw [extractLsb_31_0_bv]; exact BitVec.setWidth_eq _
    change (do match ← vmem_write (.Regidx rs1) (imm.signExtend 64) 4 ((Sail.BitVec.extractLsb (u.getF rs2) 31 0).setWidth 32) (.Store .Data) false false false with
      | .Ok true => pure RETIRE_SUCCESS
      | .Ok false => internal_error "extensions/FD/fext_insts.sail" 324 "store got false from vmem_write"
      | .Err e => pure e).run _ = _
    rw [hd, sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hret := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simp only [exec, State.next, write32_pc]
  exact hret

theorem exec_fstore_d_equiv (u : State) (hres : ReservationAxioms u) (rs1 : Reg) (rs2 : Reg) (imm : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (HAdd.hAdd (State.getX u rs1) (BitVec.signExtend 64 imm)) 8) :
    ExecEquiv (execute_STORE_FP imm (fregidx.Fregidx rs2) (regidx.Regidx rs1) 8) (exec (Instr.fstore Width.d rs1 rs2 imm) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := vmem_write_data_8_run hrel1 rs1 (imm.signExtend 64) hmem (u.getF rs2)
  have hact : (execute_STORE_FP imm (.Fregidx rs2) (.Regidx rs1) 8).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_STORE_FP
    simp only [flen_bytes_ge_8, LeanRV64D.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert,
      ↓reduceIte, pure_bind, sign_extend_imm12]
    rw [sailM_bind_run _ _ _ (hrel1.freg_eq rs2)]
    have hd : (Sail.BitVec.extractLsb (u.getF rs2) 63 0).setWidth 64 = u.getF rs2 := by
      rw [extractLsb_63_0_bv]; exact BitVec.setWidth_eq _
    change (do match ← vmem_write (.Regidx rs1) (imm.signExtend 64) 8 ((Sail.BitVec.extractLsb (u.getF rs2) 63 0).setWidth 64) (.Store .Data) false false false with
      | .Ok true => pure RETIRE_SUCCESS
      | .Ok false => internal_error "extensions/FD/fext_insts.sail" 324 "store got false from vmem_write"
      | .Err e => pure e).run _ = _
    rw [hd, sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hret := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simp only [exec, State.next, write64_pc]
  exact hret

theorem exec_fma_fmadd_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_S (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_S.FMADD_S) (exec (Instr.fma FmaOp.fmadd FFmt.s rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_S.FMADD_S = toSailFmaOpS .fmadd from rfl, execute_F_MADD_TYPE_S_eq hfp]
  simp only [exec, fmaop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaopS .fmadd)

theorem exec_fma_fmsub_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_S (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_S.FMSUB_S) (exec (Instr.fma FmaOp.fmsub FFmt.s rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_S.FMSUB_S = toSailFmaOpS .fmsub from rfl, execute_F_MADD_TYPE_S_eq hfp]
  simp only [exec, fmaop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaopS .fmsub)

theorem exec_fma_fnmsub_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_S (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_S.FNMSUB_S) (exec (Instr.fma FmaOp.fnmsub FFmt.s rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_S.FNMSUB_S = toSailFmaOpS .fnmsub from rfl, execute_F_MADD_TYPE_S_eq hfp]
  simp only [exec, fmaop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaopS .fnmsub)

theorem exec_fma_fnmadd_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_S (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_S.FNMADD_S) (exec (Instr.fma FmaOp.fnmadd FFmt.s rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_S.FNMADD_S = toSailFmaOpS .fnmadd from rfl, execute_F_MADD_TYPE_S_eq hfp]
  simp only [exec, fmaop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaopS .fnmadd)

theorem exec_fbin_add_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_S.FADD_S) (exec (Instr.fbin FBinOp.add FFmt.s rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_S.FADD_S = toSailFBinOpS .add from rfl, execute_F_BIN_RM_TYPE_S_eq hfp]
  simp only [exec, fbinop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_bin_rm hrel hlen rs2 rs1 rd rm (fbinopS .add)

theorem exec_fbin_sub_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_S.FSUB_S) (exec (Instr.fbin FBinOp.sub FFmt.s rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_S.FSUB_S = toSailFBinOpS .sub from rfl, execute_F_BIN_RM_TYPE_S_eq hfp]
  simp only [exec, fbinop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_bin_rm hrel hlen rs2 rs1 rd rm (fbinopS .sub)

theorem exec_fbin_mul_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_S.FMUL_S) (exec (Instr.fbin FBinOp.mul FFmt.s rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_S.FMUL_S = toSailFBinOpS .mul from rfl, execute_F_BIN_RM_TYPE_S_eq hfp]
  simp only [exec, fbinop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_bin_rm hrel hlen rs2 rs1 rd rm (fbinopS .mul)

theorem exec_fbin_div_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_S.FDIV_S) (exec (Instr.fbin FBinOp.div FFmt.s rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_S.FDIV_S = toSailFBinOpS .div from rfl, execute_F_BIN_RM_TYPE_S_eq hfp]
  simp only [exec, fbinop_s_eq, liftS]
  exact execEquiv_of_skeleton_fp_S_bin_rm hrel hlen rs2 rs1 rd rm (fbinopS .div)

theorem exec_fsqrt_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FF_TYPE_S (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_un_rm_ff_op_S.FSQRT_S) (exec (Instr.fsqrt FFmt.s rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [execute_FSQRT_S_eq hfp]
  simp only [exec, fsqrtop, liftS]
  exact execEquiv_of_skeleton_fp_S_un_rm hrel hlen rs1 rd rm SoftFloat.Sail.riscv_f32Sqrt

theorem exec_fcvtToInt_s_true_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_S (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_S.FCVT_W_S) (exec (Instr.fcvtToInt FFmt.s Bool.true Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_S.FCVT_W_S = toSailFcvtToIntS true false from rfl, execute_F_UN_RM_FX_TYPE_S_eq hfp]
  simp only [exec, fcvtToIntop_s_eq]
  exact execEquiv_of_skeleton_fp_S_to_int_rm hrel hlen rs1 rd rm (fcvtToIntopS true false)

theorem exec_fcvtToInt_s_false_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_S (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_S.FCVT_WU_S) (exec (Instr.fcvtToInt FFmt.s Bool.false Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_S.FCVT_WU_S = toSailFcvtToIntS false false from rfl, execute_F_UN_RM_FX_TYPE_S_eq hfp]
  simp only [exec, fcvtToIntop_s_eq]
  exact execEquiv_of_skeleton_fp_S_to_int_rm hrel hlen rs1 rd rm (fcvtToIntopS false false)

theorem exec_fcvtToInt_s_true_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_S (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_S.FCVT_L_S) (exec (Instr.fcvtToInt FFmt.s Bool.true Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_S.FCVT_L_S = toSailFcvtToIntS true true from rfl, execute_F_UN_RM_FX_TYPE_S_eq hfp]
  simp only [exec, fcvtToIntop_s_eq]
  exact execEquiv_of_skeleton_fp_S_to_int_rm hrel hlen rs1 rd rm (fcvtToIntopS true true)

theorem exec_fcvtToInt_s_false_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_S (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_S.FCVT_LU_S) (exec (Instr.fcvtToInt FFmt.s Bool.false Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_S.FCVT_LU_S = toSailFcvtToIntS false true from rfl, execute_F_UN_RM_FX_TYPE_S_eq hfp]
  simp only [exec, fcvtToIntop_s_eq]
  exact execEquiv_of_skeleton_fp_S_to_int_rm hrel hlen rs1 rd rm (fcvtToIntopS false true)

theorem exec_fcvtOfInt_s_true_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_S (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_S.FCVT_S_W) (exec (Instr.fcvtOfInt FFmt.s Bool.true Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_S.FCVT_S_W = toSailFcvtOfIntS true false from rfl, execute_F_UN_RM_XF_TYPE_S_eq hfp]
  simp only [exec, fcvtOfIntop_s_eq, liftS]
  exact execEquiv_of_skeleton_int_to_fp_S_rm hrel hlen rs1 rd rm (fcvtOfIntopS true false)

theorem exec_fcvtOfInt_s_false_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_S (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_S.FCVT_S_WU) (exec (Instr.fcvtOfInt FFmt.s Bool.false Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_S.FCVT_S_WU = toSailFcvtOfIntS false false from rfl, execute_F_UN_RM_XF_TYPE_S_eq hfp]
  simp only [exec, fcvtOfIntop_s_eq, liftS]
  exact execEquiv_of_skeleton_int_to_fp_S_rm hrel hlen rs1 rd rm (fcvtOfIntopS false false)

theorem exec_fcvtOfInt_s_true_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_S (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_S.FCVT_S_L) (exec (Instr.fcvtOfInt FFmt.s Bool.true Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_S.FCVT_S_L = toSailFcvtOfIntS true true from rfl, execute_F_UN_RM_XF_TYPE_S_eq hfp]
  simp only [exec, fcvtOfIntop_s_eq, liftS]
  exact execEquiv_of_skeleton_int_to_fp_S_rm hrel hlen rs1 rd rm (fcvtOfIntopS true true)

theorem exec_fcvtOfInt_s_false_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_S (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_S.FCVT_S_LU) (exec (Instr.fcvtOfInt FFmt.s Bool.false Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_S.FCVT_S_LU = toSailFcvtOfIntS false true from rfl, execute_F_UN_RM_XF_TYPE_S_eq hfp]
  simp only [exec, fcvtOfIntop_s_eq, liftS]
  exact execEquiv_of_skeleton_int_to_fp_S_rm hrel hlen rs1 rd rm (fcvtOfIntopS false true)

theorem exec_fsgnj_sgnj_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_F_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_op_f_S.FSGNJ_S) (exec (Instr.fsgnj SgnOp.sgnj FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [execute_FSGNJ_S_eq]
  exact execEquiv_of_skeleton_fp_S_binary hrel hlen rs2 rs1 rd (sgnj .sgnj)

theorem exec_fsgnj_sgnjn_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_F_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_op_f_S.FSGNJN_S) (exec (Instr.fsgnj SgnOp.sgnjn FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [execute_FSGNJN_S_eq]
  exact execEquiv_of_skeleton_fp_S_binary hrel hlen rs2 rs1 rd (sgnj .sgnjn)

theorem exec_fsgnj_sgnjx_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_F_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_op_f_S.FSGNJX_S) (exec (Instr.fsgnj SgnOp.sgnjx FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [execute_FSGNJX_S_eq]
  exact execEquiv_of_skeleton_fp_S_binary hrel hlen rs2 rs1 rd (sgnj .sgnjx)

theorem exec_fminmax_false_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_F_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_op_f_S.FMIN_S) (exec (Instr.fminmax Bool.false FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [execute_FMIN_S_eq]
  simp only [exec, fminmaxop]
  exact execEquiv_of_skeleton_fp_S_binary_flags hrel hlen rs2 rs1 rd (fminmaxS false)

theorem exec_fminmax_true_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_F_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_op_f_S.FMAX_S) (exec (Instr.fminmax Bool.true FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [execute_FMAX_S_eq]
  simp only [exec, fminmaxop]
  exact execEquiv_of_skeleton_fp_S_binary_flags hrel hlen rs2 rs1 rd (fminmaxS true)

theorem exec_fcmp_feq_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_X_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (regidx.Regidx rd) f_bin_op_x_S.FEQ_S) (exec (Instr.fcmp FCmpOp.feq FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [show f_bin_op_x_S.FEQ_S = toSailFCmpOpS .feq from rfl, execute_F_BIN_TYPE_X_S_eq hfp]
  simp only [exec, fcmpop_s_eq]
  exact execEquiv_of_skeleton_fp_S_cmp hrel hlen rs2 rs1 rd (fcmpopS .feq)

theorem exec_fcmp_flt_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_X_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (regidx.Regidx rd) f_bin_op_x_S.FLT_S) (exec (Instr.fcmp FCmpOp.flt FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [show f_bin_op_x_S.FLT_S = toSailFCmpOpS .flt from rfl, execute_F_BIN_TYPE_X_S_eq hfp]
  simp only [exec, fcmpop_s_eq]
  exact execEquiv_of_skeleton_fp_S_cmp hrel hlen rs2 rs1 rd (fcmpopS .flt)

theorem exec_fcmp_fle_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_TYPE_X_S (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (regidx.Regidx rd) f_bin_op_x_S.FLE_S) (exec (Instr.fcmp FCmpOp.fle FFmt.s rd rs1 rs2) len u) len u σ := by
  rw [show f_bin_op_x_S.FLE_S = toSailFCmpOpS .fle from rfl, execute_F_BIN_TYPE_X_S_eq hfp]
  simp only [exec, fcmpop_s_eq]
  exact execEquiv_of_skeleton_fp_S_cmp hrel hlen rs2 rs1 rd (fcmpopS .fle)

theorem exec_fmvOfInt_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_TYPE_F_S (regidx.Regidx rs1) (fregidx.Fregidx rd) f_un_op_f_S.FMV_W_X) (exec (Instr.fmvOfInt FFmt.s rd rs1) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wF_bits_run rd (boxS ((u.getX rs1).extractLsb' 0 32))
  have hact : (execute_F_UN_TYPE_F_S (.Regidx rs1) (.Fregidx rd) .FMV_W_X).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_F_UN_TYPE_F_S
    rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
    change (do wF_bits (.Fregidx rd) (nan_box (n := 64) (Sail.BitVec.extractLsb (u.getX rs1) 31 0)); pure RETIRE_SUCCESS).run _ = _
    rw [fmv_w_x_pure_eq]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2

theorem exec_fclass_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_TYPE_X_S (fregidx.Fregidx rs1) (regidx.Regidx rd) f_un_op_x_S.FCLASS_S) (exec (Instr.fclass FFmt.s rd rs1) len u) len u σ := by
  rw [execute_FCLASS_S_eq]
  exact execEquiv_of_skeleton_fp_S_to_x hrel hlen rs1 rd (fun v => BitVec.ofNat 64 (fclassN .f32 v.toNat))

theorem exec_fmvToInt_s_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_TYPE_X_S (fregidx.Fregidx rs1) (regidx.Regidx rd) f_un_op_x_S.FMV_X_W) (exec (Instr.fmvToInt FFmt.s rd rs1) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (((u.getF rs1).extractLsb' 0 32).signExtend 64)
  have hact : (execute_F_UN_TYPE_X_S (.Fregidx rs1) (.Regidx rd) .FMV_X_W).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_F_UN_TYPE_X_S
    dsimp only
    rw [sailM_bind_run _ _ _ (hrel1.freg_eq rs1)]
    change (do wX_bits (.Regidx rd) (sign_extend (m := 64) (Sail.BitVec.extractLsb (u.getF rs1) 31 0)); pure RETIRE_SUCCESS).run _ = _
    rw [fmv_x_w_pure_eq]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hret := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  have hpc : (u.setX rd (((u.getF rs1).extractLsb' 0 32).signExtend 64)).pc = u.pc := by
    simp [State.setX]; split <;> rfl
  simp only [exec, State.next, hpc]
  exact hret

theorem exec_fma_fmadd_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_D (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_D.FMADD_D) (exec (Instr.fma FmaOp.fmadd FFmt.d rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_D.FMADD_D = toSailFmaOpD .fmadd from rfl, execute_F_MADD_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaop .fmadd .d)

theorem exec_fma_fmsub_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_D (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_D.FMSUB_D) (exec (Instr.fma FmaOp.fmsub FFmt.d rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_D.FMSUB_D = toSailFmaOpD .fmsub from rfl, execute_F_MADD_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaop .fmsub .d)

theorem exec_fma_fnmsub_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_D (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_D.FNMSUB_D) (exec (Instr.fma FmaOp.fnmsub FFmt.d rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_D.FNMSUB_D = toSailFmaOpD .fnmsub from rfl, execute_F_MADD_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaop .fnmsub .d)

theorem exec_fma_fnmadd_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_MADD_TYPE_D (fregidx.Fregidx rs3) (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_madd_op_D.FNMADD_D) (exec (Instr.fma FmaOp.fnmadd FFmt.d rd rs1 rs2 rs3 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_madd_op_D.FNMADD_D = toSailFmaOpD .fnmadd from rfl, execute_F_MADD_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_fma_rm hrel hlen rs3 rs2 rs1 rd rm (fmaop .fnmadd .d)

theorem exec_fbin_add_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_D.FADD_D) (exec (Instr.fbin FBinOp.add FFmt.d rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_D.FADD_D = toSailFBinOpD .add from rfl, execute_F_BIN_RM_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_bin_rm hrel hlen rs2 rs1 rd rm (fbinop .add .d)

theorem exec_fbin_sub_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_D.FSUB_D) (exec (Instr.fbin FBinOp.sub FFmt.d rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_D.FSUB_D = toSailFBinOpD .sub from rfl, execute_F_BIN_RM_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_bin_rm hrel hlen rs2 rs1 rd rm (fbinop .sub .d)

theorem exec_fbin_mul_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_D.FMUL_D) (exec (Instr.fbin FBinOp.mul FFmt.d rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_D.FMUL_D = toSailFBinOpD .mul from rfl, execute_F_BIN_RM_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_bin_rm hrel hlen rs2 rs1 rd rm (fbinop .mul .d)

theorem exec_fbin_div_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_RM_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_bin_rm_op_D.FDIV_D) (exec (Instr.fbin FBinOp.div FFmt.d rd rs1 rs2 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_bin_rm_op_D.FDIV_D = toSailFBinOpD .div from rfl, execute_F_BIN_RM_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_bin_rm hrel hlen rs2 rs1 rd rm (fbinop .div .d)

theorem exec_fsqrt_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FF_TYPE_D (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_un_rm_ff_op_D.FSQRT_D) (exec (Instr.fsqrt FFmt.d rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [execute_FSQRT_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_un_rm hrel hlen rs1 rd rm (fsqrtop .d)

theorem exec_fcvtFF_s_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FF_TYPE_D (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_un_rm_ff_op_D.FCVT_S_D) (exec (Instr.fcvtFF FFmt.s FFmt.d rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [execute_FCVT_S_D_eq hfp]
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · simp only [exec, hnone]
    have hact : (do
        let v1 ← rF_D (.Fregidx rs1)
        match ← select_instr_or_fcsr_rm rm with
        | none => pure (ExecutionResult.Illegal_Instruction ())
        | some rm' =>
          let (fflags, res) := SoftFloat.Sail.riscv_f64ToF32 (encdec_rounding_mode_forwards rm') v1
          accrue_fflags fflags
          wF_S (.Fregidx rd) res
          pure RETIRE_SUCCESS).run (setSailReg σ .nextPC (u.pc + len)) =
        .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · simp only [exec, hsome, fcvtFFop, liftS]
    let res := SoftFloat.Sail.riscv_f64ToF32 (encdec_rounding_mode_forwards rm') (u.getF rs1)
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_S_run rd res.2
    have hact : (do
        let v1 ← rF_D (.Fregidx rs1)
        match ← select_instr_or_fcsr_rm rm with
        | none => pure (ExecutionResult.Illegal_Instruction ())
        | some rm' =>
          let (fflags, res) := SoftFloat.Sail.riscv_f64ToF32 (encdec_rounding_mode_forwards rm') v1
          accrue_fflags fflags
          wF_S (.Fregidx rd) res
          pure RETIRE_SUCCESS).run (setSailReg σ .nextPC (u.pc + len)) =
        .ok RETIRE_SUCCESS σ3 := by
      rw [sailM_bind_run _ _ _ (hrel1.rF_D_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

theorem exec_fcvtFF_d_s_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FF_TYPE_D (fregidx.Fregidx rs1) rm (fregidx.Fregidx rd) f_un_rm_ff_op_D.FCVT_D_S) (exec (Instr.fcvtFF FFmt.d FFmt.s rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [execute_FCVT_D_S_eq hfp]
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  rcases hrel1.select_instr_or_fcsr_rm_run rm with ⟨hnone, hrun⟩ | ⟨rm', hsome, hrun⟩
  · simp only [exec, hnone]
    have hact : (do
        let v1 ← rF_S (.Fregidx rs1)
        match ← select_instr_or_fcsr_rm rm with
        | none => pure (ExecutionResult.Illegal_Instruction ())
        | some rm' =>
          let (fflags, res) := SoftFloat.Sail.riscv_f32ToF64 (encdec_rounding_mode_forwards rm') v1
          accrue_fflags fflags
          wF_D (.Fregidx rd) res
          pure RETIRE_SUCCESS).run (setSailReg σ .nextPC (u.pc + len)) =
        .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rfl
    exact execEquiv_of_illegal hrel hact hrel1
  · simp only [exec, hsome, fcvtFFop]
    let res := SoftFloat.Sail.riscv_f32ToF64 (encdec_rounding_mode_forwards rm') (unboxS (u.getF rs1))
    obtain ⟨σ2, hacc, hrel2, hnpc2⟩ := hrel1.accrue_fflags_run res.1
    obtain ⟨σ3, hw, hrel3, hnpc3⟩ := hrel2.wF_D_run rd res.2
    have hact : (do
        let v1 ← rF_S (.Fregidx rs1)
        match ← select_instr_or_fcsr_rm rm with
        | none => pure (ExecutionResult.Illegal_Instruction ())
        | some rm' =>
          let (fflags, res) := SoftFloat.Sail.riscv_f32ToF64 (encdec_rounding_mode_forwards rm') v1
          accrue_fflags fflags
          wF_D (.Fregidx rd) res
          pure RETIRE_SUCCESS).run (setSailReg σ .nextPC (u.pc + len)) =
        .ok RETIRE_SUCCESS σ3 := by
      rw [sailM_bind_run _ _ _ (hrel1.rF_S_run rs1)]
      rw [sailM_bind_run _ _ _ hrun]
      rw [sailM_bind_run _ _ _ hacc]
      rw [sailM_bind_run _ _ _ hw]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    exact execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3

theorem exec_fcvtOfInt_d_true_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_D (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_D.FCVT_D_W) (exec (Instr.fcvtOfInt FFmt.d Bool.true Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_D.FCVT_D_W = toSailFcvtOfIntD true false from rfl, execute_F_UN_RM_XF_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_int_to_fp_D_rm hrel hlen rs1 rd rm (fcvtOfIntop .d true false)

theorem exec_fcvtOfInt_d_false_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_D (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_D.FCVT_D_WU) (exec (Instr.fcvtOfInt FFmt.d Bool.false Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_D.FCVT_D_WU = toSailFcvtOfIntD false false from rfl, execute_F_UN_RM_XF_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_int_to_fp_D_rm hrel hlen rs1 rd rm (fcvtOfIntop .d false false)

theorem exec_fcvtOfInt_d_true_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_D (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_D.FCVT_D_L) (exec (Instr.fcvtOfInt FFmt.d Bool.true Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_D.FCVT_D_L = toSailFcvtOfIntD true true from rfl, execute_F_UN_RM_XF_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_int_to_fp_D_rm hrel hlen rs1 rd rm (fcvtOfIntop .d true true)

theorem exec_fcvtOfInt_d_false_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_XF_TYPE_D (regidx.Regidx rs1) rm (fregidx.Fregidx rd) f_un_rm_xf_op_D.FCVT_D_LU) (exec (Instr.fcvtOfInt FFmt.d Bool.false Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_xf_op_D.FCVT_D_LU = toSailFcvtOfIntD false true from rfl, execute_F_UN_RM_XF_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_int_to_fp_D_rm hrel hlen rs1 rd rm (fcvtOfIntop .d false true)

theorem exec_fcvtToInt_d_true_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_D (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_D.FCVT_W_D) (exec (Instr.fcvtToInt FFmt.d Bool.true Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_D.FCVT_W_D = toSailFcvtToIntD true false from rfl, execute_F_UN_RM_FX_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_to_int_rm hrel hlen rs1 rd rm (fcvtToIntop .d true false)

theorem exec_fcvtToInt_d_false_false_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_D (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_D.FCVT_WU_D) (exec (Instr.fcvtToInt FFmt.d Bool.false Bool.false rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_D.FCVT_WU_D = toSailFcvtToIntD false false from rfl, execute_F_UN_RM_FX_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_to_int_rm hrel hlen rs1 rd rm (fcvtToIntop .d false false)

theorem exec_fcvtToInt_d_true_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_D (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_D.FCVT_L_D) (exec (Instr.fcvtToInt FFmt.d Bool.true Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_D.FCVT_L_D = toSailFcvtToIntD true true from rfl, execute_F_UN_RM_FX_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_to_int_rm hrel hlen rs1 rd rm (fcvtToIntop .d true true)

theorem exec_fcvtToInt_d_false_true_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rm : rounding_mode) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_RM_FX_TYPE_D (fregidx.Fregidx rs1) rm (regidx.Regidx rd) f_un_rm_fx_op_D.FCVT_LU_D) (exec (Instr.fcvtToInt FFmt.d Bool.false Bool.true rd rs1 (encdec_rounding_mode_forwards rm)) len u) len u σ := by
  rw [show f_un_rm_fx_op_D.FCVT_LU_D = toSailFcvtToIntD false true from rfl, execute_F_UN_RM_FX_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_to_int_rm hrel hlen rs1 rd rm (fcvtToIntop .d false true)

theorem exec_fsgnj_sgnj_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_F_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_f_op_D.FSGNJ_D) (exec (Instr.fsgnj SgnOp.sgnj FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [execute_FSGNJ_D_eq]
  exact execEquiv_of_skeleton_fp_D_binary hrel hlen rs2 rs1 rd (fsgnjop .sgnj .d)

theorem exec_fsgnj_sgnjn_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_F_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_f_op_D.FSGNJN_D) (exec (Instr.fsgnj SgnOp.sgnjn FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [execute_FSGNJN_D_eq]
  exact execEquiv_of_skeleton_fp_D_binary hrel hlen rs2 rs1 rd (fsgnjop .sgnjn .d)

theorem exec_fsgnj_sgnjx_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_F_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_f_op_D.FSGNJX_D) (exec (Instr.fsgnj SgnOp.sgnjx FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [execute_FSGNJX_D_eq]
  exact execEquiv_of_skeleton_fp_D_binary hrel hlen rs2 rs1 rd (fsgnjop .sgnjx .d)

theorem exec_fminmax_false_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_F_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_f_op_D.FMIN_D) (exec (Instr.fminmax Bool.false FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [execute_FMIN_D_eq]
  exact execEquiv_of_skeleton_fp_D_binary_flags hrel hlen rs2 rs1 rd (fminmaxop false .d)

theorem exec_fminmax_true_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_F_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (fregidx.Fregidx rd) f_bin_f_op_D.FMAX_D) (exec (Instr.fminmax Bool.true FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [execute_FMAX_D_eq]
  exact execEquiv_of_skeleton_fp_D_binary_flags hrel hlen rs2 rs1 rd (fminmaxop true .d)

theorem exec_fcmp_feq_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_X_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (regidx.Regidx rd) f_bin_x_op_D.FEQ_D) (exec (Instr.fcmp FCmpOp.feq FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [show f_bin_x_op_D.FEQ_D = toSailFCmpOpD .feq from rfl, execute_F_BIN_X_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_cmp hrel hlen rs2 rs1 rd (fcmpop .feq .d)

theorem exec_fcmp_flt_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_X_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (regidx.Regidx rd) f_bin_x_op_D.FLT_D) (exec (Instr.fcmp FCmpOp.flt FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [show f_bin_x_op_D.FLT_D = toSailFCmpOpD .flt from rfl, execute_F_BIN_X_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_cmp hrel hlen rs2 rs1 rd (fcmpop .flt .d)

theorem exec_fcmp_fle_d_equiv (hfp : FPAxiomsEq) (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_BIN_X_TYPE_D (fregidx.Fregidx rs2) (fregidx.Fregidx rs1) (regidx.Regidx rd) f_bin_x_op_D.FLE_D) (exec (Instr.fcmp FCmpOp.fle FFmt.d rd rs1 rs2) len u) len u σ := by
  rw [show f_bin_x_op_D.FLE_D = toSailFCmpOpD .fle from rfl, execute_F_BIN_X_TYPE_D_eq hfp]
  exact execEquiv_of_skeleton_fp_D_cmp hrel hlen rs2 rs1 rd (fcmpop .fle .d)

theorem exec_fclass_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_X_TYPE_D (fregidx.Fregidx rs1) (regidx.Regidx rd) f_un_x_op_D.FCLASS_D) (exec (Instr.fclass FFmt.d rd rs1) len u) len u σ := by
  rw [execute_FCLASS_D_eq]
  exact execEquiv_of_skeleton_fp_D_to_x hrel hlen rs1 rd (fclassop .d)

theorem exec_fmvToInt_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_X_TYPE_D (fregidx.Fregidx rs1) (regidx.Regidx rd) f_un_x_op_D.FMV_X_D) (exec (Instr.fmvToInt FFmt.d rd rs1) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (u.getF rs1)
  have hact : (execute_F_UN_X_TYPE_D (.Fregidx rs1) (.Regidx rd) .FMV_X_D).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_F_UN_X_TYPE_D
    dsimp only
    simp only [xlen_ge_64, flen_ge_64, Bool.and_self, LeanRV64D.assert,
      Sail.ConcurrencyInterfaceV1.PreSail.assert, ↓reduceIte, pure_bind]
    rw [sailM_bind_run _ _ _ (hrel1.freg_eq rs1)]
    change (do wX_bits (.Regidx rd) (sign_extend (m := 64) (Sail.BitVec.extractLsb (u.getF rs1) 63 0)); pure RETIRE_SUCCESS).run _ = _
    rw [fmv_x_d_pure_eq]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hret := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  have hpc : (u.setX rd (u.getF rs1)).pc = u.pc := by simp [State.setX]; split <;> rfl
  simp only [exec, State.next, hpc]
  exact hret

theorem exec_fmvOfInt_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_F_UN_F_TYPE_D (regidx.Regidx rs1) (fregidx.Fregidx rd) f_un_f_op_D.FMV_D_X) (exec (Instr.fmvOfInt FFmt.d rd rs1) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wF_bits_run rd (u.getX rs1)
  have hact : (execute_F_UN_F_TYPE_D (.Regidx rs1) (.Fregidx rd) .FMV_D_X).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold execute_F_UN_F_TYPE_D
    simp only [xlen_ge_64, flen_ge_64, Bool.and_self, LeanRV64D.assert,
      Sail.ConcurrencyInterfaceV1.PreSail.assert, ↓reduceIte, pure_bind]
    rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
    change (do wF_bits (.Fregidx rd) (nan_box (n := 64) (Sail.BitVec.extractLsb (u.getX rs1) 63 0)); pure RETIRE_SUCCESS).run _ = _
    rw [fmv_d_x_pure_eq]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  exact execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2

theorem exec_fma_reserved_rm_equiv (op : FmaOp) (fmt : FFmt) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rs3 : Reg) (rm : BitVec 3) (raw : BitVec 32) (hrm : Or (Eq rm (BitVec.ofNat 3 5)) (Eq rm (BitVec.ofNat 3 6))) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_ILLEGAL raw)) (exec (Instr.fma op fmt rd rs1 rs2 rs3 rm) len u) len u σ := by
  rcases hrm with rfl | rfl <;>
    exact execEquiv_of_illegal hrel rfl (hrel.setSailReg_nextPC (u.pc + len))

theorem exec_fbin_reserved_rm_equiv (op : FBinOp) (fmt : FFmt) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (rm : BitVec 3) (raw : BitVec 32) (hrm : Or (Eq rm (BitVec.ofNat 3 5)) (Eq rm (BitVec.ofNat 3 6))) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_ILLEGAL raw)) (exec (Instr.fbin op fmt rd rs1 rs2 rm) len u) len u σ := by
  rcases hrm with rfl | rfl <;>
    exact execEquiv_of_illegal hrel rfl (hrel.setSailReg_nextPC (u.pc + len))

theorem exec_fsqrt_reserved_rm_equiv (fmt : FFmt) (rd : Reg) (rs1 : Reg) (rm : BitVec 3) (raw : BitVec 32) (hrm : Or (Eq rm (BitVec.ofNat 3 5)) (Eq rm (BitVec.ofNat 3 6))) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_ILLEGAL raw)) (exec (Instr.fsqrt fmt rd rs1 rm) len u) len u σ := by
  rcases hrm with rfl | rfl <;>
    exact execEquiv_of_illegal hrel rfl (hrel.setSailReg_nextPC (u.pc + len))

theorem exec_fcvtFF_reserved_rm_equiv (dst : FFmt) (src : FFmt) (rd : Reg) (rs1 : Reg) (rm : BitVec 3) (raw : BitVec 32) (hwf : Eq dst src → False) (hrm : Or (Eq rm (BitVec.ofNat 3 5)) (Eq rm (BitVec.ofNat 3 6))) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_ILLEGAL raw)) (exec (Instr.fcvtFF dst src rd rs1 rm) len u) len u σ := by
  rcases hrm with rfl | rfl <;>
    exact execEquiv_of_illegal hrel rfl (hrel.setSailReg_nextPC (u.pc + len))

theorem exec_fcvtToInt_reserved_rm_equiv (fmt : FFmt) (signed : Bool) (long : Bool) (rd : Reg) (rs1 : Reg) (rm : BitVec 3) (raw : BitVec 32) (hrm : Or (Eq rm (BitVec.ofNat 3 5)) (Eq rm (BitVec.ofNat 3 6))) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_ILLEGAL raw)) (exec (Instr.fcvtToInt fmt signed long rd rs1 rm) len u) len u σ := by
  rcases hrm with rfl | rfl <;>
    exact execEquiv_of_illegal hrel rfl (hrel.setSailReg_nextPC (u.pc + len))

theorem exec_fcvtOfInt_reserved_rm_equiv (fmt : FFmt) (signed : Bool) (long : Bool) (rd : Reg) (rs1 : Reg) (rm : BitVec 3) (raw : BitVec 32) (hrm : Or (Eq rm (BitVec.ofNat 3 5)) (Eq rm (BitVec.ofNat 3 6))) (len : BitVec 64) (hlen : ValidInstrLen len) (u : State) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (Pure.pure (execute_ILLEGAL raw)) (exec (Instr.fcvtOfInt fmt signed long rd rs1 rm) len u) len u σ := by
  rcases hrm with rfl | rfl <;>
    exact execEquiv_of_illegal hrel rfl (hrel.setSailReg_nextPC (u.pc + len))

end RV64.User.SailEquiv
