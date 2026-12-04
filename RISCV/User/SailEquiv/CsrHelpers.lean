import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.MemHelpers
import RISCV.User.SailEquiv.Csr

/-!
# CSR and floating-point status (`fcsr` / `mstatus.FS`) `StateRel` helpers

Provides `StateRel` preservation lemmas for:
- `setSailReg σ .mstatus ms'`
- `setSailReg σ .fcsr ((frm' ++ fflags').setWidth 32)`
- `dirty_fd_context_if_present ()`
- `accrue_fflags flags`
- `write_fcsr frm fflags`
-/

noncomputable section

namespace RV64.User.SailEquiv

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-! ## `StateRel` preservation for `mstatus` and `fcsr` updates -/

theorem StateRel.setSailReg_mstatus {u : State} {σ : SailState} (h : StateRel u σ)
    (ms' : BitVec 64)
    (hfs : (_get_Mstatus_FS ms' != 0b00#2) = true)
    (hvs : _get_Mstatus_VS ms' = 0b00#2)
    (hmprv : _get_Mstatus_MPRV ms' = 0#1)
    (hsxl : _get_Mstatus_SXL ms' = 2#2)
    (huxl : _get_Mstatus_UXL ms' = 2#2) :
    StateRel u (setSailReg σ .mstatus ms') where
  regs_populated r := setSailReg_isSome σ .mstatus r ms' (h.regs_populated r)
  pc_eq          := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pc_eq
  pc_aligned     := h.pc_aligned
  xreg_eq i      := rX_bits_setSailReg_of_not_isXReg σ .mstatus ms' rfl i (h.xreg_eq i)
  freg_eq i      := rF_bits_setSailReg_of_not_isFReg σ .mstatus ms' rfl i (h.freg_eq i)
  fcsr_eq        := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.fcsr_eq
  mem_eq a       := h.mem_eq a
  hart_active    := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.hart_active
  priv_user      := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.priv_user
  misa_eq        := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.misa_eq
  mstatus_ok     := ⟨ms', setSailReg_get?_self σ .mstatus ms', hfs, hvs, hmprv, hsxl, huxl⟩
  satp_eq        := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.satp_eq
  menvcfg_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.menvcfg_eq
  senvcfg_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.senvcfg_eq
  mseccfg_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mseccfg_eq
  mcounteren_eq  := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mcounteren_eq
  mstateen0_eq   := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mstateen0_eq
  elp_eq         := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.elp_eq
  mie_eq         := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mie_eq
  htif_off       := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.htif_off
  pma_eq         := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pma_eq
  pmpcfg_eq      := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pmpcfg_eq
  pmpaddr_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pmpaddr_eq

theorem StateRel.setSailReg_fcsr {u : State} {σ : SailState} (h : StateRel u σ)
    (frm' : BitVec 3) (fflags' : BitVec 5) :
    StateRel { u with frm := frm', fflags := fflags' }
      (setSailReg σ .fcsr ((frm' ++ fflags').setWidth 32)) where
  regs_populated r := setSailReg_isSome σ .fcsr r _ (h.regs_populated r)
  pc_eq          := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pc_eq
  pc_aligned     := h.pc_aligned
  xreg_eq i      := rX_bits_setSailReg_of_not_isXReg σ .fcsr _ rfl i (h.xreg_eq i)
  freg_eq i      := rF_bits_setSailReg_of_not_isFReg σ .fcsr _ rfl i (h.freg_eq i)
  fcsr_eq        := setSailReg_get?_self σ .fcsr _
  mem_eq a       := h.mem_eq a
  hart_active    := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.hart_active
  priv_user      := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.priv_user
  misa_eq        := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.misa_eq
  mstatus_ok     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mstatus_ok
  satp_eq        := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.satp_eq
  menvcfg_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.menvcfg_eq
  senvcfg_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.senvcfg_eq
  mseccfg_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mseccfg_eq
  mcounteren_eq  := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mcounteren_eq
  mstateen0_eq   := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mstateen0_eq
  elp_eq         := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.elp_eq
  mie_eq         := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.mie_eq
  htif_off       := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.htif_off
  pma_eq         := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pma_eq
  pmpcfg_eq      := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pmpcfg_eq
  pmpaddr_eq     := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pmpaddr_eq

/-! ## `dirty_fd_context_if_present`, `accrue_fflags`, and `write_fcsr` -/

private theorem dirty_mstatus_ok (ms : BitVec 64)
    (hvs : _get_Mstatus_VS ms = 0b00#2) (hmprv : _get_Mstatus_MPRV ms = 0#1)
    (hsxl : _get_Mstatus_SXL ms = 2#2) (huxl : _get_Mstatus_UXL ms = 2#2) :
    let ms1 := Sail.BitVec.updateSubrange ms 14 13 (extStatus_map_forwards ExtStatus.Dirty)
    let ms2 := Sail.BitVec.updateSubrange ms1 63 63 1#1
    (_get_Mstatus_FS ms2 != 0b00#2) = true ∧
    _get_Mstatus_VS ms2 = 0b00#2 ∧
    _get_Mstatus_MPRV ms2 = 0#1 ∧
    _get_Mstatus_SXL ms2 = 2#2 ∧
    _get_Mstatus_UXL ms2 = 2#2 := by
  dsimp only
  simp only [_get_Mstatus_FS, _get_Mstatus_VS, _get_Mstatus_MPRV, _get_Mstatus_SXL, _get_Mstatus_UXL,
    extStatus_map_forwards, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange'] at hvs hmprv hsxl huxl ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem StateRel.dirty_fd_context_if_present_run {u : State} {σ : SailState} (h : StateRel u σ) :
    ∃ σ', (dirty_fd_context_if_present ()).run σ = .ok () σ' ∧
      StateRel u σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  obtain ⟨ms, hms, _, hvs, hmprv, hsxl, huxl⟩ := h.mstatus_ok
  let ms1 := Sail.BitVec.updateSubrange ms 14 13 (extStatus_map_forwards ExtStatus.Dirty)
  let ms2 := Sail.BitVec.updateSubrange ms1 63 63 1#1
  let σ1 := setSailReg σ .mstatus ms1
  let σ2 := setSailReg σ1 .mstatus ms2
  obtain ⟨hfs', hvs', hmprv', hsxl', huxl'⟩ := dirty_mstatus_ok ms hvs hmprv hsxl huxl
  refine ⟨σ2, ?_, ?_, ?_⟩
  · unfold dirty_fd_context_if_present dirty_fd_context
    simp only [hartSupports, neq_bool, LeanRV64D.assert, PreSail.assert,
      show (!true == false) = true from rfl, ↓reduceIte]
    rw [sailM_bind_run _ _ _ (sailM_pure_run () σ)]
    rw [sailM_bind_run _ _ _ (sailM_pure_run () σ)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
    rw [sailM_bind_run _ _ _ (sailM_writeReg_run .mstatus ms1 σ)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ1 (setSailReg_get?_self σ .mstatus ms1))]
    rw [sailM_bind_run _ _ _ (sailM_writeReg_run .mstatus _ σ1)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus _ (setSailReg_get?_self σ1 .mstatus _))]
    rfl
  · have h1 : StateRel u σ1 := by
      have hms1 : (_get_Mstatus_FS ms1 != 0b00#2) = true ∧ _get_Mstatus_VS ms1 = 0b00#2 ∧
          _get_Mstatus_MPRV ms1 = 0#1 ∧ _get_Mstatus_SXL ms1 = 2#2 ∧ _get_Mstatus_UXL ms1 = 2#2 := by
        dsimp only [ms1]
        simp only [_get_Mstatus_FS, _get_Mstatus_VS, _get_Mstatus_MPRV, _get_Mstatus_SXL,
          _get_Mstatus_UXL, extStatus_map_forwards, Sail.BitVec.extractLsb,
          Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange'] at hvs hmprv hsxl huxl ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide
      exact h.setSailReg_mstatus ms1 hms1.1 hms1.2.1 hms1.2.2.1 hms1.2.2.2.1 hms1.2.2.2.2
    exact h1.setSailReg_mstatus ms2 hfs' hvs' hmprv' hsxl' huxl'
  · rw [setSailReg_get?_ne σ1 .mstatus .nextPC ms2 (by decide),
        setSailReg_get?_ne σ .mstatus .nextPC ms1 (by decide)]

private theorem fcsr_update_fflags (frm : BitVec 3) (fflags fflags' : BitVec 5) :
    Sail.BitVec.updateSubrange ((frm ++ fflags).setWidth 32) 4 0 fflags' =
      (frm ++ fflags').setWidth 32 := by
  unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  bv_decide

private theorem fcsr_update_frm (frm frm' : BitVec 3) (fflags : BitVec 5) :
    Sail.BitVec.updateSubrange ((frm ++ fflags).setWidth 32) 7 5 frm' =
      (frm' ++ fflags).setWidth 32 := by
  unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  bv_decide

private theorem fcsr_get_fflags (frm : BitVec 3) (fflags : BitVec 5) :
    _get_Fcsr_FFLAGS ((frm ++ fflags).setWidth 32) = fflags := by
  unfold _get_Fcsr_FFLAGS Sail.BitVec.extractLsb
  bv_decide

theorem StateRel.accrue_fflags_run {u : State} {σ : SailState} (h : StateRel u σ)
    (flags : BitVec 5) :
    ∃ σ', (accrue_fflags flags).run σ = .ok () σ' ∧
      StateRel { u with fflags := u.fflags ||| flags } σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  let fcsr0 : BitVec 32 := (u.frm ++ u.fflags).setWidth 32
  let new_fflags : BitVec 5 := u.fflags ||| flags
  let fcsr1 : BitVec 32 := (u.frm ++ new_fflags).setWidth 32
  let σ1 := setSailReg σ .fcsr fcsr1
  have hrel1 : StateRel { u with fflags := new_fflags } σ1 := h.setSailReg_fcsr u.frm new_fflags
  have hnpc1 : σ1.regs.get? .nextPC = σ.regs.get? .nextPC :=
    setSailReg_get?_ne σ .fcsr .nextPC fcsr1 (by decide)
  by_cases hchg : (u.fflags != new_fflags) = true
  · obtain ⟨σ2, hdirty, hrel2, hnpc2⟩ := hrel1.dirty_fd_context_if_present_run
    refine ⟨σ2, ?_, hrel2, hnpc2.trans hnpc1⟩
    unfold accrue_fflags
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq)]
    rw [fcsr_get_fflags]
    rw [sailM_bind_run _ _ _ (sailM_pure_run new_fflags σ)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq)]
    rw [fcsr_get_fflags]
    rw [sailM_bind_run _ _ _ (sailM_pure_run (u.fflags != new_fflags) σ)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq)]
    rw [fcsr_update_fflags]
    rw [sailM_bind_run _ _ _ (sailM_writeReg_run .fcsr fcsr1 σ)]
    simp only [fflags_dirty_policy, hchg, ↓reduceIte]
    rw [sailM_bind_run _ _ _ hdirty]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ2 hrel2.fcsr_eq)]
    rw [sailM_bind_run _ _ _ (show (csr_name_write_callback "fflags" _).run σ2 = .ok () σ2 from rfl)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ2 hrel2.fcsr_eq)]
    rfl
  · refine ⟨σ1, ?_, hrel1, hnpc1⟩
    unfold accrue_fflags
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq)]
    rw [fcsr_get_fflags]
    rw [sailM_bind_run _ _ _ (sailM_pure_run new_fflags σ)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq)]
    rw [fcsr_get_fflags]
    rw [sailM_bind_run _ _ _ (sailM_pure_run (u.fflags != new_fflags) σ)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq)]
    rw [fcsr_update_fflags]
    rw [sailM_bind_run _ _ _ (sailM_writeReg_run .fcsr fcsr1 σ)]
    simp only [fflags_dirty_policy, hchg, Bool.false_eq_true, ↓reduceIte]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ1 hrel1.fcsr_eq)]
    rw [sailM_bind_run _ _ _ (show (csr_name_write_callback "fflags" _).run σ1 = .ok () σ1 from rfl)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ1 hrel1.fcsr_eq)]
    rfl

theorem StateRel.write_fcsr_run {u : State} {σ : SailState} (h : StateRel u σ)
    (frm' : BitVec 3) (fflags' : BitVec 5) :
    ∃ σ', (write_fcsr frm' fflags').run σ = .ok () σ' ∧
      StateRel { u with frm := frm', fflags := fflags' } σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  let fcsr1 : BitVec 32 := (frm' ++ u.fflags).setWidth 32
  let σ1 := setSailReg σ .fcsr fcsr1
  have hrel1 : StateRel { u with frm := frm' } σ1 := h.setSailReg_fcsr frm' u.fflags
  let fcsr2 : BitVec 32 := (frm' ++ fflags').setWidth 32
  let σ2 := setSailReg σ1 .fcsr fcsr2
  have hrel2 : StateRel { u with frm := frm', fflags := fflags' } σ2 :=
    hrel1.setSailReg_fcsr frm' fflags'
  obtain ⟨σ3, hdirty, hrel3, hnpc3⟩ := hrel2.dirty_fd_context_if_present_run
  refine ⟨σ3, ?_, hrel3, ?_⟩
  · unfold write_fcsr
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ h.fcsr_eq)]
    rw [fcsr_update_frm]
    rw [sailM_bind_run _ _ _ (sailM_writeReg_run .fcsr fcsr1 σ)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ1 hrel1.fcsr_eq)]
    rw [fcsr_update_fflags]
    rw [sailM_bind_run _ _ _ (sailM_writeReg_run .fcsr fcsr2 σ1)]
    exact hdirty
  · rw [hnpc3, setSailReg_get?_ne σ1 .fcsr .nextPC fcsr2 (by decide),
        setSailReg_get?_ne σ .fcsr .nextPC fcsr1 (by decide)]

end RV64.User.SailEquiv
