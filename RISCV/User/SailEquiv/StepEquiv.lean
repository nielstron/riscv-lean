import RISCV.User.SailEquiv.Generated.ExecRouter
import RISCV.User.SailEquiv.Generated.Decode32
import RISCV.User.SailEquiv.Generated.Decode16
import RISCV.User.SailEquiv.MemHelpers
import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.ControlHelpers

/-!
# End-to-End Single-Step Equivalence (`RV64.User.step` ↔ Sail `run_hart_active`)

Composes instruction fetch, `decode32_equiv` / `decode16_equiv`, and `exec_equiv` into a single
`sorry`-free top-level `step_equiv` theorem whose statement does **not** mention the intermediate
`InstrRel` cut-point. This guarantees in Lean's kernel that all generated leaf statements in
`Generated/` have the exact signatures and postconditions needed for end-to-end machine equivalence.
-/

namespace RV64.User.SailEquiv

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-- Single-level `ExecuteAs` redirection performed by Sail's `run_hart_active`. -/
noncomputable def sailExecuteWithRedirect (si : instruction) : SailM ExecutionResult := do
  match ← execute si with
  | .ExecuteAs other => execute other
  | r => pure r

/-! ## Private `SailME`, interrupt, and instruction-fetch helpers -/

private theorem sailME_run_ok {α : Type} (m : SailME α α) (σ : SailState)
    {a : α} {σ' : SailState} (hm : m.run.run σ = .ok (.ok a) σ') :
    (LeanRV64D.SailME.run m).run σ = .ok a σ' := by
  simp only [LeanRV64D.SailME.run, PreSailME.run, EStateM.run, bind, EStateM.bind, pure,
    ExceptT.run] at hm ⊢
  rw [hm]
  rfl

private theorem exceptT_bind_lift_run {ε α β : Type} (m : SailM α) (f : α → SailME ε β)
    (σ : SailState) {a : α} {σ₁ : SailState} (hm : m.run σ = .ok a σ₁) :
    (ExceptT.run (do let x ← (liftM m : SailME ε α); f x)).run σ =
      (ExceptT.run (f a)).run σ₁ := by
  simp only [ExceptT.run, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    bind, ExceptT.bind, ExceptT.bindCont, Functor.map, EStateM.map, EStateM.bind,
    EStateM.run] at hm ⊢
  rw [hm]

private theorem exceptT_bind_run {ε α β : Type} (m : SailME ε α) (f : α → SailME ε β)
    (σ : SailState) {a : α} {σ₁ : SailState} (hm : (ExceptT.run m).run σ = .ok (.ok a) σ₁) :
    (ExceptT.run (m >>= f)).run σ = (ExceptT.run (f a)).run σ₁ := by
  simp only [ExceptT.run, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind,
    EStateM.run] at hm ⊢
  rw [hm]

private theorem sailME_run_congr {α : Type} {m₁ m₂ : SailME α α} {σ₁ σ₂ : SailState}
    (h : (ExceptT.run m₁).run σ₁ = (ExceptT.run m₂).run σ₂) :
    (LeanRV64D.SailME.run m₁).run σ₁ = (LeanRV64D.SailME.run m₂).run σ₂ := by
  simp only [LeanRV64D.SailME.run, PreSailME.run, EStateM.run, bind, EStateM.bind] at h ⊢
  rw [h]

private theorem read_mip_ok {u : State} {σ : SailState} (hrel : StateRel u σ) :
    ∃ v, (read_mip .IncludePlatformInterrupts).run σ = .ok v σ := by
  obtain ⟨mipv, hmip⟩ := Option.isSome_iff_exists.mp (hrel.regs_populated .mip)
  obtain ⟨meip, hmeip⟩ := Option.isSome_iff_exists.mp (hrel.regs_populated .sig_meip)
  refine ⟨Mk_Minterrupts (mipv ||| _update_Minterrupts_SEI
    (_update_Minterrupts_MEI (Mk_Minterrupts (zeros (n := 64))) meip) 0#1), ?_⟩
  unfold read_mip external_interrupts_pending
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mip σ hmip)]
  rw [sailM_bind_run _ _ _ (by
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .sig_meip σ hmeip)]
    rw [sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rfl)]
  rfl

private theorem dispatchInterrupt_user_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (dispatchInterrupt .User).run σ = .ok none σ := by
  obtain ⟨ms, hms, _⟩ := hrel.mstatus_ok
  obtain ⟨mipv, hmip⟩ := read_mip_ok hrel
  unfold dispatchInterrupt getPendingSet
  rw [sailM_bind_run _ _ _ (by
    rw [sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [sailM_bind_run _ _ _ hmip]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mie σ hrel.mie_eq)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mie σ hrel.mie_eq)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
    have hz : (zeros (n := 64)) = 0#64 := rfl
    rw [hz]
    simp only [BitVec.zero_and, BitVec.and_zero, bne_self_eq_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    rfl)]
  rfl

private theorem is_landing_pad_expected_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (is_landing_pad_expected ()).run σ = .ok false σ := by
  unfold is_landing_pad_expected
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .elp σ hrel.elp_eq)]
  rfl

private theorem is_aligned_paddr_2_of_extract {addr : BitVec 64}
    (h : addr.extractLsb' 0 1 = 0#1) :
    is_aligned_paddr (.Physaddr addr) 2 = true := by
  simp only [is_aligned_paddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, Int.tmod_eq_emod,
    Int.natCast_nonneg, true_or, ↓reduceIte, Int.ofNat_zero, Int.sub_zero, beq_iff_eq]
  have hmod : addr.toNat % 2 = 0 := by
    have : addr % 2#64 = 0#64 := by bv_decide
    have hto := congrArg BitVec.toNat this
    simpa [BitVec.toNat_umod] using hto
  rw [← Int.natCast_emod]
  exact congrArg Nat.cast hmod

private theorem access0_ne_zero_false {addr : BitVec 64} (h : addr.extractLsb' 0 1 = 0#1) :
    (Sail.BitVec.access addr 0 != 0#1) = false := by
  simp [Sail.BitVec.access, GetElem?.getElem!, decidableGetElem?]
  bv_decide

private theorem isRVC_eq_true_of_ne {h : BitVec 16} (hlo : h.extractLsb' 0 2 ≠ 3#2) :
    isRVC h = true := by
  unfold isRVC LeanRV64D.Functions.not Sail.BitVec.extractLsb
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro heq
  apply hlo
  simpa [BitVec.extractLsb] using heq

private theorem isRVC_eq_false_of_eq {h : BitVec 16} (hlo : h.extractLsb' 0 2 = 3#2) :
    isRVC h = false := by
  unfold isRVC LeanRV64D.Functions.not Sail.BitVec.extractLsb
  simp [BitVec.extractLsb, hlo]

private theorem extractLsb_read32_lo (u : State) (addr : BitVec 64) :
    Sail.BitVec.extractLsb (u.read32 addr) 15 0 = u.read16 addr := by
  unfold Sail.BitVec.extractLsb State.read32
  bv_decide

private theorem addInt_2 (x : BitVec 64) : Sail.BitVec.addInt x 2 = x + 2#64 := by
  simp [Sail.BitVec.addInt]

private theorem addInt_4 (x : BitVec 64) : Sail.BitVec.addInt x 4 = x + 4#64 := by
  simp [Sail.BitVec.addInt]

private theorem currentlyEnabled_Ziccif_run (σ : SailState) :
    (currentlyEnabled .Ext_Ziccif).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rfl

private theorem fetch_bytes_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (fetch_start addr : BitVec 64) (width : Nat) (hw : width = 2 ∨ width = 4)
    (hvalid : ValidMemRange addr width)
    (halign : is_aligned_paddr (.Physaddr addr) width = true) :
    (fetch_bytes fetch_start addr width).run σ =
      .ok (.FetchBytes_Success (readMemBytes u addr width)) σ := by
  unfold fetch_bytes
  apply sailME_run_ok
  have hext : ext_fetch_check_pc fetch_start addr = none := rfl
  simp only [hext]
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (translateAddr_run hrel addr (.InstructionFetch ()) rfl)]
    rfl)]
  rw [exceptT_bind_lift_run _ _ σ (mem_read_fetch_run hrel addr width hw hvalid halign)]
  rfl

private theorem fetch_rvc_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (hlo : (u.read16 u.pc).extractLsb' 0 2 ≠ 3#2)
    (hmem : ValidMemRange u.pc 4) :
    (LeanRV64D.Functions.fetch ()).run σ = .ok (.F_RVC (u.read16 u.pc)) σ := by
  unfold LeanRV64D.Functions.fetch
  apply sailME_run_ok
  have hrvfi : get_config_rvfi () = false := rfl
  have hext : ext_fetch_check_pc u.pc u.pc = none := rfl
  have hacc0 := access0_ne_zero_false hrel.pc_aligned
  simp only [hrvfi, Bool.false_eq_true, ↓reduceIte]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  simp only [hext]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  simp only [hacc0, Bool.false_or]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [exceptT_bind_lift_run _ _ σ (currentlyEnabled_Zca_run hrel)]
  simp only [LeanRV64D.Functions.not, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [exceptT_bind_lift_run _ _ σ (currentlyEnabled_Ziccif_run σ)]
  simp only [Bool.and_true]
  cases hal4 : is_aligned_vaddr (.Virtaddr u.pc) 4 with
  | true =>
    simp only [↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    have hfb := fetch_bytes_run hrel u.pc u.pc 4 (Or.inr rfl) hmem hal4
    rw [exceptT_bind_lift_run _ _ σ hfb]
    dsimp only
    rw [readMemBytes_4, BitVec.setWidth_eq, extractLsb_read32_lo, isRVC_eq_true_of_ne hlo]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    have hmem2 : ValidMemRange u.pc 2 := by
      simpa using ValidMemRange.sub hmem (off := 0) (w := 2) (by omega) (by omega)
    have hfb := fetch_bytes_run hrel u.pc u.pc 2 (Or.inl rfl) hmem2
      (is_aligned_paddr_2_of_extract hrel.pc_aligned)
    rw [exceptT_bind_lift_run _ _ σ hfb]
    dsimp only
    rw [readMemBytes_2, BitVec.setWidth_eq, isRVC_eq_true_of_ne hlo]
    rfl

private theorem fetch_base_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (hlo : (u.read16 u.pc).extractLsb' 0 2 = 3#2)
    (hmem : ValidMemRange u.pc 4) :
    (LeanRV64D.Functions.fetch ()).run σ = .ok (.F_Base (u.read16 (u.pc + 2) ++ u.read16 u.pc)) σ := by
  unfold LeanRV64D.Functions.fetch
  apply sailME_run_ok
  have hrvfi : get_config_rvfi () = false := rfl
  have hext : ext_fetch_check_pc u.pc u.pc = none := rfl
  have hacc0 := access0_ne_zero_false hrel.pc_aligned
  simp only [hrvfi, Bool.false_eq_true, ↓reduceIte]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  simp only [hext]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  simp only [hacc0, Bool.false_or]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [exceptT_bind_lift_run _ _ σ (currentlyEnabled_Zca_run hrel)]
  simp only [LeanRV64D.Functions.not, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [exceptT_bind_lift_run _ _ σ (currentlyEnabled_Ziccif_run σ)]
  simp only [Bool.and_true]
  cases hal4 : is_aligned_vaddr (.Virtaddr u.pc) 4 with
  | true =>
    simp only [↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    have hfb := fetch_bytes_run hrel u.pc u.pc 4 (Or.inr rfl) hmem hal4
    rw [exceptT_bind_lift_run _ _ σ hfb]
    dsimp only
    rw [readMemBytes_4, BitVec.setWidth_eq, extractLsb_read32_lo, isRVC_eq_false_of_eq hlo]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    have hmem_lo : ValidMemRange u.pc 2 := by
      simpa using ValidMemRange.sub hmem (off := 0) (w := 2) (by omega) (by omega)
    have hfb_lo := fetch_bytes_run hrel u.pc u.pc 2 (Or.inl rfl) hmem_lo
      (is_aligned_paddr_2_of_extract hrel.pc_aligned)
    rw [exceptT_bind_lift_run _ _ σ hfb_lo]
    dsimp only
    rw [readMemBytes_2, BitVec.setWidth_eq, isRVC_eq_false_of_eq hlo]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [addInt_2]
    have hmem_hi : ValidMemRange (u.pc + 2#64) 2 :=
      ValidMemRange.sub hmem (off := 2) (w := 2) (by omega) (by omega)
    have hal_hi : is_aligned_paddr (.Physaddr (u.pc + 2#64)) 2 = true :=
      is_aligned_paddr_2_of_extract (next_pc_aligned hrel.pc_aligned (Or.inl rfl))
    have hfb_hi := fetch_bytes_run hrel u.pc (u.pc + 2#64) 2 (Or.inl rfl) hmem_hi hal_hi
    rw [exceptT_bind_lift_run _ _ σ hfb_hi]
    dsimp only
    rw [readMemBytes_2, BitVec.setWidth_eq]
    rfl

private theorem sailME_redirect_step_run (si : instruction) (instbits : BitVec 32) (σ : SailState) :
    (LeanRV64D.SailME.run
      (do
        let result ← ((do
          match ← execute si with
          | .ExecuteAs other_inst => execute other_inst
          | result => pure result) : SailME Step ExecutionResult)
        pure (Step.Step_Execute (result, instbits))) >>= fun s =>
      match s with
      | .Step_Execute (res, _) => do
        match res with
        | .Retire_Success () => tick_pc ()
        | _ => pure ()
        pure res
      | _ => throw (.User (.Error_internal_error "unexpected non-execute step"))).run σ =
      (do
        let res ← sailExecuteWithRedirect si
        match res with
        | .Retire_Success () => tick_pc ()
        | _ => pure ()
        pure res).run σ := by
  simp only [LeanRV64D.SailME.run, PreSailME.run, sailExecuteWithRedirect,
    ExceptT.run, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    bind, ExceptT.bind, ExceptT.bindCont, pure, ExceptT.pure,
    Functor.map, EStateM.map, EStateM.bind, EStateM.run]
  cases execute si σ with
  | error e s1 => rfl
  | ok res s1 =>
    cases res with
    | ExecuteAs other =>
      dsimp only [EStateM.map]
      cases execute other s1 with
      | error e s2 => rfl
      | ok res2 s2 => rfl
    | _ => rfl

/-! ## Front-end instruction-fetch statements (`run_hart_active` up to decode) -/

/-- When the halfword at `u.pc` is a 16-bit RVC parcel (`lo[1:0] ≠ 0b11`) and `[u.pc, u.pc + 4)` is
valid RAM (matching Sail's `Ziccif` 4-byte aligned fetch window), Sail's `sailUserStep` fetches
`lo`, decodes it via `ext_decode_compressed`, and executes it at byte length `2`. -/
theorem fetch_rvc_equiv (stepNo : Nat) (u : State) (σ : SailState) (hrel : StateRel u σ)
    (hlo : (u.read16 u.pc).extractLsb' 0 2 ≠ 3#2)
    (hmem : ValidMemRange u.pc 4)
    (si : instruction) (hsd : (ext_decode_compressed (u.read16 u.pc)).run σ = .ok si σ) :
    (sailUserStep stepNo).run σ =
      (sailExec (sailExecuteWithRedirect si) 2#64).run σ := by
  have hrun : (run_hart_active stepNo).run σ =
      (LeanRV64D.SailME.run (do
        let result ← ((do
          match ← execute si with
          | .ExecuteAs other_inst => execute other_inst
          | result => pure result) : SailME Step ExecutionResult)
        pure (Step.Step_Execute (result, zero_extend (m := 32) (u.read16 u.pc))))).run
        (setSailReg σ .nextPC (u.pc + 2#64)) := by
    unfold run_hart_active
    apply sailME_run_congr
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
    rw [exceptT_bind_lift_run _ _ σ (dispatchInterrupt_user_run hrel)]
    rw [exceptT_bind_lift_run _ _ σ (fetch_rvc_run hrel hlo hmem)]
    dsimp only [ext_fetch_hook]
    rw [exceptT_bind_lift_run _ _ σ hsd]
    have hpr : get_config_print_instr () = false := rfl
    simp only [hpr, Bool.false_eq_true, ↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (is_landing_pad_expected_run hrel)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (currentlyEnabled_Zca_run hrel)]
    simp only [↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [addInt_2]
    rw [exceptT_bind_lift_run _ _ σ (sailM_writeReg_run .nextPC (u.pc + 2#64) σ)]
    rfl
  unfold sailUserStep sailExec
  rw [sailM_bind_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [sailM_bind_run _ _ σ (sailM_writeReg_run .nextPC (u.pc + 2#64) σ)]
  simp only [EStateM.run, bind, EStateM.bind] at hrun ⊢
  rw [hrun]
  exact sailME_redirect_step_run si (zero_extend (m := 32) (u.read16 u.pc))
    (setSailReg σ .nextPC (u.pc + 2#64))

/-- When the halfword at `u.pc` has `lo[1:0] = 0b11` and `[u.pc, u.pc + 4)` is valid RAM, Sail's
`sailUserStep` fetches the 32-bit word `hi ++ lo`, decodes it via `ext_decode`, and executes it at
byte length `4`. -/
theorem fetch_base_equiv (stepNo : Nat) (u : State) (σ : SailState) (hrel : StateRel u σ)
    (hlo : (u.read16 u.pc).extractLsb' 0 2 = 3#2)
    (hmem : ValidMemRange u.pc 4)
    (si : instruction)
    (hsd : (ext_decode (u.read16 (u.pc + 2) ++ u.read16 u.pc)).run σ = .ok si σ) :
    (sailUserStep stepNo).run σ =
      (sailExec (sailExecuteWithRedirect si) 4#64).run σ := by
  have hrun : (run_hart_active stepNo).run σ =
      (LeanRV64D.SailME.run (do
        let result ← ((do
          match ← execute si with
          | .ExecuteAs other_inst => execute other_inst
          | result => pure result) : SailME Step ExecutionResult)
        pure (Step.Step_Execute (result,
          zero_extend (m := 32) (u.read16 (u.pc + 2) ++ u.read16 u.pc))))).run
        (setSailReg σ .nextPC (u.pc + 4#64)) := by
    unfold run_hart_active
    apply sailME_run_congr
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
    rw [exceptT_bind_lift_run _ _ σ (dispatchInterrupt_user_run hrel)]
    rw [exceptT_bind_lift_run _ _ σ (fetch_base_run hrel hlo hmem)]
    dsimp only [ext_fetch_hook]
    rw [exceptT_bind_lift_run _ _ σ hsd]
    have hpr : get_config_print_instr () = false := rfl
    simp only [hpr, Bool.false_eq_true, ↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (is_landing_pad_expected_run hrel)]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
    rw [addInt_4]
    rw [exceptT_bind_lift_run _ _ σ (sailM_writeReg_run .nextPC (u.pc + 4#64) σ)]
    rfl
  unfold sailUserStep sailExec
  rw [sailM_bind_run _ _ σ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [sailM_bind_run _ _ σ (sailM_writeReg_run .nextPC (u.pc + 4#64) σ)]
  simp only [EStateM.run, bind, EStateM.bind] at hrun ⊢
  rw [hrun]
  exact sailME_redirect_step_run si (zero_extend (m := 32) (u.read16 (u.pc + 2) ++ u.read16 u.pc))
    (setSailReg σ .nextPC (u.pc + 4#64))

/-! ## Helper: `sailExecuteWithRedirect` agrees with `execute` whenever `ExecEquiv` holds -/

private theorem execOutcomeRel_not_error {u : State} {uRes : RV64.User.Result}
    {e : Sail.Error exception} {σ' : SailState} :
    ¬ ExecOutcomeRel u uRes (.error e σ') := by
  intro h
  cases uRes with
  | ok _ => rcases h with ⟨_, h, _⟩; cases h
  | error ex =>
    cases ex
    · rcases h with ⟨_, _, h, _, _⟩; cases h
    · rcases h with ⟨_, _, h, _, _⟩; cases h
    · rcases h with ⟨_, h, _⟩; cases h
    · rcases h with ⟨_, _, _, h, _, _⟩; cases h

private theorem execOutcomeRel_not_executeAs {u : State} {uRes : RV64.User.Result}
    {other : instruction} {σ' : SailState} :
    ¬ ExecOutcomeRel u uRes (.ok (.ExecuteAs other) σ') := by
  intro h
  cases uRes with
  | ok _ => rcases h with ⟨_, h, _⟩; cases h
  | error ex =>
    cases ex
    · rcases h with ⟨_, _, h, _, _⟩; cases h
    · rcases h with ⟨_, _, h, _, _⟩; cases h
    · rcases h with ⟨_, h, _⟩; cases h
    · rcases h with ⟨_, _, _, h, _, _⟩; cases h

private theorem sailExec_redirect_of_execEquiv {si : instruction} {uRes : RV64.User.Result}
    {len : BitVec 64} {u : State} {σ : SailState}
    (heq : ExecEquiv (execute si) uRes len u σ) :
    ExecEquiv (sailExecuteWithRedirect si) uRes len u σ := by
  unfold ExecEquiv sailExec at heq ⊢
  unfold sailExecuteWithRedirect
  simp only [bind, EStateM.bind, pure, EStateM.run] at heq ⊢
  cases hpc : readReg Register.PC σ with
  | error e s1 =>
    simp only [hpc] at heq
    exact absurd heq execOutcomeRel_not_error
  | ok pc s1 =>
    simp only [hpc] at heq ⊢
    cases hw : writeReg Register.nextPC (pc + len) s1 with
    | error e s2 =>
      simp only [hw] at heq
      exact absurd heq execOutcomeRel_not_error
    | ok _ s2 =>
      simp only [hw] at heq ⊢
      cases hex : execute si s2 with
      | error e s3 =>
        simp only [hex] at heq
        exact absurd heq execOutcomeRel_not_error
      | ok res s3 =>
        simp only [hex] at heq ⊢
        cases res with
        | ExecuteAs other => exact absurd heq execOutcomeRel_not_executeAs
        | _ => exact heq

/-! ## Top-level `step_equiv` (`sorry`-free composition!) -/

/-- **End-to-end single-step equivalence (`sorry`-free):**
For any user state `u` and related Sail state `σ` where `RV64.User.fetch u = some (ui, len)` (with
valid instruction-fetch and data-memory ranges), executing `RV64.User.step u` agrees with Sail's
`sailUserStep` (`run_hart_active` + `tick_pc`). -/
theorem step_equiv (hfp : FPAxiomsEq) (stepNo : Nat)
    (u : State) (hres : ReservationAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (ui : Instr) (len : BitVec 64) (hfetch : RV64.User.fetch u = some (ui, len))
    (hifetch : ValidMemRange u.pc 4) (hdmem : InstrMemValid ui u) :
    ExecOutcomeRel u (RV64.User.step u) ((sailUserStep stepNo).run σ) := by
  have hstep : RV64.User.step u = exec ui len u := by
    simp [RV64.User.step, hfetch]
  rw [hstep]
  unfold RV64.User.fetch at hfetch
  by_cases hlo : (u.read16 u.pc).extractLsb' 0 2 = 3#2
  · simp only [hlo, ↓reduceIte, Option.map_eq_some_iff] at hfetch
    rcases hfetch with ⟨_, hdec32, rfl, rfl⟩
    obtain ⟨_, si, hsd, hrel_i⟩ := decode32_equiv _ ui u hres σ hrel hdec32
    rw [fetch_base_equiv stepNo u σ hrel hlo hifetch si hsd]
    have hexec := exec_equiv hfp ui si hrel_i 4#64 (.inr rfl) u hres σ hrel hdmem
    exact sailExec_redirect_of_execEquiv hexec
  · simp only [hlo, ↓reduceIte, Option.map_eq_some_iff] at hfetch
    rcases hfetch with ⟨_, hdec16, rfl, rfl⟩
    obtain ⟨_, si, hsd, hbranch⟩ := decode16_equiv _ ui u hres σ hrel hdec16
    rw [fetch_rvc_equiv stepNo u σ hrel hlo hifetch si hsd]
    rcases hbranch with ⟨si', hexp, hrel_i⟩ | hrel_i
    · have hred : sailExecuteWithRedirect si = execute si' := by
        simp [sailExecuteWithRedirect, hexp]
      rw [hred]
      exact exec_equiv hfp ui si' hrel_i 2#64 (.inl rfl) u hres σ hrel hdmem
    · have hexec := exec_equiv hfp ui si hrel_i 2#64 (.inl rfl) u hres σ hrel hdmem
      exact sailExec_redirect_of_execEquiv hexec

end RV64.User.SailEquiv
