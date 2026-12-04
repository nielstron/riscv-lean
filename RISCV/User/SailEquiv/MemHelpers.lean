import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.ControlHelpers
import RISCV.User.SailEquiv.Base

/-!
# Memory Subsystem `StateRel` Helpers

Provides `StateRel`-based execution lemmas for Sail's memory subsystem:
- Effective privilege (`effectivePrivilege_run`) and address translation (`translationMode_user_run`,
  `translateAddr_run`)
- PMP & PMA checks (`pmpCheck_user_run`, `pmaCheck_ram_run`, `phys_access_check_ram_run`)
- Cache prefetch (`execute_ZICBOP_run`, `execEquiv_zicbop`)
- RAM reads/writes (`readBytes`, `writeBytes`, `mem_read`, `mem_write_ea`, `mem_write_value`)
- Virtual memory data loads/stores (`vmem_read_data_run`, `vmem_write_data_run`)
- Instruction fetch and atomic/LR/SC memory access helpers (`vmem_read_addr_fetch_run`,
  `vmem_read_addr_amo_run`, `vmem_write_addr_amo_run`, etc.)
-/

noncomputable section

namespace RV64.User.SailEquiv

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-! ## `StateRel` preservation under memory-only updates -/

theorem StateRel.with_mem {u u' : State} {σ σ' : SailState}
    (h : StateRel u σ)
    (hregs : σ'.regs = σ.regs)
    (hpc : u'.pc = u.pc)
    (hx : u'.x = u.x)
    (hf : u'.f = u.f)
    (hfflags : u'.fflags = u.fflags)
    (hfrm : u'.frm = u.frm)
    (hmem : ∀ a : BitVec 64, σ'.mem.get? a.toNat = some (u'.mem a)) :
    StateRel u' σ' where
  regs_populated r := by rw [hregs]; exact h.regs_populated r
  pc_eq          := by rw [hregs, hpc]; exact h.pc_eq
  pc_aligned     := by rw [hpc]; exact h.pc_aligned
  xreg_eq i      := by
    have hget : u'.getX i = u.getX i := by simp [State.getX, hx]
    rw [hget]
    by_cases hi : i = 0#5
    · subst hi; exact rX_bits_zero σ'
    · have h0 := h.xreg_eq i
      rw [rX_bits_ne_zero i hi] at h0 ⊢
      rw [hregs]
      cases hq : σ.regs.get? (xRegOf i) <;> simp_all
  freg_eq i      := by
    have hget : u'.getF i = u.getF i := by simp [State.getF, hf]
    rw [hget]
    have h0 := h.freg_eq i
    rw [rF_bits_eq i] at h0 ⊢
    rw [hregs]
    cases hq : σ.regs.get? (fRegOf i) <;> simp_all
  fcsr_eq        := by rw [hregs, hfflags, hfrm]; exact h.fcsr_eq
  mem_eq         := hmem
  hart_active    := by rw [hregs]; exact h.hart_active
  priv_user      := by rw [hregs]; exact h.priv_user
  misa_eq        := by rw [hregs]; exact h.misa_eq
  mstatus_ok     := by rw [hregs]; exact h.mstatus_ok
  satp_eq        := by rw [hregs]; exact h.satp_eq
  menvcfg_eq     := by rw [hregs]; exact h.menvcfg_eq
  senvcfg_eq     := by rw [hregs]; exact h.senvcfg_eq
  mseccfg_eq     := by rw [hregs]; exact h.mseccfg_eq
  mcounteren_eq  := by rw [hregs]; exact h.mcounteren_eq
  mstateen0_eq   := by rw [hregs]; exact h.mstateen0_eq
  elp_eq         := by rw [hregs]; exact h.elp_eq
  mie_eq         := by rw [hregs]; exact h.mie_eq
  htif_off       := by rw [hregs]; exact h.htif_off
  pma_eq         := by rw [hregs]; exact h.pma_eq
  pmpcfg_eq      := by rw [hregs]; exact h.pmpcfg_eq
  pmpaddr_eq     := by rw [hregs]; exact h.pmpaddr_eq

/-! ## `SailME` stepping helpers -/

private theorem sailME_run_eq {α : Type} (m : SailME α α) (σ : SailState)
    {a : α} {σ' : SailState}
    (hm : m.run.run σ = .ok (.ok a) σ' ∨ m.run.run σ = .ok (.error (.inr a)) σ') :
    (LeanRV64D.SailME.run m).run σ = .ok a σ' := by
  simp only [LeanRV64D.SailME.run, PreSailME.run, EStateM.run, bind, EStateM.bind, pure,
    ExceptT.run] at hm ⊢
  rcases hm with h | h <;> rw [h] <;> rfl

private theorem exceptT_lift_run {ε α : Type} (m : SailM α) (σ : SailState)
    {a : α} {σ₁ : SailState} (hm : m.run σ = .ok a σ₁) :
    (ExceptT.run (liftM m : SailME ε α)).run σ = .ok (.ok a) σ₁ := by
  simp only [ExceptT.run, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    Functor.map, EStateM.map, EStateM.run] at hm ⊢
  rw [hm]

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

private theorem exceptT_bind_throw_run {ε α β : Type} (m : SailME ε α) (f : α → SailME ε β)
    (σ : SailState) {e : Sail.Error exception ⊕ ε} {σ₁ : SailState}
    (hm : (ExceptT.run m).run σ = .ok (.error e) σ₁) :
    (ExceptT.run (m >>= f)).run σ = .ok (.error e) σ₁ := by
  simp only [ExceptT.run, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind,
    EStateM.run] at hm ⊢
  rw [hm]
  rfl

private theorem exceptT_pure_run {ε α : Type} (a : α) (σ : SailState) :
    (ExceptT.run (pure a : SailME ε α)).run σ = .ok (.ok a) σ := rfl

private theorem exceptT_throw_run {ε α : Type} (e : ε) (σ : SailState) :
    (ExceptT.run (LeanRV64D.SailME.throw e : SailME ε α)).run σ = .ok (.error (.inr e)) σ := rfl

private theorem exceptT_lift_pure {ε α β : Type} (a : α) (f : α → SailME ε β) (σ : SailState) :
    (ExceptT.run (do let x ← (liftM (pure a : SailM α) : SailME ε α); f x)).run σ =
      (ExceptT.run (f a)).run σ :=
  exceptT_bind_lift_run (pure a) f σ rfl

private theorem exceptT_lift_assert_true {ε β : Type} (s : String) (f : Unit → SailME ε β)
    (σ : SailState) :
    (ExceptT.run (do let x ← (liftM (LeanRV64D.assert true s) : SailME ε Unit); f x)).run σ =
      (ExceptT.run (f ())).run σ :=
  exceptT_bind_lift_run (LeanRV64D.assert true s) f σ rfl

/-! ## 1. `effectivePrivilege` and 2. `translationMode` -/

theorem effectivePrivilege_run {u : State} {σ : SailState} (_hrel : StateRel u σ)
    (access : MemoryAccessType mem_payload) {ms : BitVec 64}
    (hmprv : _get_Mstatus_MPRV ms = 0#1) :
    (effectivePrivilege access ms .User).run σ = .ok .User σ := by
  simp [effectivePrivilege, hmprv]

theorem effectivePrivilege_state_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (access : MemoryAccessType mem_payload) :
    (do
      let ms ← LeanRV64D.readReg .mstatus
      let priv ← LeanRV64D.readReg .cur_privilege
      effectivePrivilege access ms priv).run σ = .ok .User σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  exact effectivePrivilege_run hrel access hmprv

theorem architecture_supervisor_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (architecture .Supervisor).run σ = .ok .RV64 σ := by
  obtain ⟨ms, hms, _, _, _, hsxl, _⟩ := hrel.mstatus_ok
  unfold architecture
  dsimp only
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (sailM_pure_run (_get_Mstatus_SXL ms) σ)]
  rw [hsxl]
  rfl

theorem translationMode_user_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (translationMode .User).run σ = .ok .Bare σ := by
  unfold translationMode
  have hne : (Privilege.User == Privilege.Machine) = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [sailM_bind_run _ _ _ (architecture_supervisor_run hrel)]
  dsimp only
  have hxlen : (LeanRV64D.Functions.xlen ≥b 64) = true := rfl
  simp only [LeanRV64D.assert, PreSail.assert, hxlen, ↓reduceIte, pure_bind]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .satp σ hrel.satp_eq)]
  rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ)]
  rfl

/-! ## 3. `translateAddr` -/

theorem translateAddr_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (access : MemoryAccessType mem_payload)
    (hss : (is_shadow_stack_access access).run σ = .ok false σ) :
    (translateAddr (.Virtaddr addr) access).run σ =
      .ok (.Ok (.Physaddr addr, .PBMT_PMA, ())) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  unfold translateAddr
  apply sailME_run_eq
  left
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel access hmprv)]
  rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
  rw [exceptT_bind_lift_run _ _ σ hss]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, zero_extend,
    Sail.BitVec.zeroExtend, bits_of_virtaddr, BitVec.setWidth_eq, init_ext_ptw]
  rfl

/-! ## 4. PMP, PMA, `phys_access_check`, and `execute_ZICBOP` -/

private theorem to_bits_64_eq_ofNat (w : Nat) :
    to_bits (l := 64) w = BitVec.ofNat 64 w := by
  simp only [to_bits, get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem to_bits_64_toNat (w : Nat) (hw : w < 2 ^ 64) :
    (to_bits (l := 64) w).toNat = w := by
  rw [to_bits_64_eq_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hw

private theorem pmpReadAddrReg_zero_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (pmpReadAddrReg 0).run σ = .ok 0xFFFFFFFF_FFFFFFFF#64 σ := by
  unfold pmpReadAddrReg
  dsimp only
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .pmpcfg_n σ hrel.pmpcfg_eq)]
  rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .pmpaddr_n σ hrel.pmpaddr_eq)]
  rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ)]
  rfl

private theorem pmpMatchAddr_user_entry0 (addr : BitVec 64) (width : Nat)
    (hw_pos : 0 < width) (hw_lt : width < 2 ^ 64) (σ : SailState) :
    (pmpMatchAddr (.Physaddr addr) (to_bits (l := 64) width) 0x1F#8 0xFFFFFFFF_FFFFFFFF#64
      (zeros (n := 64))).run σ = .ok .PMP_Match σ := by
  unfold pmpMatchAddr
  dsimp only
  have hmatch : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A 0x1F#8) = .NAPOT := rfl
  rw [hmatch]
  have h_mask : (0xFFFFFFFF_FFFFFFFF#64 ^^^ BitVec.addInt 0xFFFFFFFF_FFFFFFFF#64 1) =
      0xFFFFFFFF_FFFFFFFF#64 := by decide
  have h_beg : (0xFFFFFFFF_FFFFFFFF#64 &&&
      Complement.complement 0xFFFFFFFF_FFFFFFFF#64) = 0#64 := by decide
  simp only [h_mask, h_beg, pmpRangeMatch, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast,
    Int.toNat_natCast]
  have h_w : (to_bits (l := 64) width).toNat = width := to_bits_64_toNat width hw_lt
  have h_lt1 : addr.toNat < 2 ^ 64 := addr.isLt
  have h_z : (0#64).toNat = 0 := rfl
  have h_m : (0xFFFFFFFF_FFFFFFFF#64).toNat = 2 ^ 64 - 1 := by decide
  rw [h_w, h_z, h_m]
  have h_c1 : (((addr.toNat : Int) + (width : Int)) ≤b (0 : Int)) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have h_c2 : (((((0 : Int) + (2 ^ 64 - 1 : Nat) + 1) * 4).toNat) ≤b addr.toNat) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have h_c3 : ((0 : Nat) ≤b addr.toNat) = true := by
    simp only [decide_eq_true_eq]; omega
  have h_c4 : (((addr.toNat : Int) + (width : Int)) ≤b
      (((((0 : Int) + (2 ^ 64 - 1 : Nat) + 1) * 4).toNat : Nat) : Int)) = true := by
    simp only [decide_eq_true_eq]; omega
  change (pure (if ((↑addr.toNat + ↑width ≤b (0 : Int)) ||
        (((((0 : Int) + (2 ^ 64 - 1 : Nat) + 1) * 4).toNat) ≤b addr.toNat)) = true
      then pmpAddrMatch.PMP_NoMatch
      else if ((0 ≤b addr.toNat) &&
        (↑addr.toNat + ↑width ≤b (((((0 : Int) + (2 ^ 64 - 1 : Nat) + 1) * 4).toNat : Nat) : Int))) = true
      then pmpAddrMatch.PMP_Match
      else pmpAddrMatch.PMP_PartialMatch) : SailM pmpAddrMatch).run σ = .ok .PMP_Match σ
  simp only [h_c1, h_c2, h_c3, h_c4, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  rfl

theorem pmpCheck_user_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw_pos : 0 < width) (hw_lt : width < 2 ^ 64)
    (access : MemoryAccessType mem_payload)
    (hrwx : (pmpCheckRWX 0x1F#8 access).run σ = .ok true σ) :
    (pmpCheck (.Physaddr addr) width access .User).run σ = .ok none σ := by
  unfold pmpCheck
  apply sailME_run_eq
  right
  have hcnt : (sys_pmp_count == 0) = false := rfl
  simp only [hcnt, Bool.false_eq_true, ↓reduceIte]
  simp only [sys_pmp_count, Int.reduceSub]
  rw [exceptT_bind_throw_run]
  simp only [forIn, ForIn.forIn, ForIn'.forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop]
  have hmem : (0 : Int) ∈ ({ start := 0, stop := 15, step := 1, step_pos := by decide } : IntRange) := by
    decide
  simp only [hmem, ↓reduceDIte]
  have h0gt : ((0 : Int) >b 0) = false := rfl
  simp only [h0gt, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .pmpcfg_n σ hrel.pmpcfg_eq)]
  have hcfg0 : GetElem?.getElem! userPmpCfg (0 : Int) = 0x1F#8 := rfl
  simp only [hcfg0, Int.toNat_zero]
  rw [exceptT_bind_lift_run _ _ σ (pmpReadAddrReg_zero_run hrel)]
  rw [exceptT_bind_lift_run _ _ σ (pmpMatchAddr_user_entry0 addr width hw_pos hw_lt σ)]
  dsimp only
  rw [bind_assoc, exceptT_bind_lift_run _ _ σ hrwx]
  simp only [Bool.true_or, ↓reduceIte]
  exact exceptT_bind_throw_run _ _ σ (exceptT_throw_run none σ)

private theorem zero_extend_bits_of_physaddr (addr : BitVec 64) :
    zero_extend (m := 64) (bits_of_physaddr (.Physaddr addr)) = addr := by
  simp only [zero_extend, Sail.BitVec.zeroExtend, bits_of_physaddr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt addr.isLt

private theorem matching_pma_region_userRam (addr : BitVec 64) (width : Nat)
    (hvalid : addr.toNat + width < 2 ^ 64) :
    matching_pma_region [userRamRegion] (.Physaddr addr) width = some userRamRegion := by
  unfold matching_pma_region matching_pma_region_bits_range
  rw [zero_extend_bits_of_physaddr]
  have hsub : range_subset addr (to_bits (l := 64) width)
      userRamRegion.base userRamRegion.size = true := by
    simp only [range_subset, userRamRegion, to_bits_64_eq_ofNat, BitVec.sub_zero,
      BitVec.zero_add, zopz0zIzJ_u, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast]
    have h1 : addr.toNat < 2 ^ 64 := addr.isLt
    have h2 : (addr + BitVec.ofNat 64 width).toNat = addr.toNat + width := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hw : width % 2 ^ 64 = width := Nat.mod_eq_of_lt (by omega)
      rw [hw]
      exact Nat.mod_eq_of_lt hvalid
    rw [h2]
    have hmax : (0xFFFFFFFF_FFFFFFFF#64).toNat = 2 ^ 64 - 1 := by decide
    rw [hmax]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp [hsub]

def PmaAccessOk (access : MemoryAccessType mem_payload) (width : Nat) (res_or_con : Bool) : Prop :=
  match access with
  | .InstructionFetch () => True
  | .Load .Data => res_or_con = false
  | .Store .Data => res_or_con = false
  | .LoadReserved (_, _, .Data) => res_or_con = true
  | .StoreConditional (_, _, .Data) => res_or_con = true
  | .Atomic (op, _, _, .Data, .Data) => res_or_con = true ∧ (op ≠ .AMOCAS ∨ width ≤ 8)
  | .CacheAccess (.CB_prefetch _) => True
  | _ => False

private theorem pma_allows_atomic_op_ram (op : amoop) (width : Nat) (hop : op ≠ .AMOCAS ∨ width ≤ 8) :
    pma_allows_atomic_op .AMOCASD op width = true := by
  unfold pma_allows_atomic_op
  rcases hop with hne | hle
  · have : (bne op amoop.AMOCAS) = true := by cases op <;> first | exact absurd rfl hne | rfl
    simp [this]
  · have : (width ≤b 8) = true := by simp [hle]
    simp [this]

theorem pmaCheck_ram_aligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hvalid : addr.toNat + width < 2 ^ 64)
    (halign : is_aligned_paddr (.Physaddr addr) width = true)
    (access : MemoryAccessType mem_payload) (res_or_con : Bool)
    (hcan : PmaAccessOk access width res_or_con) :
    (pmaCheck (.Physaddr addr) width access .PBMT_PMA res_or_con).run σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  unfold pmaCheck
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .pma_regions σ hrel.pma_eq)]
    rw [matching_pma_region_userRam addr width hvalid]
    rfl)]
  dsimp only [override_PMA]
  rw [exceptT_bind_run (a := true) (σ₁ := σ) _ _ σ (by
    cases access with
    | InstructionFetch u0 => cases u0; rfl
    | Load p => cases p <;> first | (dsimp [PmaAccessOk] at hcan; subst hcan; rfl) | cases hcan
    | Store p => cases p <;> first | (dsimp [PmaAccessOk] at hcan; subst hcan; rfl) | cases hcan
    | LoadReserved x => rcases x with ⟨_, _, p⟩; cases p <;> first | (dsimp [PmaAccessOk] at hcan; subst hcan; rfl) | cases hcan
    | StoreConditional x => rcases x with ⟨_, _, p⟩; cases p <;> first | (dsimp [PmaAccessOk] at hcan; subst hcan; rfl) | cases hcan
    | Atomic x =>
      rcases x with ⟨op, _, _, rp, wp⟩
      cases rp <;> cases wp <;> try (cases hcan; done)
      rcases hcan with ⟨rfl, hop⟩
      simp only [pma_allows_atomic_op_ram op width hop, Bool.and_true]
      rfl
    | CacheAccess c =>
      cases c with
      | CB_prefetch p => cases p <;> rfl
      | _ => cases hcan)]
  simp only [LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hmag : (mag_pma_check userRamRegion.attributes access (.Physaddr addr) width).run σ =
      .ok (.Ok (.CannotSplit, 0)) σ := by
    unfold mag_pma_check
    have his : ∃ b, (is_mag_applicable_access access width).run σ = .ok b σ := by
      cases access with
      | InstructionFetch _ => exact ⟨false, rfl⟩
      | Load p => cases p <;> first | exact ⟨_, rfl⟩ | cases hcan
      | Store p => cases p <;> first | exact ⟨_, rfl⟩ | cases hcan
      | LoadReserved x => rcases x with ⟨_, _, p⟩; cases p <;> first | exact ⟨false, rfl⟩ | cases hcan
      | StoreConditional x => rcases x with ⟨_, _, p⟩; cases p <;> first | exact ⟨false, rfl⟩ | cases hcan
      | Atomic x => rcases x with ⟨_, _, _, rp, wp⟩; cases rp <;> cases wp <;> first | exact ⟨true, rfl⟩ | cases hcan
      | CacheAccess c => cases c <;> first | exact ⟨false, rfl⟩ | cases hcan
    obtain ⟨b, hb⟩ := his
    rw [sailM_bind_run _ _ _ hb]
    simp [halign]
  dsimp only [userRamRegion] at hmag
  rw [exceptT_bind_lift_run _ _ σ hmag]
  rfl

theorem pmaCheck_ram_load_store_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hvalid : addr.toNat + width < 2 ^ 64)
    (access : MemoryAccessType mem_payload)
    (hacc : access = .Load .Data ∨ access = .Store .Data) :
    (pmaCheck (.Physaddr addr) width access .PBMT_PMA false).run σ =
      .ok (.Ok { splittable := if is_aligned_paddr (.Physaddr addr) width then .CannotSplit else .CanSplit,
                 granule_size_exp := 0 }) σ := by
  by_cases hal : is_aligned_paddr (.Physaddr addr) width = true
  · simp only [hal, ↓reduceIte]
    apply pmaCheck_ram_aligned_run hrel addr width hvalid hal access false
    rcases hacc with rfl | rfl <;> rfl
  · have hal' : is_aligned_paddr (.Physaddr addr) width = false := Bool.eq_false_iff.mpr hal
    simp only [hal', Bool.false_eq_true, ↓reduceIte]
    unfold pmaCheck
    apply sailME_run_eq
    left
    rw [exceptT_bind_run _ _ σ (by
      rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .pma_regions σ hrel.pma_eq)]
      rw [matching_pma_region_userRam addr width hvalid]
      rfl)]
    dsimp only [override_PMA]
    rw [exceptT_bind_run (a := true) (σ₁ := σ) _ _ σ (by rcases hacc with rfl | rfl <;> rfl)]
    simp only [LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmag : (mag_pma_check userRamRegion.attributes access (.Physaddr addr) width).run σ =
        .ok (.Ok (.CanSplit, 0)) σ := by
      rcases hacc with rfl | rfl <;>
        simp [mag_pma_check, is_mag_applicable_access, hal', within_pma_mag, mag_of_pma,
          userRamRegion, pma_misaligned_exception, sys_misaligned_allowed_within_exp, pure_bind]
    dsimp only [userRamRegion] at hmag
    rw [exceptT_bind_lift_run _ _ σ hmag]
    rfl

theorem pmaCheck_amo_misaligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hvalid : addr.toNat + width < 2 ^ 64)
    (hnotal : is_aligned_paddr (.Physaddr addr) width = false)
    (op : amoop) (aq rl : Bool) (hop : op ≠ .AMOCAS ∨ width ≤ 8) :
    (pmaCheck (.Physaddr addr) width (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA true).run σ =
      .ok (.Err (.E_SAMO_Addr_Align ())) σ := by
  unfold pmaCheck
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .pma_regions σ hrel.pma_eq)]
    rw [matching_pma_region_userRam addr width hvalid]
    rfl)]
  dsimp only [override_PMA]
  rw [exceptT_bind_run (a := true) (σ₁ := σ) _ _ σ (by
    simp only [pma_allows_atomic_op_ram op width hop, Bool.and_true]
    rfl)]
  simp only [LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hmag : (mag_pma_check userRamRegion.attributes (.Atomic (op, aq, rl, .Data, .Data))
      (.Physaddr addr) width).run σ = .ok (.Err .AlignmentException) σ := by
    simp [mag_pma_check, is_mag_applicable_access, hnotal, within_pma_mag, mag_of_pma,
      userRamRegion, pma_misaligned_exception, pure_bind]
  dsimp only [userRamRegion] at hmag
  rw [exceptT_bind_lift_run _ _ σ hmag]
  dsimp only
  rw [exceptT_bind_lift_run _ _ σ (by rfl : (alignmentFaultFromAccessType (.Atomic (op, aq, rl, .Data, .Data))).run σ = .ok (.E_SAMO_Addr_Align ()) σ)]
  rfl

theorem phys_access_check_ram_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw_pos : 0 < width) (hvalid : ValidMemRange addr width)
    (halign : is_aligned_paddr (.Physaddr addr) width = true)
    (access : MemoryAccessType mem_payload) (res : Bool)
    (hrwx : (pmpCheckRWX 0x1F#8 access).run σ = .ok true σ)
    (hcan : PmaAccessOk access width res) :
    (phys_access_check access .PBMT_PMA .User (.Physaddr addr) width res).run σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  unfold phys_access_check
  have hw_lt : width < 2 ^ 64 := by have := hvalid.1; omega
  rw [sailM_bind_run _ _ _ (pmpCheck_user_run hrel addr width hw_pos hw_lt access hrwx)]
  exact pmaCheck_ram_aligned_run hrel addr width hvalid.1 halign access res hcan

theorem check_pma_with_pmp_priority_ram_aligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hvalid : addr.toNat + width < 2 ^ 64)
    (halign : is_aligned_paddr (.Physaddr addr) width = true)
    (access : MemoryAccessType mem_payload) (res : Bool)
    (hcan : PmaAccessOk access width res) :
    (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width res).run σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) σ := by
  unfold check_pma_with_pmp_priority
  rw [sailM_bind_run _ _ _ (pmaCheck_ram_aligned_run hrel addr width hvalid halign access res hcan)]
  rfl

theorem check_pma_with_pmp_priority_ram_load_store_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hvalid : addr.toNat + width < 2 ^ 64)
    (access : MemoryAccessType mem_payload)
    (hacc : access = .Load .Data ∨ access = .Store .Data) :
    (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width false).run σ =
      .ok (.Ok { splittable := if is_aligned_paddr (.Physaddr addr) width then .CannotSplit else .CanSplit,
                 granule_size_exp := 0 }) σ := by
  unfold check_pma_with_pmp_priority
  rw [sailM_bind_run _ _ _ (pmaCheck_ram_load_store_run hrel addr width hvalid access hacc)]
  rfl

/-! ## `get_transformed_data_addr` and `execute_ZICBOP` -/

private theorem get_pmlen_user_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (access : MemoryAccessType mem_payload) :
    (get_pmlen access .User).run σ = .ok 0 σ := by
  obtain ⟨ms, hms, _, _, _, _, _⟩ := hrel.mstatus_ok
  unfold get_pmlen is_pmm_applicable
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ)]
  cases ((bne access (.InstructionFetch ())) && ((bne access (.Load .PageTableEntry)) &&
      ((bne access (.Store .PageTableEntry)) &&
        (((Privilege.User == Privilege.Machine) || ((_get_Mstatus_MXR ms) == 0#1)) &&
          (LeanRV64D.Functions.xlen == 64)))))
  · rfl
  · simp only [↓reduceIte, get_pmm]
    rw [bind_assoc, sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .menvcfg σ hrel.menvcfg_eq)]
    rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ)]
    rfl

theorem transform_effective_address_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (access : MemoryAccessType mem_payload) :
    (transform_effective_address (.Virtaddr addr) access).run σ = .ok (.Virtaddr addr) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  unfold transform_effective_address
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [sailM_bind_run _ _ _ (effectivePrivilege_run hrel access hmprv)]
  rw [sailM_bind_run _ _ _ (get_pmlen_user_run hrel access)]
  rw [sailM_bind_run _ _ _ (translationMode_user_run hrel)]
  simp only [pm_transform_PA, zero_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.extractLsb, LeanRV64D.Functions.xlen]
  have hident : BitVec.setWidth 64 (BitVec.extractLsb' 0 64 addr) = addr := by bv_decide
  exact congrArg (fun x => EStateM.Result.ok (virtaddr.Virtaddr x) σ) hident

theorem get_transformed_data_addr_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64) (access : MemoryAccessType mem_payload) (width : Nat) :
    (get_transformed_data_addr (.Regidx rs1) offset access width).run σ =
      .ok (.Ext_DataAddr_OK (.Virtaddr (u.getX rs1 + offset))) σ := by
  unfold get_transformed_data_addr ext_data_get_addr
  rw [bind_assoc, sailM_bind_run _ _ _ (hrel.xreg_eq rs1)]
  simp only [pure_bind]
  rw [sailM_bind_run _ _ _ (transform_effective_address_run hrel (u.getX rs1 + offset) access)]
  rfl

theorem phys_access_check_prefetch_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (cbop : cbop_zicbop)
    (halign : is_aligned_paddr (.Physaddr addr) 64 = true) :
    ∃ r, (phys_access_check (.CacheAccess (.CB_prefetch cbop)) .PBMT_PMA .User
      (.Physaddr addr) 64 false).run σ = .ok r σ := by
  unfold phys_access_check
  have hrwx : (pmpCheckRWX 0x1F#8 (.CacheAccess (.CB_prefetch cbop))).run σ = .ok true σ := by
    cases cbop <;> rfl
  rw [sailM_bind_run _ _ _ (pmpCheck_user_run hrel addr 64 (by omega) (by decide) _ hrwx)]
  by_cases hvalid : addr.toNat + 64 < 2 ^ 64
  · exact ⟨_, pmaCheck_ram_aligned_run hrel addr 64 hvalid halign _ false trivial⟩
  · -- Out of [0, 2^64-1) RAM range: `matching_pma_region` returns `none` and `pmaCheck` throws `Err`
    have haf : ∃ e, (accessFaultFromAccessType (.CacheAccess (.CB_prefetch cbop))).run σ = .ok e σ := by
      cases cbop <;> exact ⟨_, rfl⟩
    obtain ⟨e, he⟩ := haf
    refine ⟨.Err e, ?_⟩
    unfold pmaCheck
    apply sailME_run_eq _ σ
    right
    rw [exceptT_bind_throw_run]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .pma_regions σ hrel.pma_eq)]
    have hnone : matching_pma_region [userRamRegion] (.Physaddr addr) 64 = none := by
      unfold matching_pma_region matching_pma_region_bits_range
      rw [zero_extend_bits_of_physaddr]
      have hsub : range_subset addr (to_bits (l := 64) 64)
          userRamRegion.base userRamRegion.size = false := by
        simp only [range_subset, userRamRegion, to_bits_64_eq_ofNat, BitVec.sub_zero,
          BitVec.zero_add, zopz0zIzJ_u, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast]
        have h1 : addr.toNat < 2 ^ 64 := addr.isLt
        have hwrap : (addr + BitVec.ofNat 64 64).toNat = addr.toNat + 64 - 2 ^ 64 := by
          rw [BitVec.toNat_add]
          have h64 : (BitVec.ofNat 64 64).toNat = 64 := rfl
          rw [h64]
          have : addr.toNat + 64 < 2 * 2 ^ 64 := by omega
          omega
        rw [hwrap]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; right; omega
      simp [hsub, matching_pma_region_bits_range]
    rw [hnone]
    dsimp only
    rw [exceptT_bind_lift_run _ _ σ he]
    simp only [pure_bind]
    exact exceptT_throw_run _ σ

theorem execute_ZICBOP_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (cbop : cbop_zicbop) (rs1 : BitVec 5) (offset : BitVec 12) :
    (execute_ZICBOP cbop (.Regidx rs1) offset).run σ = .ok RETIRE_SUCCESS σ := by
  unfold execute_ZICBOP
  rw [sailM_bind_run _ _ _ (hrel.xreg_eq rs1)]
  dsimp only [plat_cache_block_size_exp]
  rw [sailM_bind_run _ _ _ (get_transformed_data_addr_run hrel rs1 _ _ _)]
  dsimp only
  have hss : (is_shadow_stack_access (.CacheAccess (.CB_prefetch cbop))).run σ = .ok false σ := rfl
  rw [bind_assoc, sailM_bind_run _ _ _ (translateAddr_run hrel _ _ hss)]
  dsimp only
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [bind_assoc, sailM_bind_run _ _ _ (effectivePrivilege_run hrel _ hmprv)]
  have hcb_align : is_aligned_paddr
      (.Physaddr (u.getX rs1 + (((u.getX rs1 + sign_extend (m := 64) offset) &&&
        Complement.complement (zero_extend (m := 64) (ones (n := 6)))) - u.getX rs1))) 64 = true := by
    have hsimp : u.getX rs1 + (((u.getX rs1 + sign_extend (m := 64) offset) &&&
        Complement.complement (zero_extend (m := 64) (ones (n := 6)))) - u.getX rs1) =
        (u.getX rs1 + sign_extend (m := 64) offset) &&& ~~~63#64 := by
      simp only [zero_extend, Sail.BitVec.zeroExtend, ones, sail_ones, Complement.complement,
        BitVec.zero_eq]
      bv_decide
    rw [hsimp]
    simp only [is_aligned_paddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, Int.tmod_eq_emod,
      Int.natCast_nonneg, true_or, ↓reduceIte, Int.ofNat_zero, Int.sub_zero, beq_iff_eq]
    have hmod : (((u.getX rs1 + sign_extend (m := 64) offset) &&& ~~~63#64).toNat) % 64 = 0 := by
      have : (((u.getX rs1 + sign_extend (m := 64) offset) &&& ~~~63#64) % 64#64) = 0#64 := by
        bv_decide
      have hto := congrArg BitVec.toNat this
      simpa [BitVec.toNat_umod] using hto
    rw [← Int.natCast_emod]
    exact congrArg Nat.cast hmod
  obtain ⟨r, hr⟩ := phys_access_check_prefetch_run hrel _ cbop hcb_align
  rw [bind_assoc]
  rw [sailM_bind_run _ _ _ (by exact hr)]
  cases r <;> rfl

theorem execEquiv_zicbop {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (cbop : cbop_zicbop) (rs1 : BitVec 5) (offset : BitVec 12) :
    ExecEquiv (execute_ZICBOP cbop (.Regidx rs1) offset) (.ok (u.next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  exact execEquiv_of_retire hrel (execute_ZICBOP_run hrel1 cbop rs1 offset)
    (setSailReg_get?_self _ .nextPC _) (next_pc_aligned hrel.pc_aligned hlen) hrel1

/-! ## 5. MMIO exclusion and byte-level RAM read/write -/

theorem ValidMemRange.sub {addr : BitVec 64} {width off w : Nat}
    (h : ValidMemRange addr width) (hw : 0 < w) (hsub : off + w ≤ width) :
    ValidMemRange (addr + BitVec.ofNat 64 off) w := by
  rcases h with ⟨h1, h2, h3⟩
  have hadd : (addr + BitVec.ofNat 64 off).toNat = addr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hoff : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    rw [hoff]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [ValidMemRange, hadd]
  refine ⟨by omega, ?_, ?_⟩
  · rcases h2 with h2 | h2
    · left; omega
    · right; omega
  · rcases h3 with h3 | h3
    · left; omega
    · right; omega

private theorem within_clint_false {addr : BitVec 64} {width : Nat}
    (hvalid : ValidMemRange addr width) (hw : 0 < width) (σ : SailState) :
    (within_clint (.Physaddr addr) width).run σ = .ok false σ := by
  unfold within_clint
  have hclint : plat_have_clint = true := rfl
  have hbase : (plat_clint_base).toNat = 0x0200_0000 := by decide
  have hsize : (plat_clint_size).toNat = 0x000C_0000 := by decide
  simp only [hclint, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, hbase, hsize]
  have hdisj := hvalid.2.1
  have hfalse : (((0x0200_0000 : Int) ≤b (addr.toNat : Int)) &&
      (((addr.toNat : Int) + (width : Int)) ≤b ((0x0200_0000 : Int) + (0x000C_0000 : Int)))) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases hdisj with h | h
    · left; omega
    · right; omega
  change (pure (((0x0200_0000 : Int) ≤b (addr.toNat : Int)) &&
      (((addr.toNat : Int) + (width : Int)) ≤b ((0x0200_0000 : Int) + (0x000C_0000 : Int)))) : SailM Bool).run σ =
    .ok false σ
  rw [hfalse]
  rfl

private theorem within_sig_false {addr : BitVec 64} {width : Nat}
    (hvalid : ValidMemRange addr width) (hw : 0 < width) (σ : SailState) :
    (within_sig (.Physaddr addr) width).run σ = .ok false σ := by
  unfold within_sig
  have hsig : plat_have_sig = true := rfl
  have hbase : (plat_sig_base).toNat = 0x0C00_0000 := by decide
  have hsize : (plat_sig_size).toNat = 0x20 := by decide
  simp only [hsig, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, hbase, hsize]
  have hdisj := hvalid.2.2
  have hfalse : (((0x0C00_0000 : Int) ≤b (addr.toNat : Int)) &&
      (((addr.toNat : Int) + (width : Int)) ≤b ((0x0C00_0000 : Int) + (0x20 : Int)))) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases hdisj with h | h
    · left; omega
    · right; omega
  change (pure (((0x0C00_0000 : Int) ≤b (addr.toNat : Int)) &&
      (((addr.toNat : Int) + (width : Int)) ≤b ((0x0C00_0000 : Int) + (0x20 : Int)))) : SailM Bool).run σ =
    .ok false σ
  rw [hfalse]
  rfl

private theorem within_htif_writable_false {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) :
    (within_htif_writable (.Physaddr addr) width).run σ = .ok false σ := by
  unfold within_htif_writable
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .htif_tohost_base σ hrel.htif_off)]
  rfl

theorem within_mmio_readable_false {u : State} {σ : SailState} (hrel : StateRel u σ)
    {addr : BitVec 64} {width : Nat} (hvalid : ValidMemRange addr width) (hw : 0 < width) :
    (within_mmio_readable (.Physaddr addr) width).run σ = .ok false σ := by
  unfold within_mmio_readable
  have hrvfi : get_config_rvfi () = false := rfl
  simp only [hrvfi, Bool.false_eq_true, ↓reduceIte]
  rw [sailM_bind_run _ _ _ (by exact within_clint_false hvalid hw σ)]
  rw [sailM_bind_run _ _ _ (by exact within_sig_false hvalid hw σ)]
  rw [sailM_bind_run _ _ _ (by exact within_htif_writable_false hrel addr width)]
  rfl

theorem within_mmio_writable_false {u : State} {σ : SailState} (hrel : StateRel u σ)
    {addr : BitVec 64} {width : Nat} (hvalid : ValidMemRange addr width) (hw : 0 < width) :
    (within_mmio_writable (.Physaddr addr) width).run σ = .ok false σ := by
  unfold within_mmio_writable
  have hrvfi : get_config_rvfi () = false := rfl
  simp only [hrvfi, Bool.false_eq_true, ↓reduceIte]
  rw [sailM_bind_run _ _ _ (by exact within_clint_false hvalid hw σ)]
  rw [sailM_bind_run _ _ _ (by exact within_sig_false hvalid hw σ)]
  rw [sailM_bind_run _ _ _ (by exact within_htif_writable_false hrel addr width)]
  rfl

/-- Little-endian `n`-byte read from `u.mem` starting at `addr`, matching `PreSail.readBytes`. -/
def readMemBytes (u : State) (addr : BitVec 64) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | 1 => u.mem addr
  | n + 1 =>
    have h : 8 * n + 8 = 8 * (n + 1) := by omega
    h ▸ ((readMemBytes u (addr + 1#64) n).append (u.mem addr))

theorem readMemBytes_1 (u : State) (addr : BitVec 64) :
    readMemBytes u addr 1 = u.read8 addr := rfl

theorem readMemBytes_2 (u : State) (addr : BitVec 64) :
    readMemBytes u addr 2 = u.read16 addr := rfl

private theorem readMemBytes_getLsbD (u : State) (addr : BitVec 64) :
    ∀ (n : Nat) (k : Nat), k < 8 * n →
      (readMemBytes u addr n).getLsbD k =
        (u.mem (addr + BitVec.ofNat 64 (k / 8))).getLsbD (k % 8)
  | 0, k, hk => by omega
  | 1, k, hk => by
    have hk0 : k / 8 = 0 := by omega
    have hkm : k % 8 = k := by omega
    simp [readMemBytes, hk0, hkm]
  | n + 2, k, hk => by
    have hdef : readMemBytes u addr (n + 2) =
        (show 8 * (n + 1) + 8 = 8 * (n + 2) by omega) ▸
          ((readMemBytes u (addr + 1#64) (n + 1)).append (u.mem addr)) := rfl
    rw [hdef]
    have hcast : ∀ {m1 m2 : Nat} (heq : m1 = m2) (v : BitVec m1) (i : Nat),
        (heq ▸ v).getLsbD i = v.getLsbD i := by
      intro m1 m2 heq v i; subst heq; rfl
    rw [hcast (show 8 * (n + 1) + 8 = 8 * (n + 2) by omega) _ k]
    change (readMemBytes u (addr + 1#64) (n + 1) ++ u.mem addr).getLsbD k = _
    rw [BitVec.getLsbD_append]
    by_cases hlt : k < 8
    · have hk0 : k / 8 = 0 := by omega
      have hkm : k % 8 = k := by omega
      simp [hlt, hk0, hkm]
    · simp only [hlt, ↓reduceIte]
      have hk' : k - 8 < 8 * (n + 1) := by omega
      rw [readMemBytes_getLsbD u (addr + 1#64) (n + 1) (k - 8) hk']
      have hdiv : (k - 8) / 8 + 1 = k / 8 := by omega
      have hmod : (k - 8) % 8 = k % 8 := by omega
      have haddr : addr + 1#64 + BitVec.ofNat 64 ((k - 8) / 8) =
          addr + BitVec.ofNat 64 (k / 8) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [haddr, hmod]

theorem readMemBytes_4 (u : State) (addr : BitVec 64) :
    readMemBytes u addr 4 = u.read32 addr := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [readMemBytes_getLsbD u addr 4 k hk]
  simp only [State.read32, State.read16, State.read8, BitVec.getLsbD_append]
  by_cases h1 : k < 16
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k < 8
    · have hdiv : k / 8 = 0 := by omega
      have hmod : k % 8 = k := by omega
      simp [h2, hdiv, hmod]
    · have hdiv : k / 8 = 1 := by omega
      have hmod : k % 8 = k - 8 := by omega
      simp [h2, hdiv, hmod]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k - 16 < 8
    · have hdiv : k / 8 = 2 := by omega
      have hmod : k % 8 = k - 16 := by omega
      simp [h2, hdiv, hmod]
    · have hdiv : k / 8 = 3 := by omega
      have hmod : k % 8 = k - 24 := by omega
      have ha : addr + 2#64 + 1#64 = addr + 3#64 := by bv_decide
      have hk24 : k - 16 - 8 = k - 24 := by omega
      simp [h2, hdiv, hmod, ha, hk24]

theorem readMemBytes_8 (u : State) (addr : BitVec 64) :
    readMemBytes u addr 8 = u.read64 addr := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [readMemBytes_getLsbD u addr 8 k hk]
  simp only [State.read64, State.read32, State.read16, State.read8, BitVec.getLsbD_append]
  by_cases h1 : k < 32
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k < 16
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k < 8
      · have : k / 8 = 0 ∧ k % 8 = k := by omega
        simp [h3, this.1, this.2]
      · have : k / 8 = 1 ∧ k % 8 = k - 8 := by omega
        simp [h3, this.1, this.2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k - 16 < 8
      · have : k / 8 = 2 ∧ k % 8 = k - 16 := by omega
        simp [h3, this.1, this.2]
      · have : k / 8 = 3 ∧ k % 8 = k - 24 := by omega
        have ha : addr + 2#64 + 1#64 = addr + 3#64 := by bv_decide
        have hk' : k - 16 - 8 = k - 24 := by omega
        simp [h3, this.1, this.2, ha, hk']
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k - 32 < 16
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k - 32 < 8
      · have : k / 8 = 4 ∧ k % 8 = k - 32 := by omega
        simp [h3, this.1, this.2]
      · have : k / 8 = 5 ∧ k % 8 = k - 40 := by omega
        have ha : addr + 4#64 + 1#64 = addr + 5#64 := by bv_decide
        have hk' : k - 32 - 8 = k - 40 := by omega
        simp [h3, this.1, this.2, ha, hk']
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k - 32 - 16 < 8
      · have : k / 8 = 6 ∧ k % 8 = k - 48 := by omega
        have ha : addr + 4#64 + 2#64 = addr + 6#64 := by bv_decide
        have hk' : k - 32 - 16 = k - 48 := by omega
        rw [hk'] at h3 ⊢
        simp [h3, this.1, this.2, ha]
      · have : k / 8 = 7 ∧ k % 8 = k - 56 := by omega
        have ha : addr + 4#64 + 2#64 + 1#64 = addr + 7#64 := by bv_decide
        have hk' : k - 32 - 16 - 8 = k - 56 := by omega
        simp [h3, this.1, this.2, ha, hk']

private theorem readByte_run {u : State} {σ : SailState} (hrel : StateRel u σ) (addr : BitVec 64) :
    (PreSail.readByte (c := trivialChoiceSource) (ue := exception) (RegisterType := RegisterType)
      addr.toNat).run σ = .ok (u.mem addr) σ := by
  simp only [PreSail.readByte, EStateM.run, get, getThe, MonadStateOf.get, EStateM.get,
    bind, EStateM.bind, hrel.mem_eq addr]
  rfl

private theorem readBytes_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    ∀ (n : Nat) (addr : BitVec 64), addr.toNat + n < 2 ^ 64 →
      (PreSail.readBytes (c := trivialChoiceSource) (ue := exception) (RegisterType := RegisterType)
        n addr.toNat).run σ = .ok (readMemBytes u addr n, none) σ
  | 0, addr, _ => rfl
  | 1, addr, _ => by
    rw [PreSail.readBytes, readMemBytes]
    rw [sailM_bind_run _ _ _ (readByte_run hrel addr)]
    rfl
  | n + 2, addr, hvalid => by
    have hdefL : PreSail.readBytes (c := trivialChoiceSource) (ue := exception)
        (RegisterType := RegisterType) (n + 2) addr.toNat = (do
      let b ← PreSail.readByte addr.toNat
      let (bytes, bool) ← PreSail.readBytes (n + 1) (addr.toNat + 1)
      have h : 8 * (n + 1) + 8 = 8 * (n + 2) := by omega
      return (h ▸ bytes.append b, bool)) := rfl
    have hdefR : readMemBytes u addr (n + 2) =
        (show 8 * (n + 1) + 8 = 8 * (n + 2) by omega) ▸
          ((readMemBytes u (addr + 1#64) (n + 1)).append (u.mem addr)) := rfl
    rw [hdefL, hdefR]
    rw [sailM_bind_run _ _ _ (readByte_run hrel addr)]
    have hadd1 : (addr + 1#64).toNat = addr.toNat + 1 := by
      rw [BitVec.toNat_add]
      have h1 : (1#64).toNat = 1 := rfl
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← hadd1]
    have hvalid' : (addr + 1#64).toNat + (n + 1) < 2 ^ 64 := by omega
    rw [sailM_bind_run _ _ _ (readBytes_run hrel (n + 1) (addr + 1#64) hvalid')]
    rfl

private theorem read_ram_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rk : read_kind) (hrk : rk = .Read_plain ∨ rk = .Read_ifetch ∨ rk = .Read_RISCV_reserved ∨
      rk = .Read_RISCV_reserved_acquire ∨ rk = .Read_RISCV_reserved_strong_acquire)
    (addr : BitVec 64) (width : Nat) (hvalid : addr.toNat + width < 2 ^ 64) :
    (LeanRV64D.Functions.read_ram rk (.Physaddr addr) width false).run σ =
      .ok (readMemBytes u addr width, ()) σ := by
  unfold LeanRV64D.Functions.read_ram
  rcases hrk with rfl | rfl | rfl | rfl | rfl <;> (
    simp only [pure_bind, LeanRV64D.ConcurrencyInterfaceV1.sail_mem_read,
      PreSail.sail_mem_read, bind_assoc]
    rw [sailM_bind_run _ _ _ (by exact readBytes_run hrel width addr hvalid)]
    rfl)

/-- Little-endian `n`-byte write into `u.mem` starting at `addr`, matching `PreSail.writeBytes`. -/
def writeMemBytes (u : State) (addr : BitVec 64) {n : Nat} (v : BitVec (8 * n)) : State :=
  { u with mem := fun b =>
      let d := (b - addr).toNat
      if d < n then v.extractLsb' (8 * d) 8 else u.mem b }

private theorem writeByte_list_forM :
    ∀ (l : List (Nat × BitVec 8)) (σ : SailState),
      ∃ σ', (List.forM l (fun (a, v) =>
        PreSail.writeByte (c := trivialChoiceSource) (ue := exception) (RegisterType := RegisterType)
          a v)).run σ = .ok () σ' ∧
        σ'.regs = σ.regs ∧
        ∀ k : Nat, σ'.mem.get? k =
          match l.reverse.find? (fun p => p.1 == k) with
          | some (_, v) => some v
          | none => σ.mem.get? k
  | [], σ => ⟨σ, rfl, rfl, fun _ => rfl⟩
  | (a, v) :: rest, σ => by
    let σ₁ : SailState := { σ with mem := σ.mem.insert a v }
    have hstep : (PreSail.writeByte (c := trivialChoiceSource) (ue := exception)
        (RegisterType := RegisterType) a v).run σ = .ok () σ₁ := rfl
    obtain ⟨σ', hrun, hregs, hmem⟩ := writeByte_list_forM rest σ₁
    refine ⟨σ', ?_, hregs, fun k => ?_⟩
    · dsimp only [List.forM]
      rw [sailM_bind_run _ _ _ hstep]
      exact hrun
    · rw [hmem k, List.reverse_cons, List.find?_append]
      cases hfind : rest.reverse.find? (fun p => p.1 == k) with
      | some p => simp
      | none =>
        simp only [List.find?_cons, List.find?_nil, Option.none_or]
        by_cases hak : a = k
        · subst hak; simp [σ₁]
        · have hne : (a == k) = false := beq_eq_false_iff_ne.mpr hak
          simp [hne, σ₁, Std.ExtHashMap.getElem?_insert]

private theorem writeBytes_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) {n : Nat} (v : BitVec (8 * n)) (hvalid : addr.toNat + n < 2 ^ 64) :
    ∃ σ', (PreSail.writeBytes (c := trivialChoiceSource) (ue := exception)
      (RegisterType := RegisterType) addr.toNat v).run σ = .ok true σ' ∧
      σ'.regs = σ.regs ∧
      StateRel (writeMemBytes u addr v) σ' := by
  unfold PreSail.writeBytes
  let l := List.ofFn (fun i : Fin n => (addr.toNat + i.val, v.extractLsb' (8 * i.val) 8))
  obtain ⟨σ', hforM, hregs, hmem⟩ := writeByte_list_forM l σ
  refine ⟨σ', ?_, hregs, ?_⟩
  · rw [sailM_bind_run _ _ _ hforM]; rfl
  · apply hrel.with_mem (u' := writeMemBytes u addr v) hregs rfl rfl rfl rfl rfl
    intro b
    rw [hmem b.toNat]
    dsimp only [writeMemBytes]
    have hdiff_lt : (b - addr).toNat < n ↔ addr.toNat ≤ b.toNat ∧ b.toNat < addr.toNat + n := by
      have hb : b.toNat < 2 ^ 64 := b.isLt
      have ha : addr.toNat < 2 ^ 64 := addr.isLt
      rw [BitVec.toNat_sub]
      omega
    by_cases hd : (b - addr).toNat < n
    · simp only [hd, ↓reduceIte]
      have ⟨hle, hlt⟩ := hdiff_lt.mp hd
      have hdeq : (b - addr).toNat = b.toNat - addr.toNat := by
        have hb : b.toNat < 2 ^ 64 := b.isLt
        have ha : addr.toNat < 2 ^ 64 := addr.isLt
        rw [BitVec.toNat_sub]; omega
      have hmem_l : (b.toNat, v.extractLsb' (8 * (b - addr).toNat) 8) ∈ l.reverse := by
        rw [List.mem_reverse, List.mem_ofFn]
        refine ⟨⟨(b - addr).toNat, hd⟩, ?_⟩
        simp [hdeq]; omega
      cases hfind : l.reverse.find? (fun p => p.1 == b.toNat) with
      | none =>
        have hfalse := List.find?_eq_none.mp hfind _ hmem_l
        simp at hfalse
      | some p =>
        have hp_mem := List.mem_of_find?_eq_some hfind
        have hp_beq : (p.1 == b.toNat) = true :=
          List.find?_some (p := fun (q : Nat × BitVec 8) => q.1 == b.toNat) hfind
        have hp_eq : p.1 = b.toNat := beq_iff_eq.mp hp_beq
        rw [List.mem_reverse, List.mem_ofFn] at hp_mem
        rcases hp_mem with ⟨i, hi_eq⟩
        subst hi_eq
        dsimp only at hp_eq ⊢
        have hi : i.val = (b - addr).toNat := by omega
        rw [hi]
    · simp only [hd, ↓reduceIte]
      have hnone : l.reverse.find? (fun p => p.1 == b.toNat) = none := by
        rw [List.find?_eq_none]
        intro p hp
        rw [List.mem_reverse, List.mem_ofFn] at hp
        rcases hp with ⟨i, rfl⟩
        simp only [beq_iff_eq]
        intro heq
        have : addr.toNat ≤ b.toNat ∧ b.toNat < addr.toNat + n := by omega
        exact hd (hdiff_lt.mpr this)
      rw [hnone]
      exact hrel.mem_eq b

private theorem write_ram_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (wk : write_kind) (hwk : wk = .Write_plain ∨ wk = .Write_RISCV_conditional ∨
      wk = .Write_RISCV_conditional_release ∨ wk = .Write_RISCV_conditional_strong_release)
    (addr : BitVec 64) {width : Nat} (data : BitVec (8 * width))
    (hvalid : addr.toNat + width < 2 ^ 64) :
    ∃ σ', (LeanRV64D.Functions.write_ram wk (.Physaddr addr) width data ()).run σ = .ok true σ' ∧
      σ'.regs = σ.regs ∧
      StateRel (writeMemBytes u addr data) σ' := by
  obtain ⟨σ', hw, hregs, hrel'⟩ := writeBytes_run hrel addr data hvalid
  refine ⟨σ', ?_, hregs, hrel'⟩
  unfold LeanRV64D.Functions.write_ram
  rcases hwk with rfl | rfl | rfl | rfl <;> (
    simp only [pure_bind, LeanRV64D.ConcurrencyInterfaceV1.sail_mem_write,
      PreSail.sail_mem_write, bind_assoc]
    rw [sailM_bind_run _ _ _ (by exact hw)]
    rfl)

theorem writeMemBytes_1 (u : State) (addr : BitVec 64) (v : BitVec 8) :
    writeMemBytes u addr (n := 1) v = u.write8 addr v := by
  cases u
  simp only [writeMemBytes, State.write8, State.mk.injEq, true_and, and_true]
  funext b
  by_cases h : b = addr
  · rw [h]
    have hd : (addr - addr).toNat = 0 := by simp
    simp only [hd, Nat.zero_lt_one, ↓reduceIte, Nat.mul_zero]
    bv_decide
  · have hne : ¬ (b - addr).toNat < 1 := by
      intro hlt
      have hz : (b - addr).toNat = 0 := by omega
      have hsub : b - addr = 0#64 := BitVec.eq_of_toNat_eq hz
      exact h (by bv_decide)
    simp only [h, hne, ↓reduceIte]

theorem writeMemBytes_2 (u : State) (addr : BitVec 64) (v : BitVec 16) :
    writeMemBytes u addr (n := 2) v = u.write16 addr v := by
  cases u
  simp only [writeMemBytes, State.write16, State.write8, State.mk.injEq, true_and, and_true]
  funext b
  by_cases h1 : b = addr + 1
  · have hd : (b - addr).toNat = 1 := by
      rw [h1]
      have : addr + 1 - addr = 1#64 := by bv_decide
      rw [this]; rfl
    rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h1]
  · by_cases h0 : b = addr
    · have hd : (b - addr).toNat = 0 := by rw [h0]; simp
      rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h0]; bv_decide
    · have hne : ¬ (b - addr).toNat < 2 := by
        intro hlt
        have : (b - addr).toNat = 0 ∨ (b - addr).toNat = 1 := by omega
        rcases this with hz | ho
        · have : b - addr = 0#64 := BitVec.eq_of_toNat_eq hz
          exact h0 (by bv_decide)
        · have : b - addr = 1#64 := BitVec.eq_of_toNat_eq ho
          exact h1 (by bv_decide)
      simp only [h0, h1, hne, ↓reduceIte]

theorem writeMemBytes_4 (u : State) (addr : BitVec 64) (v : BitVec 32) :
    writeMemBytes u addr (n := 4) v = u.write32 addr v := by
  cases u
  simp only [writeMemBytes, State.write32, State.write16, State.write8, State.mk.injEq, true_and, and_true]
  funext b
  have hsub_eq : ∀ (k : Nat), k < 4 → b = addr + BitVec.ofNat 64 k → (b - addr).toNat = k := by
    intro k hk heq
    rw [heq]
    have : addr + BitVec.ofNat 64 k - addr = BitVec.ofNat 64 k := by bv_decide
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases h3 : b = addr + 2 + 1
  · have hd := hsub_eq 3 (by omega) (by rw [h3]; bv_decide)
    rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h3]; bv_decide
  · by_cases h2 : b = addr + 2
    · have hd := hsub_eq 2 (by omega) (by rw [h2]; bv_decide)
      rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h2]; bv_decide
    · by_cases h1 : b = addr + 1
      · have hd := hsub_eq 1 (by omega) (by rw [h1]; bv_decide)
        rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h1]; bv_decide
      · by_cases h0 : b = addr
        · have hd := hsub_eq 0 (by omega) (by rw [h0]; bv_decide)
          rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h0]; bv_decide
        · have hne : ¬ (b - addr).toNat < 4 := by
            intro hlt
            have : (b - addr).toNat = 0 ∨ (b - addr).toNat = 1 ∨ (b - addr).toNat = 2 ∨ (b - addr).toNat = 3 := by omega
            rcases this with h | h | h | h
            · have : b - addr = 0#64 := BitVec.eq_of_toNat_eq h; exact h0 (by bv_decide)
            · have : b - addr = 1#64 := BitVec.eq_of_toNat_eq h; exact h1 (by bv_decide)
            · have : b - addr = 2#64 := BitVec.eq_of_toNat_eq h; exact h2 (by bv_decide)
            · have : b - addr = 3#64 := BitVec.eq_of_toNat_eq h; exact h3 (by bv_decide)
          simp only [h0, h1, h2, h3, hne, ↓reduceIte]

theorem writeMemBytes_8 (u : State) (addr : BitVec 64) (v : BitVec 64) :
    writeMemBytes u addr (n := 8) v = u.write64 addr v := by
  cases u
  simp only [writeMemBytes, State.write64, State.write32, State.write16, State.write8,
    State.mk.injEq, true_and, and_true]
  funext b
  have hsub_eq : ∀ (k : Nat), k < 8 → b = addr + BitVec.ofNat 64 k → (b - addr).toNat = k := by
    intro k hk heq
    rw [heq]
    have : addr + BitVec.ofNat 64 k - addr = BitVec.ofNat 64 k := by bv_decide
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases h7 : b = addr + 4 + 2 + 1
  · have hd := hsub_eq 7 (by omega) (by rw [h7]; bv_decide)
    rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h7]; bv_decide
  · by_cases h6 : b = addr + 4 + 2
    · have hd := hsub_eq 6 (by omega) (by rw [h6]; bv_decide)
      rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h6]; bv_decide
    · by_cases h5 : b = addr + 4 + 1
      · have hd := hsub_eq 5 (by omega) (by rw [h5]; bv_decide)
        rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h5]; bv_decide
      · by_cases h4 : b = addr + 4
        · have hd := hsub_eq 4 (by omega) (by rw [h4]; bv_decide)
          rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h4]; bv_decide
        · by_cases h3 : b = addr + 2 + 1
          · have hd := hsub_eq 3 (by omega) (by rw [h3]; bv_decide)
            rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h3]; bv_decide
          · by_cases h2 : b = addr + 2
            · have hd := hsub_eq 2 (by omega) (by rw [h2]; bv_decide)
              rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h2]; bv_decide
            · by_cases h1 : b = addr + 1
              · have hd := hsub_eq 1 (by omega) (by rw [h1]; bv_decide)
                rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h1]; bv_decide
              · by_cases h0 : b = addr
                · have hd := hsub_eq 0 (by omega) (by rw [h0]; bv_decide)
                  rw [hd]; simp only [Nat.reduceLT, ↓reduceIte, h0]; bv_decide
                · have hne : ¬ (b - addr).toNat < 8 := by
                    intro hlt
                    have : (b - addr).toNat = 0 ∨ (b - addr).toNat = 1 ∨ (b - addr).toNat = 2 ∨
                      (b - addr).toNat = 3 ∨ (b - addr).toNat = 4 ∨ (b - addr).toNat = 5 ∨
                      (b - addr).toNat = 6 ∨ (b - addr).toNat = 7 := by omega
                    rcases this with h | h | h | h | h | h | h | h
                    · have : b - addr = 0#64 := BitVec.eq_of_toNat_eq h; exact h0 (by bv_decide)
                    · have : b - addr = 1#64 := BitVec.eq_of_toNat_eq h; exact h1 (by bv_decide)
                    · have : b - addr = 2#64 := BitVec.eq_of_toNat_eq h; exact h2 (by bv_decide)
                    · have : b - addr = 3#64 := BitVec.eq_of_toNat_eq h; exact h3 (by bv_decide)
                    · have : b - addr = 4#64 := BitVec.eq_of_toNat_eq h; exact h4 (by bv_decide)
                    · have : b - addr = 5#64 := BitVec.eq_of_toNat_eq h; exact h5 (by bv_decide)
                    · have : b - addr = 6#64 := BitVec.eq_of_toNat_eq h; exact h6 (by bv_decide)
                    · have : b - addr = 7#64 := BitVec.eq_of_toNat_eq h; exact h7 (by bv_decide)
                  simp only [h0, h1, h2, h3, h4, h5, h6, h7, hne, ↓reduceIte]

/-! ## 6. `split_misaligned`, `checked_mem_read`, `mem_read`, `mem_write_ea`, `mem_write_value` -/

private theorem updateSubrange'_getLsbD {w start len : Nat} (x : BitVec w) (y : BitVec len)
    {k : Nat} (hk : k < w) :
    (Sail.BitVec.updateSubrange' x start len y).getLsbD k =
      if start ≤ k ∧ k < start + len then y.getLsbD (k - start) else x.getLsbD k := by
  unfold Sail.BitVec.updateSubrange'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk, decide_true,
    Bool.true_and]
  by_cases h1 : start ≤ k
  · have hnlt : ¬ (k < start) := by omega
    have hkw : k - start < w := by omega
    by_cases h2 : k < start + len
    · have hlt : k - start < len := by omega
      simp [h1, h2, hnlt, hkw, hlt]
    · have hge : ¬ (k - start < len) := by omega
      have hyf : y.getLsbD (k - start) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1, h2, hnlt, hkw, hge, hyf]
  · have hlt : k < start := by omega
    simp [h1, hlt]

private theorem split_misaligned_cannotSplit (addr : BitVec 64) (width : Nat) (σ : SailState) :
    (split_misaligned (.Physaddr addr) width 0 .CannotSplit).run σ = .ok (1, (width : Int)) σ := by
  unfold split_misaligned
  have hcs : (Splittability.CannotSplit == Splittability.CannotSplit) = true := rfl
  simp [hcs]

private theorem split_misaligned_run (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (splittable : Splittability) (σ : SailState) :
    ∃ N sw : Nat, 0 < N ∧ 0 < sw ∧ N * sw = width ∧
      (split_misaligned (.Physaddr addr) width 0 splittable).run σ =
        .ok ((N : Int), (sw : Int)) σ := by
  unfold split_misaligned
  dsimp only
  split
  · exact ⟨1, width, by omega, by rcases hw with rfl | rfl | rfl | rfl <;> omega, by omega, rfl⟩
  · have hbbb : sys_misaligned_byte_by_byte = false := rfl
    simp only [hbbb, Bool.false_eq_true, ↓reduceIte]
    unfold split_access
    dsimp only
    generalize hctz : Sail.BitVec.countTrailingZeros _ = ctz
    rcases hw with rfl | rfl | rfl | rfl
    · have hwa : Sail.BitVec.countTrailingZeros (to_bits (l := (12 +i 1)) (1 : Nat)) = 0 := by decide
      rw [hwa]
      have hmin : Min.min (ctz : Int) ((0 : Nat) : Int) = 0 := by
        simp only [Min.min]; split <;> omega
      rw [hmin]
      exact ⟨1, 1, by omega, by omega, by omega, rfl⟩
    · have hwa : Sail.BitVec.countTrailingZeros (to_bits (l := (12 +i 1)) (2 : Nat)) = 1 := by decide
      rw [hwa]
      have hcases : Min.min (ctz : Int) ((1 : Nat) : Int) = 0 ∨
          Min.min (ctz : Int) ((1 : Nat) : Int) = 1 := by
        simp only [Min.min]; split <;> omega
      rcases hcases with hm | hm <;> rw [hm]
      · exact ⟨2, 1, by omega, by omega, by omega, rfl⟩
      · exact ⟨1, 2, by omega, by omega, by omega, rfl⟩
    · have hwa : Sail.BitVec.countTrailingZeros (to_bits (l := (12 +i 1)) (4 : Nat)) = 2 := by decide
      rw [hwa]
      have hcases : Min.min (ctz : Int) ((2 : Nat) : Int) = 0 ∨
          Min.min (ctz : Int) ((2 : Nat) : Int) = 1 ∨
          Min.min (ctz : Int) ((2 : Nat) : Int) = 2 := by
        simp only [Min.min]; split <;> omega
      rcases hcases with hm | hm | hm <;> rw [hm]
      · exact ⟨4, 1, by omega, by omega, by omega, rfl⟩
      · exact ⟨2, 2, by omega, by omega, by omega, rfl⟩
      · exact ⟨1, 4, by omega, by omega, by omega, rfl⟩
    · have hwa : Sail.BitVec.countTrailingZeros (to_bits (l := (12 +i 1)) (8 : Nat)) = 3 := by decide
      rw [hwa]
      have hcases : Min.min (ctz : Int) ((3 : Nat) : Int) = 0 ∨
          Min.min (ctz : Int) ((3 : Nat) : Int) = 1 ∨
          Min.min (ctz : Int) ((3 : Nat) : Int) = 2 ∨
          Min.min (ctz : Int) ((3 : Nat) : Int) = 3 := by
        simp only [Min.min]; split <;> omega
      rcases hcases with hm | hm | hm | hm <;> rw [hm]
      · exact ⟨8, 1, by omega, by omega, by omega, rfl⟩
      · exact ⟨4, 2, by omega, by omega, by omega, rfl⟩
      · exact ⟨2, 4, by omega, by omega, by omega, rfl⟩
      · exact ⟨1, 8, by omega, by omega, by omega, rfl⟩

private theorem addInt_nat_eq_ofNat (a : BitVec 64) (k : Nat) :
    Sail.BitVec.addInt a (k : Int) = a + BitVec.ofNat 64 k := by
  simp only [Sail.BitVec.addInt, BitVec.ofInt_natCast]

private theorem untilFuelM_exceptT_run {ε α : Type}
    (cond : α → SailME ε Bool) (f : α → SailME ε α)
    (Inv : Nat → α → SailState → Prop)
    (hstep : ∀ k x σ, Inv (k + 1) x σ →
      ∃ x' σ' b, (ExceptT.run (f x)).run σ = .ok (.ok x') σ' ∧
        (ExceptT.run (cond x')).run σ' = .ok (.ok b) σ' ∧
        (b = true ↔ k = 0) ∧ Inv k x' σ') :
    ∀ (rem : Nat) (x : α) (σ : SailState), 0 < rem → Inv rem x σ →
      ∃ x' σ', (ExceptT.run (untilFuelM rem cond x f)).run σ = .ok (.ok x') σ' ∧
        Inv 0 x' σ'
  | 0, _, _, hrem, _ => by omega
  | rem + 1, x, σ, _, hinv => by
    unfold untilFuelM
    rw [untilFuelM.go]
    obtain ⟨x', σ', b, hf, hc, hb, hinv'⟩ := hstep rem x σ hinv
    rw [exceptT_bind_run _ _ σ hf]
    rw [exceptT_bind_run _ _ σ' hc]
    cases b with
    | true =>
      have hrem0 : rem = 0 := hb.mp rfl
      subst hrem0
      exact ⟨x', σ', rfl, hinv'⟩
    | false =>
      have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h => Bool.noConfusion (hb.mpr h))
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact untilFuelM_exceptT_run cond f Inv hstep rem x' σ' hrem_pos hinv'

private theorem exceptT_bind_untilFuelM {ε α β : Type}
    (cond : α → SailME ε Bool) (f : α → SailME ε α) (g : α → SailME ε β)
    (Inv : Nat → α → SailState → Prop) (rem : Nat) (x : α) (σ : SailState)
    (hrem : 0 < rem) (hinv0 : Inv rem x σ)
    (hstep : ∀ k x σ, Inv (k + 1) x σ →
      ∃ x' σ' b, (ExceptT.run (f x)).run σ = .ok (.ok x') σ' ∧
        (ExceptT.run (cond x')).run σ' = .ok (.ok b) σ' ∧
        (b = true ↔ k = 0) ∧ Inv k x' σ')
    {res : Except (Sail.Error exception ⊕ ε) β} {σf : SailState}
    (hcont : ∀ x' σ', Inv 0 x' σ' → (ExceptT.run (g x')).run σ' = .ok res σf) :
    (ExceptT.run (untilFuelM rem cond x f >>= g)).run σ = .ok res σf := by
  obtain ⟨x', σ', hloop, hinv'⟩ := untilFuelM_exceptT_run cond f Inv hstep rem x σ hrem hinv0
  rw [exceptT_bind_run _ _ σ hloop]
  exact hcont x' σ' hinv'

theorem checked_mem_read_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (access : MemoryAccessType mem_payload) (aq rl res : Bool)
    (hrwx : (pmpCheckRWX 0x1F#8 access).run σ = .ok true σ)
    (hpma : ∃ spl, (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width res).run σ =
      .ok (.Ok { splittable := spl, granule_size_exp := 0 }) σ)
    (rk : read_kind)
    (hrk_run : (read_kind_of_flags aq rl res).run σ = .ok rk σ)
    (hrk : rk = .Read_plain ∨ rk = .Read_ifetch ∨ rk = .Read_RISCV_reserved ∨
      rk = .Read_RISCV_reserved_acquire ∨ rk = .Read_RISCV_reserved_strong_acquire) :
    (checked_mem_read access .PBMT_PMA .User (.Physaddr addr) width aq rl res false).run σ =
      .ok (.Ok (readMemBytes u addr width, ())) σ := by
  obtain ⟨spl, hspl⟩ := hpma
  obtain ⟨N, sw, hN, hsw, hprod, hsplit⟩ := split_misaligned_run addr width hw spl σ
  unfold checked_mem_read
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ hspl]
    rfl)]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  simp only [misaligned_order, sys_misaligned_order_decreasing, Bool.false_eq_true, ↓reduceIte,
    bits_of_physaddr, Int.toNat_zero, Int.toNat_natCast]
  rw [exceptT_bind_lift_run _ _ σ hrk_run]
  simp only [bind_assoc, pure_bind]
  have h8Nsw : (8 * (N : Int) * (sw : Int)).toNat = 8 * N * sw := by
    have : 8 * (N : Int) * (sw : Int) = ((8 * N * sw : Nat) : Int) := by
      simp [Int.natCast_mul]
    rw [this, Int.toNat_natCast]
  let Inv : Nat → (BitVec (8 * (N : Int) * (sw : Int)).toNat × Bool × Nat) → SailState → Prop :=
    fun rem st s =>
      s = σ ∧
      (if rem = 0 then st.2.1 = true ∧ st.2.2 = N - 1
       else st.2.1 = false ∧ st.2.2 + rem = N) ∧
      ∀ k, k < 8 * (N - rem) * sw →
        st.1.getLsbD k = (u.mem (addr + BitVec.ofNat 64 (k / 8))).getLsbD (k % 8)
  apply exceptT_bind_untilFuelM (Inv := Inv) (hrem := hN)
  · refine ⟨rfl, ?_, fun k hk => by simp at hk⟩
    have hNe0 : N ≠ 0 := by omega
    simp [hNe0]
  · intro k ⟨data, finished, off⟩ s ⟨hs, hst, hbits⟩
    subst s
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hst
    rcases hst with ⟨rfl, hsum⟩
    have hadd : Sail.BitVec.addInt addr ((off : Int) * (sw : Int)) =
        addr + BitVec.ofNat 64 (off * sw) := by
      have : (off : Int) * (sw : Int) = ((off * sw : Nat) : Int) := (Int.natCast_mul off sw).symm
      rw [this, addInt_nat_eq_ofNat]
    have hsub : ValidMemRange (addr + BitVec.ofNat 64 (off * sw)) sw := by
      apply hvalid.sub hsw
      have h1 : off * sw + sw = (off + 1) * sw := (Nat.succ_mul off sw).symm
      have h2 : (off + 1) * sw ≤ N * sw := Nat.mul_le_mul_right sw (by omega)
      omega
    have hsw_lt : sw < 2 ^ 64 := by have := hsub.1; omega
    let hi_idx := (8 * ((off : Int) + 1) * (sw : Int) - 1).toNat
    let lo_idx := (8 * (off : Int) * (sw : Int)).toNat
    let data1 : BitVec (8 * (N : Int) * (sw : Int)).toNat :=
      (Sail.BitVec.updateSubrange (data.setWidth (8 * N * sw)) hi_idx lo_idx
        ((readMemBytes u (addr + BitVec.ofNat 64 (off * sw)) sw).setWidth _)).setWidth _
    let b := (off == ((N : Int) - 1).toNat)
    let next_i := if b then off else ((off : Int) + 1).toNat
    refine ⟨(data1, b, next_i), σ, b, ?_, rfl, ?_, ?_⟩
    · dsimp only
      rw [exceptT_bind_lift_run _ _ σ (by rfl : (LeanRV64D.assert true "loop dummy assert").run σ = .ok () σ)]
      have hpaddr : physaddr.Physaddr (Sail.BitVec.addInt addr ((off : Int) * (sw : Int))) =
          physaddr.Physaddr (addr + BitVec.ofNat 64 (off * sw)) := congrArg physaddr.Physaddr hadd
      rw [hpaddr]
      rw [exceptT_bind_lift_run _ _ σ (by exact pmpCheck_user_run hrel _ sw hsw hsw_lt access hrwx)]
      rw [exceptT_bind_lift_run _ _ σ (by exact within_mmio_readable_false hrel hsub hsw)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [exceptT_bind_lift_run _ _ σ (by exact read_ram_run hrel rk hrk _ sw hsub.1)]
      cases hb : (off == ((N : Int) - 1).toNat) <;> simp [b, next_i, hb, data1, hi_idx, lo_idx]
    · simp only [b, beq_iff_eq]; omega
    · refine ⟨rfl, ?_, ?_⟩
      · cases k with
        | zero =>
          have hb : b = true := by simp only [b, beq_iff_eq]; omega
          simp [hb, next_i]; omega
        | succ k' =>
          have hb : b = false := by simp only [b, beq_eq_false_iff_ne]; omega
          simp [hb, next_i]; omega
      · intro j hj
        have hjw : j < 8 * N * sw := by
          have h1 : N - k ≤ N := Nat.sub_le N k
          have h2 : (N - k) * sw ≤ N * sw := Nat.mul_le_mul_right sw h1
          have h3 : 8 * ((N - k) * sw) ≤ 8 * (N * sw) := Nat.mul_le_mul_left 8 h2
          rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h3
          omega
        have hjw' : j < (8 * (N : Int) * (sw : Int)).toNat := by omega
        dsimp only [data1, Sail.BitVec.updateSubrange]
        rw [BitVec.getLsbD_setWidth]
        simp only [hjw', decide_true, Bool.true_and]
        rw [updateSubrange'_getLsbD _ _ hjw]
        have h8sum : 8 * off * sw + 8 * sw = 8 * (off + 1) * sw := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have hlo : lo_idx = 8 * off * sw := by
          dsimp only [lo_idx]
          have : 8 * (off : Int) * (sw : Int) = ((8 * off * sw : Nat) : Int) := by
            simp [Int.natCast_mul]
          rw [this, Int.toNat_natCast]
        have hhi : hi_idx = 8 * (off + 1) * sw - 1 := by
          dsimp only [hi_idx]
          have h1 : 8 * ((off : Int) + 1) * (sw : Int) = ((8 * (off + 1) * sw : Nat) : Int) := by
            simp [Int.natCast_mul, Int.natCast_add]
          rw [h1]
          have hpos : 0 < 8 * (off + 1) * sw := Nat.mul_pos (by omega) hsw
          omega
        have hlen : hi_idx - lo_idx + 1 = 8 * sw := by rw [hhi, hlo]; omega
        rw [hlen, hlo]
        have hNmk : N - k = off + 1 := by omega
        rw [hNmk] at hj
        by_cases hge : 8 * off * sw ≤ j
        · have hcond : 8 * off * sw ≤ j ∧ j < 8 * off * sw + 8 * sw := ⟨hge, by omega⟩
          simp only [hcond, and_self, ↓reduceIte, BitVec.getLsbD_setWidth]
          have hjsub : j - 8 * off * sw < 8 * sw := by omega
          simp only [hjsub, decide_true, Bool.true_and]
          rw [readMemBytes_getLsbD u _ sw (j - 8 * off * sw) hjsub]
          have h8os : 8 * off * sw = 8 * (off * sw) := Nat.mul_assoc 8 off sw
          have hdiv : off * sw + (j - 8 * off * sw) / 8 = j / 8 := by omega
          have hmod : (j - 8 * off * sw) % 8 = j % 8 := by omega
          have ha : addr + BitVec.ofNat 64 (off * sw) + BitVec.ofNat 64 ((j - 8 * off * sw) / 8) =
              addr + BitVec.ofNat 64 (j / 8) := by
            rw [BitVec.add_assoc]
            congr 1
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : off * sw + (j - 8 * off * sw) / 8 < 2 ^ 64 := by
              have := hvalid.1
              have : (off + 1) * sw ≤ N * sw := Nat.mul_le_mul_right sw (by omega)
              have : off * sw + sw = (off + 1) * sw := (Nat.succ_mul off sw).symm
              omega
            rw [← hdiv]
            have h1 : off * sw % 2 ^ 64 = off * sw := Nat.mod_eq_of_lt (by omega)
            have h2 : ((j - 8 * off * sw) / 8) % 2 ^ 64 = (j - 8 * off * sw) / 8 :=
              Nat.mod_eq_of_lt (by omega)
            rw [h1, h2]
          rw [ha, hmod]
        · have hcond : ¬ (8 * off * sw ≤ j ∧ j < 8 * off * sw + 8 * sw) := fun hc => hge hc.1
          simp only [hcond, ↓reduceIte, BitVec.getLsbD_setWidth, hjw, decide_true, Bool.true_and]
          have hjprev : j < 8 * (N - (k + 1)) * sw := by
            have : N - (k + 1) = off := by omega
            rw [this]; omega
          exact hbits j hjprev
  · intro ⟨data', fin', i'⟩ s' ⟨hs', _, hbits'⟩
    subst s'
    dsimp only [default_meta]
    have heq : BitVec.setWidth (8 * width) (BitVec.setWidth (8 * N * sw) data') =
        readMemBytes u addr width := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have hk' : k < 8 * N * sw := by rw [Nat.mul_assoc, hprod]; exact hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, readMemBytes_getLsbD u addr width k hk]
      simp only [hk, hk', decide_true, Bool.true_and]
      apply hbits' k
      rw [Nat.sub_zero]
      exact hk'
    simp only [exceptT_pure_run, heq]

theorem mem_read_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (access : MemoryAccessType mem_payload) (aq rl res : Bool)
    (hnot_rl : ¬ (aq = false ∧ rl = true))
    (hrwx : (pmpCheckRWX 0x1F#8 access).run σ = .ok true σ)
    (hpma : ∃ spl, (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width res).run σ =
      .ok (.Ok { splittable := spl, granule_size_exp := 0 }) σ)
    (rk : read_kind)
    (hrk_run : (read_kind_of_flags aq rl res).run σ = .ok rk σ)
    (hrk : rk = .Read_plain ∨ rk = .Read_ifetch ∨ rk = .Read_RISCV_reserved ∨
      rk = .Read_RISCV_reserved_acquire ∨ rk = .Read_RISCV_reserved_strong_acquire) :
    (mem_read access .PBMT_PMA (.Physaddr addr) width aq rl res).run σ =
      .ok (.Ok (readMemBytes u addr width)) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  unfold mem_read mem_read_priv mem_read_priv_meta
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [sailM_bind_run _ _ _ (effectivePrivilege_run hrel access hmprv)]
  have hchk := checked_mem_read_run hrel addr width hw hvalid access aq rl res hrwx hpma rk hrk_run hrk
  have hinner : (match (aq, rl, res) with
    | (false, true, false) => LeanRV64D.sailThrow (exception.Error_not_implemented "load.rl")
    | (false, true, true) => LeanRV64D.sailThrow (exception.Error_not_implemented "lr.rl")
    | (_, _, _) => checked_mem_read access .PBMT_PMA .User (.Physaddr addr) width aq rl res false).run σ =
    .ok (.Ok (readMemBytes u addr width, ())) σ := by
    cases aq <;> cases rl <;> cases res <;> first | (exfalso; exact hnot_rl ⟨rfl, rfl⟩) | exact hchk
  rw [bind_assoc, sailM_bind_run _ _ _ (by exact hinner)]
  rfl

theorem mem_write_ea_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (access : MemoryAccessType mem_payload) (aq rl con : Bool)
    (hrwx : (pmpCheckRWX 0x1F#8 access).run σ = .ok true σ)
    (hpma : ∃ spl, (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width con).run σ =
      .ok (.Ok { splittable := spl, granule_size_exp := 0 }) σ)
    (wk : write_kind)
    (hwk_run : (write_kind_of_flags aq rl con).run σ = .ok wk σ) :
    (mem_write_ea (.Physaddr addr) width access .PBMT_PMA aq rl con).run σ = .ok (.Ok ()) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  obtain ⟨spl, hspl⟩ := hpma
  obtain ⟨N, sw, hN, hsw, hprod, hsplit⟩ := split_misaligned_run addr width hw spl σ
  unfold mem_write_ea
  apply sailME_run_eq
  left
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel access hmprv)]
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ hspl]
    rfl)]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  simp only [misaligned_order, sys_misaligned_order_decreasing, Bool.false_eq_true, ↓reduceIte,
    bits_of_physaddr, Int.toNat_zero, Int.toNat_natCast]
  rw [exceptT_bind_lift_run _ _ σ hwk_run]
  let Inv : Nat → (Bool × Nat) → SailState → Prop :=
    fun rem st s =>
      s = σ ∧
      (if rem = 0 then st.1 = true ∧ st.2 = N - 1
       else st.1 = false ∧ st.2 + rem = N)
  apply exceptT_bind_untilFuelM (Inv := Inv) (hrem := hN)
  · refine ⟨rfl, ?_⟩
    have hNe0 : N ≠ 0 := by omega
    simp [hNe0]
  · intro k ⟨finished, off⟩ s ⟨hs, hst⟩
    subst s
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hst
    rcases hst with ⟨rfl, hsum⟩
    have hadd : Sail.BitVec.addInt addr ((off : Int) * (sw : Int)) =
        addr + BitVec.ofNat 64 (off * sw) := by
      have : (off : Int) * (sw : Int) = ((off * sw : Nat) : Int) := (Int.natCast_mul off sw).symm
      rw [this, addInt_nat_eq_ofNat]
    have hsub : ValidMemRange (addr + BitVec.ofNat 64 (off * sw)) sw := by
      apply hvalid.sub hsw
      have h1 : off * sw + sw = (off + 1) * sw := (Nat.succ_mul off sw).symm
      have h2 : (off + 1) * sw ≤ N * sw := Nat.mul_le_mul_right sw (by omega)
      omega
    have hsw_lt : sw < 2 ^ 64 := by have := hsub.1; omega
    let b := (off == ((N : Int) - 1).toNat)
    let next_i := if b then off else ((off : Int) + 1).toNat
    refine ⟨(b, next_i), σ, b, ?_, rfl, ?_, ?_⟩
    · dsimp only
      rw [exceptT_bind_lift_run _ _ σ (by rfl : (LeanRV64D.assert true "loop dummy assert").run σ = .ok () σ)]
      have hpaddr : physaddr.Physaddr (Sail.BitVec.addInt addr ((off : Int) * (sw : Int))) =
          physaddr.Physaddr (addr + BitVec.ofNat 64 (off * sw)) := congrArg physaddr.Physaddr hadd
      rw [hpaddr]
      rw [exceptT_bind_lift_run _ _ σ (by exact pmpCheck_user_run hrel _ sw hsw hsw_lt access hrwx)]
      cases hb : (off == ((N : Int) - 1).toNat) <;> simp [b, next_i, hb]
    · simp only [b, beq_iff_eq]; omega
    · refine ⟨rfl, ?_⟩
      cases k with
      | zero =>
        have hb : b = true := by simp only [b, beq_iff_eq]; omega
        simp [hb, next_i]; omega
      | succ k' =>
        have hb : b = false := by simp only [b, beq_eq_false_iff_ne]; omega
        simp [hb, next_i]; omega
  · intro ⟨_, _⟩ s' ⟨hs', _⟩
    subst s'
    rfl

theorem mem_write_ea_amo_misaligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw_pos : 0 < width) (hvalid : ValidMemRange addr width)
    (hnotal : is_aligned_paddr (.Physaddr addr) width = false)
    (op : amoop) (aq rl : Bool) (hop : op ≠ .AMOCAS ∨ width ≤ 8) :
    (mem_write_ea (.Physaddr addr) width (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA
      (aq && rl) rl true).run σ = .ok (.Err (.Physaddr addr, .E_SAMO_Addr_Align ())) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  unfold mem_write_ea
  apply sailME_run_eq
  right
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel _ hmprv)]
  have hpma_err : (check_pma_with_pmp_priority (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA .User
      (.Physaddr addr) width true).run σ = .ok (.Err (.E_SAMO_Addr_Align ())) σ := by
    unfold check_pma_with_pmp_priority
    rw [sailM_bind_run _ _ _ (pmaCheck_amo_misaligned_run hrel addr width hvalid.1 hnotal op aq rl hop)]
    have hw_lt : width < 2 ^ 64 := by have := hvalid.1; omega
    have hrwx : (pmpCheckRWX 0x1F#8 (.Atomic (op, aq, rl, .Data, .Data))).run σ = .ok true σ := rfl
    rw [sailM_bind_run _ _ _ (pmpCheck_user_run hrel addr width hw_pos hw_lt _ hrwx)]
    rfl
  apply exceptT_bind_throw_run
  rw [exceptT_bind_lift_run _ _ σ hpma_err]
  exact exceptT_throw_run _ σ

private def writeMemPrefix (u : State) (addr : BitVec 64) {w : Nat} (data : BitVec (8 * w))
    (m : Nat) : State :=
  { u with mem := fun b =>
      let d := (b - addr).toNat
      if d < m then data.extractLsb' (8 * d) 8 else u.mem b }

private theorem writeMemPrefix_zero (u : State) (addr : BitVec 64) {w : Nat} (data : BitVec (8 * w)) :
    writeMemPrefix u addr data 0 = u := by
  cases u
  simp [writeMemPrefix]

private theorem writeMemPrefix_step (u : State) (addr : BitVec 64) {w off sw : Nat}
    (data : BitVec (8 * w)) (hvalid : addr.toNat + w < 2 ^ 64) (hbound : off * sw + sw ≤ w)
    (v : BitVec (8 * sw))
    (hv : ∀ i, i < sw → v.extractLsb' (8 * i) 8 = data.extractLsb' (8 * (off * sw + i)) 8) :
    writeMemBytes (writeMemPrefix u addr data (off * sw)) (addr + BitVec.ofNat 64 (off * sw)) v =
      writeMemPrefix u addr data (off * sw + sw) := by
  cases u
  simp only [writeMemBytes, writeMemPrefix, State.mk.injEq, true_and, and_true]
  funext b
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have ha : addr.toNat < 2 ^ 64 := addr.isLt
  have hadd : (addr + BitVec.ofNat 64 (off * sw)).toNat = addr.toNat + off * sw := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (off * sw) % 2 ^ 64 = off * sw := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hd_sub : (b - (addr + BitVec.ofNat 64 (off * sw))).toNat < sw ↔
      off * sw ≤ (b - addr).toNat ∧ (b - addr).toNat < off * sw + sw := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hadd]
    have hlt1 : addr.toNat + off * sw < 2 ^ 64 := by omega
    have hlt2 : addr.toNat + (off * sw + sw) < 2 ^ 64 := by omega
    by_cases hba : addr.toNat ≤ b.toNat
    · by_cases hbo : addr.toNat + off * sw ≤ b.toNat
      · have h1 : (2 ^ 64 - (addr.toNat + off * sw) + b.toNat) % 2 ^ 64 = b.toNat - (addr.toNat + off * sw) := by omega
        have h2 : (2 ^ 64 - addr.toNat + b.toNat) % 2 ^ 64 = b.toNat - addr.toNat := by omega
        omega
      · have h1 : (2 ^ 64 - (addr.toNat + off * sw) + b.toNat) % 2 ^ 64 = 2 ^ 64 - (addr.toNat + off * sw) + b.toNat := by omega
        have h2 : (2 ^ 64 - addr.toNat + b.toNat) % 2 ^ 64 = b.toNat - addr.toNat := by omega
        omega
    · have h1 : (2 ^ 64 - (addr.toNat + off * sw) + b.toNat) % 2 ^ 64 = 2 ^ 64 - (addr.toNat + off * sw) + b.toNat := by omega
      have h2 : (2 ^ 64 - addr.toNat + b.toNat) % 2 ^ 64 = 2 ^ 64 - addr.toNat + b.toNat := by omega
      omega
  by_cases h1 : (b - (addr + BitVec.ofNat 64 (off * sw))).toNat < sw
  · have ⟨hge, hlt⟩ := hd_sub.mp h1
    simp only [h1, hlt, ↓reduceIte]
    have hd_eq : (b - (addr + BitVec.ofNat 64 (off * sw))).toNat = (b - addr).toNat - off * sw := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub, hadd]
      have hlt1 : addr.toNat + off * sw < 2 ^ 64 := by omega
      have hlt2 : addr.toNat + (off * sw + sw) < 2 ^ 64 := by omega
      by_cases hbo : addr.toNat + off * sw ≤ b.toNat
      · have h1 : (2 ^ 64 - (addr.toNat + off * sw) + b.toNat) % 2 ^ 64 = b.toNat - (addr.toNat + off * sw) := by omega
        have h2 : (2 ^ 64 - addr.toNat + b.toNat) % 2 ^ 64 = b.toNat - addr.toNat := by omega
        omega
      · exfalso
        have h1' : (b - (addr + BitVec.ofNat 64 (off * sw))).toNat =
            2 ^ 64 - (addr.toNat + off * sw) + b.toNat := by
          rw [BitVec.toNat_sub, hadd]; omega
        omega
    rw [hv _ h1, hd_eq]
    have : off * sw + ((b - addr).toNat - off * sw) = (b - addr).toNat := by omega
    rw [this]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (b - addr).toNat < off * sw
    · have h3 : (b - addr).toNat < off * sw + sw := by omega
      simp only [h2, h3, ↓reduceIte]
    · have h3 : ¬ (b - addr).toNat < off * sw + sw := fun hlt => h1 (hd_sub.mpr ⟨by omega, hlt⟩)
      simp only [h2, h3, ↓reduceIte]

private theorem sailME_run_ex {α : Type} (m : SailME α α) (σ : SailState)
    (P : α → SailState → Prop)
    (h : ∃ a σ', (ExceptT.run m).run σ = .ok (.ok a) σ' ∧ P a σ') :
    ∃ a σ', (LeanRV64D.SailME.run m).run σ = .ok a σ' ∧ P a σ' := by
  obtain ⟨a, σ', hm, hp⟩ := h
  exact ⟨a, σ', sailME_run_eq m σ (Or.inl hm), hp⟩

private theorem exceptT_bind_untilFuelM_ex {ε α β : Type}
    (cond : α → SailME ε Bool) (f : α → SailME ε α) (g : α → SailME ε β)
    (Inv : Nat → α → SailState → Prop) (rem : Nat) (x : α) (σ : SailState)
    (Post : β → SailState → Prop)
    (hrem : 0 < rem) (hinv0 : Inv rem x σ)
    (hstep : ∀ k x σ, Inv (k + 1) x σ →
      ∃ x' σ' b, (ExceptT.run (f x)).run σ = .ok (.ok x') σ' ∧
        (ExceptT.run (cond x')).run σ' = .ok (.ok b) σ' ∧
        (b = true ↔ k = 0) ∧ Inv k x' σ')
    (hcont : ∀ x' σ', Inv 0 x' σ' →
      ∃ res σf, (ExceptT.run (g x')).run σ' = .ok (.ok res) σf ∧ Post res σf) :
    ∃ res σf, (ExceptT.run (untilFuelM rem cond x f >>= g)).run σ = .ok (.ok res) σf ∧
      Post res σf := by
  obtain ⟨x', σ', hloop, hinv'⟩ := untilFuelM_exceptT_run cond f Inv hstep rem x σ hrem hinv0
  obtain ⟨res, σf, hg, hpost⟩ := hcont x' σ' hinv'
  refine ⟨res, σf, ?_, hpost⟩
  rw [exceptT_bind_run _ _ σ hloop]
  exact hg

theorem checked_mem_write_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (data : BitVec (8 * width))
    (access : MemoryAccessType mem_payload) (aq rl con : Bool)
    (hrwx : ∀ s : SailState, (pmpCheckRWX 0x1F#8 access).run s = .ok true s)
    (hpma : ∃ spl, (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width con).run σ =
      .ok (.Ok { splittable := spl, granule_size_exp := 0 }) σ)
    (wk : write_kind)
    (hwk_run : (write_kind_of_flags aq rl con).run σ = .ok wk σ)
    (hwk : wk = .Write_plain ∨ wk = .Write_RISCV_conditional ∨
      wk = .Write_RISCV_conditional_release ∨ wk = .Write_RISCV_conditional_strong_release) :
    ∃ σ', (checked_mem_write (.Physaddr addr) width data access .PBMT_PMA .User () aq rl con).run σ =
      .ok (.Ok true) σ' ∧
      σ'.regs = σ.regs ∧
      StateRel (writeMemBytes u addr data) σ' := by
  obtain ⟨spl, hspl⟩ := hpma
  obtain ⟨N, sw, hN, hsw, hprod, hsplit⟩ := split_misaligned_run addr width hw spl σ
  have hmain : ∃ r σ',
      (checked_mem_write (.Physaddr addr) width data access .PBMT_PMA .User () aq rl con).run σ =
        .ok r σ' ∧
      r = .Ok true ∧ σ'.regs = σ.regs ∧ StateRel (writeMemBytes u addr data) σ' := by
    unfold checked_mem_write
    apply sailME_run_ex
    rw [exceptT_bind_run _ _ σ (by
      rw [exceptT_bind_lift_run _ _ σ hspl]
      rfl)]
    rw [exceptT_bind_lift_run _ _ σ hsplit]
    simp only [misaligned_order, sys_misaligned_order_decreasing, Bool.false_eq_true, ↓reduceIte,
      bits_of_physaddr, Int.toNat_zero, Int.toNat_natCast]
    rw [exceptT_bind_lift_run _ _ σ hwk_run]
    simp only [bind_assoc]
    let Inv : Nat → (Bool × Nat × Bool) → SailState → Prop :=
      fun rem st s =>
        s.regs = σ.regs ∧
        StateRel (writeMemPrefix u addr data ((N - rem) * sw)) s ∧
        st.2.2 = true ∧
        (if rem = 0 then st.1 = true ∧ st.2.1 = N - 1
         else st.1 = false ∧ st.2.1 + rem = N)
    apply exceptT_bind_untilFuelM_ex (Inv := Inv) (hrem := hN)
    · refine ⟨rfl, ?_, rfl, ?_⟩
      · simp only [Nat.sub_self, Nat.zero_mul, writeMemPrefix_zero]; exact hrel
      · have hNe0 : N ≠ 0 := by omega
        simp [hNe0]
    · intro k ⟨finished, off, ws⟩ s ⟨hregs, hrel_s, hws, hst⟩
      subst hws
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hst
      rcases hst with ⟨rfl, hsum⟩
      have hNmk : N - (k + 1) = off := by omega
      rw [hNmk] at hrel_s
      have hadd : Sail.BitVec.addInt addr ((off : Int) * (sw : Int)) =
          addr + BitVec.ofNat 64 (off * sw) := by
        have : (off : Int) * (sw : Int) = ((off * sw : Nat) : Int) := (Int.natCast_mul off sw).symm
        rw [this, addInt_nat_eq_ofNat]
      have hsub : ValidMemRange (addr + BitVec.ofNat 64 (off * sw)) sw := by
        apply hvalid.sub hsw
        have h1 : off * sw + sw = (off + 1) * sw := (Nat.succ_mul off sw).symm
        have h2 : (off + 1) * sw ≤ N * sw := Nat.mul_le_mul_right sw (by omega)
        omega
      have hsw_lt : sw < 2 ^ 64 := by have := hsub.1; omega
      let hi_idx := (8 * ((off : Int) + 1) * (sw : Int) - 1).toNat
      let lo_idx := (8 * (off : Int) * (sw : Int)).toNat
      let wval : BitVec (8 * sw) :=
        (Sail.BitVec.extractLsb data hi_idx lo_idx).setWidth (8 * sw)
      obtain ⟨s', hwram, hregs', hrel_s'⟩ := write_ram_run hrel_s wk hwk _ wval hsub.1
      let b := (off == ((N : Int) - 1).toNat)
      let next_i := if b then off else ((off : Int) + 1).toNat
      refine ⟨(b, next_i, true), s', b, ?_, rfl, ?_, ?_⟩
      · dsimp only
        rw [exceptT_bind_lift_run _ _ s (by rfl : (LeanRV64D.assert true "loop dummy assert").run s = .ok () s)]
        have hpaddr : physaddr.Physaddr (Sail.BitVec.addInt addr ((off : Int) * (sw : Int))) =
            physaddr.Physaddr (addr + BitVec.ofNat 64 (off * sw)) := congrArg physaddr.Physaddr hadd
        rw [hpaddr]
        rw [exceptT_bind_lift_run _ _ s (by exact pmpCheck_user_run hrel_s _ sw hsw hsw_lt access (hrwx s))]
        rw [exceptT_bind_lift_run _ _ s (by exact within_mmio_writable_false hrel_s hsub hsw)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bind_assoc, exceptT_bind_lift_run _ _ s (by exact hwram)]
        cases hb : (off == ((N : Int) - 1).toNat) <;> simp [b, next_i, hb]
      · simp only [b, beq_iff_eq]; omega
      · refine ⟨hregs'.trans hregs, ?_, rfl, ?_⟩
        · have hNmk' : N - k = off + 1 := by omega
          rw [hNmk', Nat.succ_mul]
          have hstep_eq : writeMemBytes (writeMemPrefix u addr data (off * sw))
              (addr + BitVec.ofNat 64 (off * sw)) wval =
              writeMemPrefix u addr data (off * sw + sw) := by
            apply writeMemPrefix_step u addr data hvalid.1 (by
              have h1 : off * sw + sw = (off + 1) * sw := (Nat.succ_mul off sw).symm
              have h2 : (off + 1) * sw ≤ N * sw := Nat.mul_le_mul_right sw (by omega)
              omega)
            intro i hi
            apply BitVec.eq_of_getLsbD_eq
            intro bit hbit
            dsimp only [wval, Sail.BitVec.extractLsb]
            have hlo : lo_idx = 8 * off * sw := by
              dsimp only [lo_idx]
              have : 8 * (off : Int) * (sw : Int) = ((8 * off * sw : Nat) : Int) := by
                simp [Int.natCast_mul]
              rw [this, Int.toNat_natCast]
            have hhi : hi_idx = 8 * (off + 1) * sw - 1 := by
              dsimp only [hi_idx]
              have h1 : 8 * ((off : Int) + 1) * (sw : Int) = ((8 * (off + 1) * sw : Nat) : Int) := by
                simp [Int.natCast_mul, Int.natCast_add]
              rw [h1]
              have : 0 < 8 * (off + 1) * sw := Nat.mul_pos (by omega) hsw
              omega
            have h8sum : 8 * off * sw + 8 * sw = 8 * (off + 1) * sw := by
              rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
            have hlen : hi_idx - lo_idx + 1 = 8 * sw := by rw [hhi, hlo]; omega
            simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hbit, decide_true,
              Bool.true_and]
            have h1 : 8 * i + bit < 8 * sw := by omega
            simp only [h1, decide_true, Bool.true_and]
            rw [BitVec.getLsbD_extractLsb, hlen, hlo]
            simp only [h1, decide_true, Bool.true_and]
            have hidx : 8 * off * sw + (8 * i + bit) = 8 * (off * sw + i) + bit := by
              rw [Nat.mul_add, Nat.mul_assoc]; omega
            rw [hidx]
          rw [← hstep_eq]
          exact hrel_s'
        · cases k with
          | zero =>
            have hb : b = true := by simp only [b, beq_iff_eq]; omega
            simp [hb, next_i]; omega
          | succ k' =>
            have hb : b = false := by simp only [b, beq_eq_false_iff_ne]; omega
            simp [hb, next_i]; omega
    · intro ⟨_, _, ws'⟩ s' ⟨hregs', hrel', hws', _⟩
      subst hws'
      refine ⟨.Ok true, s', rfl, rfl, hregs', ?_⟩
      rw [Nat.sub_zero, hprod] at hrel'
      exact hrel'
  obtain ⟨_, σ', hrun, rfl, hregs, hrel'⟩ := hmain
  exact ⟨σ', hrun, hregs, hrel'⟩

theorem mem_write_value_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (data : BitVec (8 * width))
    (access : MemoryAccessType mem_payload) (aq rl con : Bool)
    (hrwx : ∀ s : SailState, (pmpCheckRWX 0x1F#8 access).run s = .ok true s)
    (hpma : ∃ spl, (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width con).run σ =
      .ok (.Ok { splittable := spl, granule_size_exp := 0 }) σ)
    (wk : write_kind)
    (hwk_run : (write_kind_of_flags aq rl con).run σ = .ok wk σ)
    (hwk : wk = .Write_plain ∨ wk = .Write_RISCV_conditional ∨
      wk = .Write_RISCV_conditional_release ∨ wk = .Write_RISCV_conditional_strong_release) :
    ∃ σ', (mem_write_value (.Physaddr addr) width data access .PBMT_PMA aq rl con).run σ =
      .ok (.Ok true) σ' ∧
      σ'.regs = σ.regs ∧
      StateRel (writeMemBytes u addr data) σ' := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  obtain ⟨σ', hchk, hregs, hrel'⟩ :=
    checked_mem_write_run hrel addr width hw hvalid data access aq rl con hrwx hpma wk hwk_run hwk
  refine ⟨σ', ?_, hregs, hrel'⟩
  unfold mem_write_value mem_write_value_meta mem_write_value_priv_meta
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [sailM_bind_run _ _ _ (effectivePrivilege_run hrel access hmprv)]
  rw [sailM_bind_run _ _ _ (by exact hchk)]
  rfl

/-! ## 7. `vmem_read`, `vmem_write`, Fetch, and Atomic/LR/SC Helpers -/

theorem memory_exception_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (exc : ExceptionType) :
    (memory_exception (.Virtaddr addr) exc).run σ =
      .ok (.Trap (.User, make_sync_exception exc addr, u.pc)) σ := by
  unfold memory_exception trap
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rfl

private theorem split_on_page_boundary_run (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (σ : SailState) :
    ∃ p q : Int, (split_on_page_boundary addr width).run σ = .ok (p, q) σ := by
  unfold split_on_page_boundary
  dsimp only
  split
  · exact ⟨(width : Int), 0, rfl⟩
  · rename_i hnot
    have hlt : ((2 ^i 3) -i (Sail.BitVec.toNatInt (Sail.BitVec.extractLsb addr (3 -i 1) 0)) <b
        (width : Int)) = true := by
      -- Since `addr` and `addr + width - 1` cross a 4096-byte page boundary,
      -- `addr % 4096 + width > 4096`, hence `addr % 8 ≥ 8 - width + 1`.
      have hmask : Sail.BitVec.updateSubrange ((ones (n := (Sail.BitVec.length addr))) : BitVec 64)
          (LeanRV64D.Functions.pagesize_bits -i 1) 0 (zeros (n := ((12 -i 1) -i (0 -i 1)))) = ~~~0xFFF#64 := by
        simp only [Sail.BitVec.length]
        decide
      rw [hmask] at hnot
      have hsub1 : (Sail.BitVec.subInt (Sail.BitVec.addInt addr (width : Int)) 1) =
          addr + BitVec.ofNat 64 (width - 1) := by
        simp only [Sail.BitVec.subInt, Sail.BitVec.addInt]
        rcases hw with rfl | rfl | rfl | rfl <;> bv_decide
      rw [hsub1] at hnot
      have hne : (addr &&& ~~~0xFFF#64) ≠ ((addr + BitVec.ofNat 64 (width - 1)) &&& ~~~0xFFF#64) := by
        intro heq; apply hnot; rw [heq]; exact BEq.rfl
      have hrem : 8 - (Sail.BitVec.extractLsb addr 2 0).toNat < width := by
        simp only [Sail.BitVec.extractLsb]
        clear hmask hnot hsub1
        rcases hw with rfl | rfl | rfl | rfl
        · exfalso; apply hne; bv_decide
        · have : BitVec.extractLsb 2 0 addr = 7#3 := by bv_decide
          rw [this]; decide
        · have : (BitVec.extractLsb 2 0 addr).toNat ≥ 5 := by
            have : BitVec.extractLsb 2 0 addr = 5#3 ∨ BitVec.extractLsb 2 0 addr = 6#3 ∨
                BitVec.extractLsb 2 0 addr = 7#3 := by bv_decide
            rcases this with h | h | h <;> rw [h] <;> decide
          omega
        · have : (BitVec.extractLsb 2 0 addr).toNat ≥ 1 := by
            have : BitVec.extractLsb 2 0 addr ≠ 0#3 := by bv_decide
            have h0 : (BitVec.extractLsb 2 0 addr).toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq h)
            omega
          omega
      simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, decide_eq_true_eq]
      change (8 : Int) - ((Sail.BitVec.extractLsb addr 2 0).toNat : Int) < (width : Int)
      omega
    simp only [LeanRV64D.assert, PreSail.assert, hlt, ↓reduceIte, pure_bind]
    exact ⟨_, _, rfl⟩

private theorem updateSubrange_full {w : Nat} (x y : BitVec w) (hw : 0 < w) :
    Sail.BitVec.updateSubrange x (w - 1) 0 (y.setWidth _) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  dsimp only [Sail.BitVec.updateSubrange]
  rw [updateSubrange'_getLsbD x _ hk]
  have hlt : k < w - 1 + 1 := by omega
  simp [hlt]

private theorem extractLsb_full {w : Nat} (x : BitVec w) (hw : 0 < w) :
    (Sail.BitVec.extractLsb x (w - 1) 0).setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb, hk,
    decide_true, Bool.true_and, Nat.zero_add]
  have hlt : k < w - 1 + 1 := by omega
  simp [hlt]

private theorem translate_and_read_value_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (access : MemoryAccessType mem_payload) (aq rl res : Bool)
    (hss : (is_shadow_stack_access access).run σ = .ok false σ)
    (hnot_rl : ¬ (aq = false ∧ rl = true))
    (hrwx : (pmpCheckRWX 0x1F#8 access).run σ = .ok true σ)
    (hpma : ∃ spl, (check_pma_with_pmp_priority access .PBMT_PMA .User (.Physaddr addr) width res).run σ =
      .ok (.Ok { splittable := spl, granule_size_exp := 0 }) σ)
    (rk : read_kind)
    (hrk_run : (read_kind_of_flags aq rl res).run σ = .ok rk σ)
    (hrk : rk = .Read_plain ∨ rk = .Read_ifetch ∨ rk = .Read_RISCV_reserved ∨
      rk = .Read_RISCV_reserved_acquire ∨ rk = .Read_RISCV_reserved_strong_acquire) :
    (translate_and_read_value (.Virtaddr addr) width access aq rl res).run σ =
      .ok (.Ok (.Physaddr addr, readMemBytes u addr width)) σ := by
  unfold translate_and_read_value
  rw [sailM_bind_run _ _ _ (translateAddr_run hrel addr access hss)]
  dsimp only
  rw [sailM_bind_run _ _ _ (mem_read_run hrel addr width hw hvalid access aq rl res hnot_rl hrwx hpma rk hrk_run hrk)]
  rfl

/-! ### Data Loads (`vmem_read_addr_data_run`, `vmem_read_data_run`) -/

theorem vmem_read_addr_data_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width) :
    (vmem_read_addr (.Virtaddr addr) width (.Load .Data) false false false).run σ =
      .ok (.Ok (readMemBytes u addr width)) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  obtain ⟨p, q, hsplit⟩ := split_on_page_boundary_run addr width hw σ
  unfold vmem_read_addr
  apply sailME_run_eq
  left
  have hplat : plat_misaligned_exception (.Load .Data) false = none := rfl
  simp only [hplat, pure_bind, ite_self, bits_of_virtaddr]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel (.Load .Data) hmprv)]
  rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
  have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
  have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else (width : Int)) = (width : Int) := by
    simp [hnot_bare]
  simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hacc_w]
  have htr : (translate_and_read_value (.Virtaddr addr) (width : Int).toNat (.Load .Data) false false false).run σ =
      .ok (.Ok (.Physaddr addr, readMemBytes u addr width)) σ :=
    translate_and_read_value_run hrel addr width hw hvalid (.Load .Data) false false false
      rfl (by decide) rfl
      ⟨_, check_pma_with_pmp_priority_ram_load_store_run hrel addr width hvalid.1 (.Load .Data) (Or.inl rfl)⟩
      .Read_plain rfl (Or.inl rfl)
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ htr]
    rfl)]
  have hwpos : 0 < 8 * width := by rcases hw with rfl | rfl | rfl | rfl <;> omega
  have hidx : (8 * (width : Int) - 1).toNat = 8 * width - 1 := by
    have : 8 * (width : Int) = ((8 * width : Nat) : Int) := by simp [Int.natCast_mul]
    rw [this]; omega
  have hupd : Sail.BitVec.updateSubrange (zeros (n := 8 * width)) (8 * (width : Int) - 1).toNat 0
      ((readMemBytes u addr width).setWidth _) = readMemBytes u addr width := by
    rw [hidx]
    exact updateSubrange_full _ _ hwpos
  change EStateM.Result.ok (Except.ok (Sail.Result.Ok
    (Sail.BitVec.updateSubrange (zeros (n := 8 * width)) (8 * (width : Int) - 1).toNat 0
      ((readMemBytes u addr width).setWidth _)))) σ = _
  rw [hupd]

theorem vmem_read_data_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange (u.getX rs1 + offset) width) :
    (vmem_read (.Regidx rs1) offset width (.Load .Data) false false false).run σ =
      .ok (.Ok (readMemBytes u (u.getX rs1 + offset) width)) σ := by
  unfold vmem_read
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (get_transformed_data_addr_run hrel rs1 offset (.Load .Data) width)]
    rfl)]
  exact exceptT_lift_run _ σ (vmem_read_addr_data_run hrel (u.getX rs1 + offset) width hw hvalid)

theorem vmem_read_data_1_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 1) :
    (vmem_read (.Regidx rs1) offset 1 (.Load .Data) false false false).run σ =
      .ok (.Ok (u.read8 (u.getX rs1 + offset))) σ :=
  vmem_read_data_run hrel rs1 offset 1 (Or.inl rfl) hvalid

theorem vmem_read_data_2_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 2) :
    (vmem_read (.Regidx rs1) offset 2 (.Load .Data) false false false).run σ =
      .ok (.Ok (u.read16 (u.getX rs1 + offset))) σ :=
  vmem_read_data_run hrel rs1 offset 2 (Or.inr (Or.inl rfl)) hvalid

theorem vmem_read_data_4_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 4) :
    (vmem_read (.Regidx rs1) offset 4 (.Load .Data) false false false).run σ =
      .ok (.Ok (u.read32 (u.getX rs1 + offset))) σ := by
  rw [← readMemBytes_4]
  exact vmem_read_data_run hrel rs1 offset 4 (Or.inr (Or.inr (Or.inl rfl))) hvalid

theorem vmem_read_data_8_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 8) :
    (vmem_read (.Regidx rs1) offset 8 (.Load .Data) false false false).run σ =
      .ok (.Ok (u.read64 (u.getX rs1 + offset))) σ := by
  rw [← readMemBytes_8]
  exact vmem_read_data_run hrel rs1 offset 8 (Or.inr (Or.inr (Or.inr rfl))) hvalid

/-! ### Data Stores (`vmem_write_addr_data_run`, `vmem_write_data_run`) -/

theorem vmem_write_addr_data_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width) (data : BitVec (8 * width)) :
    ∃ σ', (vmem_write_addr (.Virtaddr addr) width data (.Store .Data) false false false).run σ =
      .ok (.Ok true) σ' ∧
      StateRel (writeMemBytes u addr data) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  obtain ⟨p, q, hsplit⟩ := split_on_page_boundary_run addr width hw σ
  have hpma := check_pma_with_pmp_priority_ram_load_store_run hrel addr width hvalid.1 (.Store .Data) (Or.inr rfl)
  have hea := mem_write_ea_run hrel addr width hw hvalid (.Store .Data) false false false
    rfl ⟨_, hpma⟩ .Write_plain rfl
  have hwpos : 0 < 8 * width := by rcases hw with rfl | rfl | rfl | rfl <;> omega
  have hextr : (Sail.BitVec.extractLsb data (8 * (width : Int) - 1).toNat 0).setWidth (8 * width) = data := by
    have hidx : (8 * (width : Int) - 1).toNat = 8 * width - 1 := by
      have : 8 * (width : Int) = ((8 * width : Nat) : Int) := by simp [Int.natCast_mul]
      rw [this]; omega
    rw [hidx]
    exact extractLsb_full data hwpos
  obtain ⟨σ', hwr, hregs, hrel'⟩ := mem_write_value_run hrel addr width hw hvalid data
    (.Store .Data) false false false (fun _ => rfl) ⟨_, hpma⟩ .Write_plain rfl (Or.inl rfl)
  refine ⟨σ', ?_, hrel', by rw [hregs]⟩
  unfold vmem_write_addr
  apply sailME_run_eq
  left
  have hplat : plat_misaligned_exception (.Store .Data) false = none := rfl
  simp only [hplat, pure_bind, ite_self, bits_of_virtaddr]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel (.Store .Data) hmprv)]
  rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
  have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
  have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else (width : Int)) = (width : Int) := by
    simp [hnot_bare]
  simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hacc_w, Int.toNat_natCast]
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (translateAddr_run hrel addr (.Store .Data) rfl)]
    have hissc : is_store_conditional (.Store mem_payload.Data) = false := rfl
    simp only [hissc, BEq.rfl]
    rw [exceptT_bind_lift_run _ _ σ (by rfl : (LeanRV64D.assert true "sys/vmem_utils.sail:231.48-231.49").run σ = .ok () σ)]
    rw [exceptT_bind_lift_run _ _ σ hea]
    dsimp only
    rw [hextr]
    rw [exceptT_bind_lift_run _ _ σ hwr]
    rfl)]
  rfl

theorem vmem_write_data_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64) (width : Nat)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hvalid : ValidMemRange (u.getX rs1 + offset) width) (data : BitVec (8 * width)) :
    ∃ σ', (vmem_write (.Regidx rs1) offset width data (.Store .Data) false false false).run σ =
      .ok (.Ok true) σ' ∧
      StateRel (writeMemBytes u (u.getX rs1 + offset) data) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  obtain ⟨σ', hwr, hrel', hnpc⟩ := vmem_write_addr_data_run hrel (u.getX rs1 + offset) width hw hvalid data
  refine ⟨σ', ?_, hrel', hnpc⟩
  unfold vmem_write
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (get_transformed_data_addr_run hrel rs1 offset (.Store .Data) width)]
    rfl)]
  exact exceptT_lift_run _ σ hwr

theorem vmem_write_data_1_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 1) (data : BitVec 8) :
    ∃ σ', (vmem_write (.Regidx rs1) offset 1 data (.Store .Data) false false false).run σ =
      .ok (.Ok true) σ' ∧
      StateRel (u.write8 (u.getX rs1 + offset) data) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  rw [← writeMemBytes_1]
  exact vmem_write_data_run hrel rs1 offset 1 (Or.inl rfl) hvalid data

theorem vmem_write_data_2_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 2) (data : BitVec 16) :
    ∃ σ', (vmem_write (.Regidx rs1) offset 2 data (.Store .Data) false false false).run σ =
      .ok (.Ok true) σ' ∧
      StateRel (u.write16 (u.getX rs1 + offset) data) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  rw [← writeMemBytes_2]
  exact vmem_write_data_run hrel rs1 offset 2 (Or.inr (Or.inl rfl)) hvalid data

theorem vmem_write_data_4_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 4) (data : BitVec 32) :
    ∃ σ', (vmem_write (.Regidx rs1) offset 4 data (.Store .Data) false false false).run σ =
      .ok (.Ok true) σ' ∧
      StateRel (u.write32 (u.getX rs1 + offset) data) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  rw [← writeMemBytes_4]
  exact vmem_write_data_run hrel rs1 offset 4 (Or.inr (Or.inr (Or.inl rfl))) hvalid data

theorem vmem_write_data_8_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (offset : BitVec 64)
    (hvalid : ValidMemRange (u.getX rs1 + offset) 8) (data : BitVec 64) :
    ∃ σ', (vmem_write (.Regidx rs1) offset 8 data (.Store .Data) false false false).run σ =
      .ok (.Ok true) σ' ∧
      StateRel (u.write64 (u.getX rs1 + offset) data) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  rw [← writeMemBytes_8]
  exact vmem_write_data_run hrel rs1 offset 8 (Or.inr (Or.inr (Or.inr rfl))) hvalid data

/-! ### Instruction Fetch (`mem_read_fetch_run`, `vmem_read_addr_fetch_run`) -/

theorem mem_read_fetch_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw : width = 2 ∨ width = 4)
    (hvalid : ValidMemRange addr width)
    (halign : is_aligned_paddr (.Physaddr addr) width = true) :
    (mem_read (.InstructionFetch ()) .PBMT_PMA (.Physaddr addr) width false false false).run σ =
      .ok (.Ok (readMemBytes u addr width)) σ := by
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by
    rcases hw with rfl | rfl <;> simp
  exact mem_read_run hrel addr width hw' hvalid (.InstructionFetch ()) false false false
    (by decide) rfl
    ⟨_, check_pma_with_pmp_priority_ram_aligned_run hrel addr width hvalid.1 halign (.InstructionFetch ()) false trivial⟩
    .Read_plain rfl (Or.inl rfl)

theorem vmem_read_addr_fetch_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (hvalid : ValidMemRange addr 2)
    (halign : is_aligned_paddr (.Physaddr addr) 2 = true) :
    (vmem_read_addr (.Virtaddr addr) 2 (.InstructionFetch ()) false false false).run σ =
      .ok (.Ok (u.read16 addr)) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  obtain ⟨p, q, hsplit⟩ := split_on_page_boundary_run addr 2 (Or.inr (Or.inl rfl)) σ
  unfold vmem_read_addr
  apply sailME_run_eq
  left
  have hplat : plat_misaligned_exception (.InstructionFetch ()) false = none := rfl
  simp only [hplat, pure_bind, ite_self, bits_of_virtaddr]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel (.InstructionFetch ()) hmprv)]
  rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
  have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
  have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else ((2 : Nat) : Int)) = ((2 : Nat) : Int) := by
    simp [hnot_bare]
  simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hacc_w]
  have htr : (translate_and_read_value (.Virtaddr addr) ((2 : Nat) : Int).toNat
      (.InstructionFetch ()) false false false).run σ =
      .ok (.Ok (.Physaddr addr, readMemBytes u addr 2)) σ :=
    translate_and_read_value_run hrel addr 2 (Or.inr (Or.inl rfl)) hvalid
      (.InstructionFetch ()) false false false rfl (by decide) rfl
      ⟨_, check_pma_with_pmp_priority_ram_aligned_run hrel addr 2 hvalid.1 halign (.InstructionFetch ()) false trivial⟩
      .Read_plain rfl (Or.inl rfl)
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ htr]
    rfl)]
  have hupd : Sail.BitVec.updateSubrange (zeros (n := 16)) 15 0
      ((readMemBytes u addr 2).setWidth 16) = u.read16 addr := by
    rw [readMemBytes_2]
    exact updateSubrange_full _ _ (by omega)
  exact congrArg (fun x => EStateM.Result.ok (Except.ok (Sail.Result.Ok x)) σ) hupd

/-! ### Atomics & LR/SC (`mem_read_amo`, `mem_write_ea_amo`, `mem_write_value_amo`, `vmem_read_addr_amo`, `vmem_write_addr_amo`, `vmem_read_lr`, `vmem_write_sc`) -/

private theorem read_kind_reserved_ok (aq rl : Bool) (σ : SailState) :
    ∃ rk, (read_kind_of_flags aq (aq && rl) true).run σ = .ok rk σ ∧
      (rk = .Read_plain ∨ rk = .Read_ifetch ∨ rk = .Read_RISCV_reserved ∨
        rk = .Read_RISCV_reserved_acquire ∨ rk = .Read_RISCV_reserved_strong_acquire) := by
  cases aq <;> cases rl
  · exact ⟨.Read_RISCV_reserved, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨.Read_RISCV_reserved, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨.Read_RISCV_reserved_acquire, rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨.Read_RISCV_reserved_strong_acquire, rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

private theorem write_kind_cond_ok (aq rl : Bool) (σ : SailState) :
    ∃ wk, (write_kind_of_flags (aq && rl) rl true).run σ = .ok wk σ ∧
      (wk = .Write_plain ∨ wk = .Write_RISCV_conditional ∨
        wk = .Write_RISCV_conditional_release ∨ wk = .Write_RISCV_conditional_strong_release) := by
  cases aq <;> cases rl
  · exact ⟨.Write_RISCV_conditional, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨.Write_RISCV_conditional_release, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨.Write_RISCV_conditional, rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨.Write_RISCV_conditional_strong_release, rfl, Or.inr (Or.inr (Or.inr rfl))⟩

theorem mem_write_ea_amo_aligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw : width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (halign : is_aligned_paddr (.Physaddr addr) width = true)
    (op : amoop) (aq rl : Bool) :
    (mem_write_ea (.Physaddr addr) width (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA
      (aq && rl) rl true).run σ = .ok (.Ok ()) σ := by
  obtain ⟨wk, hwk_run, _⟩ := write_kind_cond_ok aq rl σ
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by rcases hw with rfl | rfl <;> simp
  have hle8 : width ≤ 8 := by rcases hw with rfl | rfl <;> omega
  exact mem_write_ea_run hrel addr width hw' hvalid (.Atomic (op, aq, rl, .Data, .Data))
    (aq && rl) rl true rfl
    ⟨_, check_pma_with_pmp_priority_ram_aligned_run hrel addr width hvalid.1 halign _ true ⟨rfl, Or.inr hle8⟩⟩
    wk hwk_run

theorem mem_read_amo_aligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw : width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (halign : is_aligned_paddr (.Physaddr addr) width = true)
    (op : amoop) (aq rl : Bool) :
    (mem_read (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA (.Physaddr addr) width
      aq (aq && rl) true).run σ = .ok (.Ok (readMemBytes u addr width)) σ := by
  obtain ⟨rk, hrk_run, hrk⟩ := read_kind_reserved_ok aq rl σ
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by rcases hw with rfl | rfl <;> simp
  have hle8 : width ≤ 8 := by rcases hw with rfl | rfl <;> omega
  have hnot_rl : ¬ (aq = false ∧ (aq && rl) = true) := by cases aq <;> simp
  exact mem_read_run hrel addr width hw' hvalid (.Atomic (op, aq, rl, .Data, .Data))
    aq (aq && rl) true hnot_rl rfl
    ⟨_, check_pma_with_pmp_priority_ram_aligned_run hrel addr width hvalid.1 halign _ true ⟨rfl, Or.inr hle8⟩⟩
    rk hrk_run hrk

theorem mem_write_value_amo_aligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw : width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (halign : is_aligned_paddr (.Physaddr addr) width = true)
    (data : BitVec (8 * width)) (op : amoop) (aq rl : Bool) :
    ∃ σ', (mem_write_value (.Physaddr addr) width data (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA
      (aq && rl) rl true).run σ = .ok (.Ok true) σ' ∧
      σ'.regs = σ.regs ∧
      StateRel (writeMemBytes u addr data) σ' := by
  obtain ⟨wk, hwk_run, hwk⟩ := write_kind_cond_ok aq rl σ
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by rcases hw with rfl | rfl <;> simp
  have hle8 : width ≤ 8 := by rcases hw with rfl | rfl <;> omega
  exact mem_write_value_run hrel addr width hw' hvalid data (.Atomic (op, aq, rl, .Data, .Data))
    (aq && rl) rl true (fun _ => rfl)
    ⟨_, check_pma_with_pmp_priority_ram_aligned_run hrel addr width hvalid.1 halign _ true ⟨rfl, Or.inr hle8⟩⟩
    wk hwk_run hwk

theorem vmem_read_addr_amo_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (hres : PlatformAxioms u)
    (addr : BitVec 64) (width : Nat) (hw : width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (halign : is_aligned_paddr (.Physaddr addr) width = true)
    (op : amoop) (aq rl : Bool) :
    (vmem_read_addr (.Virtaddr addr) width (.Atomic (op, aq, rl, .Data, .Data))
      aq (aq && rl) true).run σ = .ok (.Ok (readMemBytes u addr width)) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by rcases hw with rfl | rfl <;> simp
  obtain ⟨p, q, hsplit⟩ := split_on_page_boundary_run addr width hw' σ
  obtain ⟨rk, hrk_run, hrk⟩ := read_kind_reserved_ok aq rl σ
  have hle8 : width ≤ 8 := by rcases hw with rfl | rfl <;> omega
  have hnot_rl : ¬ (aq = false ∧ (aq && rl) = true) := by cases aq <;> simp
  have hvalign : is_aligned_vaddr (.Virtaddr addr) width = true := halign
  unfold vmem_read_addr
  apply sailME_run_eq
  left
  simp only [hvalign, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    pure_bind, bits_of_virtaddr]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel _ hmprv)]
  rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
  have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
  have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else (width : Int)) = (width : Int) := by
    simp [hnot_bare]
  simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hacc_w]
  have htr : (translate_and_read_value (.Virtaddr addr) (width : Int).toNat
      (.Atomic (op, aq, rl, .Data, .Data)) aq (aq && rl) true).run σ =
      .ok (.Ok (.Physaddr addr, readMemBytes u addr width)) σ :=
    translate_and_read_value_run hrel addr width hw' hvalid
      (.Atomic (op, aq, rl, .Data, .Data)) aq (aq && rl) true rfl hnot_rl rfl
      ⟨_, check_pma_with_pmp_priority_ram_aligned_run hrel addr width hvalid.1 halign _ true ⟨rfl, Or.inr hle8⟩⟩
      rk hrk_run hrk
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ htr]
    have hbe : (width == (width : Int).toNat) = true := by simp
    simp only [hbe, bind_assoc]
    rw [exceptT_bind_lift_run _ _ σ (by rfl : (LeanRV64D.assert true "sys/vmem_utils.sail:136.36-136.37").run σ = .ok () σ)]
    rw [hres.load_eq]
    rw [exceptT_bind_lift_run _ _ σ (sailM_pure_run () σ)]
    rfl)]
  have hwpos : 0 < 8 * width := by rcases hw with rfl | rfl <;> omega
  have hidx : (8 * (width : Int) - 1).toNat = 8 * width - 1 := by
    have : 8 * (width : Int) = ((8 * width : Nat) : Int) := by simp [Int.natCast_mul]
    rw [this]; omega
  have hupd : Sail.BitVec.updateSubrange (zeros (n := 8 * width)) (8 * (width : Int) - 1).toNat 0
      ((readMemBytes u addr width).setWidth _) = readMemBytes u addr width := by
    rw [hidx]
    exact updateSubrange_full _ _ hwpos
  change EStateM.Result.ok (Except.ok (Sail.Result.Ok
    (Sail.BitVec.updateSubrange (zeros (n := 8 * width)) (8 * (width : Int) - 1).toNat 0
      ((readMemBytes u addr width).setWidth _)))) σ = _
  rw [hupd]

theorem vmem_read_addr_amo_misaligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (addr : BitVec 64) (width : Nat) (hw : width = 4 ∨ width = 8)
    (hvalid : ValidMemRange addr width)
    (hnotal : is_aligned_paddr (.Physaddr addr) width = false)
    (op : amoop) (aq rl : Bool) :
    (vmem_read_addr (.Virtaddr addr) width (.Atomic (op, aq, rl, .Data, .Data))
      aq (aq && rl) true).run σ =
      .ok (.Err (.Trap (.User, make_sync_exception (.E_SAMO_Addr_Align ()) addr, u.pc))) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by rcases hw with rfl | rfl <;> simp
  obtain ⟨p, q, hsplit⟩ := split_on_page_boundary_run addr width hw' σ
  have hle8 : width ≤ 8 := by rcases hw with rfl | rfl <;> omega
  have hw_pos : 0 < width := by rcases hw with rfl | rfl <;> omega
  have hw_lt : width < 2 ^ 64 := by have := hvalid.1; omega
  have hvalign : is_aligned_vaddr (.Virtaddr addr) width = false := hnotal
  have hplat : plat_misaligned_exception (.Atomic (op, aq, rl, .Data, .Data)) true = none := rfl
  unfold vmem_read_addr
  apply sailME_run_eq
  right
  simp only [hvalign, hplat, LeanRV64D.Functions.not, Bool.not_false, ↓reduceIte,
    pure_bind, bits_of_virtaddr]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel _ hmprv)]
  rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
  have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
  have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else (width : Int)) = (width : Int) := by
    simp [hnot_bare]
  simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hacc_w]
  -- `translate_and_read_value` fails inside `checked_mem_read` with `E_SAMO_Addr_Align ()`
  have hpma_err : (check_pma_with_pmp_priority (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA .User
      (.Physaddr addr) width true).run σ = .ok (.Err (.E_SAMO_Addr_Align ())) σ := by
    unfold check_pma_with_pmp_priority
    rw [sailM_bind_run _ _ _ (pmaCheck_amo_misaligned_run hrel addr width hvalid.1 hnotal op aq rl (Or.inr hle8))]
    rw [sailM_bind_run _ _ _ (pmpCheck_user_run hrel addr width hw_pos hw_lt _ rfl)]
    rfl
  have hchk_err : (checked_mem_read (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA .User
      (.Physaddr addr) width aq (aq && rl) true false).run σ =
      .ok (.Err (.Physaddr addr, .E_SAMO_Addr_Align ())) σ := by
    unfold checked_mem_read
    apply sailME_run_eq
    right
    apply exceptT_bind_throw_run
    rw [exceptT_bind_lift_run _ _ σ hpma_err]
    exact exceptT_throw_run _ σ
  have hmr_err : (mem_read (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA (.Physaddr addr)
      width aq (aq && rl) true).run σ =
      .ok (.Err (.Physaddr addr, .E_SAMO_Addr_Align ())) σ := by
    unfold mem_read mem_read_priv mem_read_priv_meta
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
    rw [sailM_bind_run _ _ _ (effectivePrivilege_run hrel _ hmprv)]
    have hinner : (match (aq, aq && rl, true) with
      | (false, true, false) => LeanRV64D.sailThrow (exception.Error_not_implemented "load.rl")
      | (false, true, true) => LeanRV64D.sailThrow (exception.Error_not_implemented "lr.rl")
      | (_, _, _) => checked_mem_read (.Atomic (op, aq, rl, .Data, .Data)) .PBMT_PMA .User
          (.Physaddr addr) width aq (aq && rl) true false).run σ =
      .ok (.Err (.Physaddr addr, .E_SAMO_Addr_Align ())) σ := by
      cases aq <;> cases rl <;> exact hchk_err
    rw [bind_assoc, sailM_bind_run _ _ _ (by exact hinner)]
    rfl
  have htr_err : (translate_and_read_value (.Virtaddr addr) (width : Int).toNat (.Atomic (op, aq, rl, .Data, .Data))
      aq (aq && rl) true).run σ =
      .ok (.Err (.Trap (.User, make_sync_exception (.E_SAMO_Addr_Align ()) addr, u.pc))) σ := by
    unfold translate_and_read_value
    rw [sailM_bind_run _ _ _ (translateAddr_run hrel addr _ rfl)]
    dsimp only
    rw [sailM_bind_run _ _ _ (by exact hmr_err : (mem_read _ _ _ (width : Int).toNat _ _ _).run σ = _)]
    dsimp only
    have hoff : offset_virtaddr_by (.Virtaddr addr) (.Physaddr addr) (.Physaddr addr) = .Virtaddr addr := by
      simp only [offset_virtaddr_by, Sail.BitVec.extractLsb, LeanRV64D.Functions.xlen]
      have hsub0 : (addr - addr) = 0#64 := BitVec.sub_self addr
      congr 1
      have h0 : BitVec.extractLsb' 0 64 (addr - addr) = 0#64 := by rw [hsub0]; decide
      change addr + BitVec.extractLsb' 0 64 (addr - addr) = addr
      rw [h0]
      bv_decide
    rw [hoff, sailM_bind_run _ _ _ (memory_exception_run hrel addr (.E_SAMO_Addr_Align ()))]
    rfl
  apply exceptT_bind_throw_run
  rw [exceptT_bind_lift_run _ _ σ htr_err]
  exact exceptT_throw_run _ σ

/-! ### LR/SC Helpers (`vmem_read_lr_*`, `vmem_write_sc_*`) -/

theorem vmem_read_lr_aligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (hres : PlatformAxioms u)
    (rs1 : BitVec 5) (width : Nat) (hw : width = 4 ∨ width = 8)
    (hvalid : ValidMemRange (u.getX rs1) width)
    (halign : is_aligned_paddr (.Physaddr (u.getX rs1)) width = true)
    (aq rl : Bool) :
    (vmem_read (.Regidx rs1) (zeros (n := 64)) width (.LoadReserved (aq, rl, .Data))
      aq (aq && rl) true).run σ = .ok (.Ok (readMemBytes u (u.getX rs1) width)) σ := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by rcases hw with rfl | rfl <;> simp
  have hzero : u.getX rs1 + zeros (n := 64) = u.getX rs1 := by simp [zeros]
  obtain ⟨p, q, hsplit⟩ := split_on_page_boundary_run (u.getX rs1) width hw' σ
  obtain ⟨rk, hrk_run, hrk⟩ := read_kind_reserved_ok aq rl σ
  have hnot_rl : ¬ (aq = false ∧ (aq && rl) = true) := by cases aq <;> simp
  have hvalign : is_aligned_vaddr (.Virtaddr (u.getX rs1)) width = true := halign
  unfold vmem_read
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (get_transformed_data_addr_run hrel rs1 (zeros (n := 64)) _ width)]
    rfl)]
  rw [hzero]
  apply exceptT_lift_run _ σ
  unfold vmem_read_addr
  apply sailME_run_eq
  left
  simp only [hvalign, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    pure_bind, bits_of_virtaddr]
  rw [exceptT_bind_lift_run _ _ σ hsplit]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
  rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel _ hmprv)]
  rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
  have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
  have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else (width : Int)) = (width : Int) := by
    simp [hnot_bare]
  simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hacc_w]
  have htr : (translate_and_read_value (.Virtaddr (u.getX rs1)) (width : Int).toNat
      (.LoadReserved (aq, rl, .Data)) aq (aq && rl) true).run σ =
      .ok (.Ok (.Physaddr (u.getX rs1), readMemBytes u (u.getX rs1) width)) σ :=
    translate_and_read_value_run hrel (u.getX rs1) width hw' hvalid
      (.LoadReserved (aq, rl, .Data)) aq (aq && rl) true rfl hnot_rl rfl
      ⟨_, check_pma_with_pmp_priority_ram_aligned_run hrel (u.getX rs1) width hvalid.1 halign _ true rfl⟩
      rk hrk_run hrk
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ htr]
    have hbe : (width == (width : Int).toNat) = true := by simp
    simp only [hbe, bind_assoc]
    rw [exceptT_bind_lift_run _ _ σ (by rfl : (LeanRV64D.assert true "sys/vmem_utils.sail:136.36-136.37").run σ = .ok () σ)]
    rw [hres.load_eq]
    rw [exceptT_bind_lift_run _ _ σ (sailM_pure_run () σ)]
    rfl)]
  have hwpos : 0 < 8 * width := by rcases hw with rfl | rfl <;> omega
  have hidx : (8 * (width : Int) - 1).toNat = 8 * width - 1 := by
    have : 8 * (width : Int) = ((8 * width : Nat) : Int) := by simp [Int.natCast_mul]
    rw [this]; omega
  have hupd : Sail.BitVec.updateSubrange (zeros (n := 8 * width)) (8 * (width : Int) - 1).toNat 0
      ((readMemBytes u (u.getX rs1) width).setWidth _) = readMemBytes u (u.getX rs1) width := by
    rw [hidx]
    exact updateSubrange_full _ _ hwpos
  change EStateM.Result.ok (Except.ok (Sail.Result.Ok
    (Sail.BitVec.updateSubrange (zeros (n := 8 * width)) (8 * (width : Int) - 1).toNat 0
      ((readMemBytes u (u.getX rs1) width).setWidth _)))) σ = _
  rw [hupd]

theorem vmem_read_lr_misaligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (width : Nat)
    (hnotal : is_aligned_vaddr (.Virtaddr (u.getX rs1)) width = false)
    (aq rl : Bool) :
    (vmem_read (.Regidx rs1) (zeros (n := 64)) width (.LoadReserved (aq, rl, .Data))
      aq (aq && rl) true).run σ =
      .ok (.Err (.Trap (.User, make_sync_exception (.E_Load_Access_Fault ()) (u.getX rs1), u.pc))) σ := by
  have hzero : u.getX rs1 + zeros (n := 64) = u.getX rs1 := by simp [zeros]
  unfold vmem_read
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (get_transformed_data_addr_run hrel rs1 (zeros (n := 64)) _ width)]
    rfl)]
  rw [hzero]
  apply exceptT_lift_run _ σ
  unfold vmem_read_addr
  apply sailME_run_eq
  right
  have hplat : plat_misaligned_exception (.LoadReserved (aq, rl, .Data)) true = some .AccessFault := rfl
  simp only [hnotal, hplat, LeanRV64D.Functions.not, Bool.not_false, ↓reduceIte]
  apply exceptT_bind_throw_run
  rw [exceptT_bind_lift_run _ _ σ (memory_exception_run hrel (u.getX rs1) (.E_Load_Access_Fault ()))]
  simp only [pure_bind]
  exact exceptT_throw_run _ σ

theorem vmem_write_sc_misaligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (rs1 : BitVec 5) (width : Nat) (data : BitVec (8 * width))
    (hnotal : is_aligned_vaddr (.Virtaddr (u.getX rs1)) width = false)
    (aq rl : Bool) :
    (vmem_write (.Regidx rs1) (zeros (n := 64)) width data (.StoreConditional (aq, rl, .Data))
      (aq && rl) rl true).run σ =
      .ok (.Err (.Trap (.User, make_sync_exception (.E_SAMO_Access_Fault ()) (u.getX rs1), u.pc))) σ := by
  have hzero : u.getX rs1 + zeros (n := 64) = u.getX rs1 := by simp [zeros]
  unfold vmem_write
  apply sailME_run_eq
  left
  rw [exceptT_bind_run _ _ σ (by
    rw [exceptT_bind_lift_run _ _ σ (get_transformed_data_addr_run hrel rs1 (zeros (n := 64)) _ width)]
    rfl)]
  rw [hzero]
  apply exceptT_lift_run _ σ
  unfold vmem_write_addr
  apply sailME_run_eq
  right
  have hplat : plat_misaligned_exception (.StoreConditional (aq, rl, .Data)) true = some .AccessFault := rfl
  simp only [hnotal, hplat, LeanRV64D.Functions.not, Bool.not_false, ↓reduceIte]
  apply exceptT_bind_throw_run
  rw [exceptT_bind_lift_run _ _ σ (memory_exception_run hrel (u.getX rs1) (.E_SAMO_Access_Fault ()))]
  simp only [pure_bind]
  exact exceptT_throw_run _ σ

theorem vmem_write_sc_aligned_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (hres : PlatformAxioms u)
    (rs1 : BitVec 5) (width : Nat) (hw : width = 4 ∨ width = 8)
    (hvalid : ValidMemRange (u.getX rs1) width)
    (halign : is_aligned_paddr (.Physaddr (u.getX rs1)) width = true)
    (data : BitVec (8 * width)) (aq rl : Bool) :
    let ok := (u.reservation == some (u.getX rs1))
    ∃ σ', (vmem_write (.Regidx rs1) (zeros (n := 64)) width data (.StoreConditional (aq, rl, .Data))
      (aq && rl) rl true).run σ = .ok (.Ok ok) σ' ∧
      StateRel (if ok then writeMemBytes u (u.getX rs1) data else u) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  obtain ⟨ms, hms, _, _, hmprv, _, _⟩ := hrel.mstatus_ok
  have hw' : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 := by rcases hw with rfl | rfl <;> simp
  have hzero : u.getX rs1 + zeros (n := 64) = u.getX rs1 := by simp [zeros]
  obtain ⟨p, q, hsplit⟩ := split_on_page_boundary_run (u.getX rs1) width hw' σ
  have hvalign : is_aligned_vaddr (.Virtaddr (u.getX rs1)) width = true := halign
  have hw_pos : 0 < width := by rcases hw with rfl | rfl <;> omega
  have hwpos : 0 < 8 * width := by omega
  by_cases hok : (u.reservation == some (u.getX rs1)) = true
  · -- Reservation matches: store succeeds and writes memory
    obtain ⟨wk, hwk_run, hwk⟩ := write_kind_cond_ok aq rl σ
    have hpma := check_pma_with_pmp_priority_ram_aligned_run hrel (u.getX rs1) width hvalid.1 halign
      (.StoreConditional (aq, rl, .Data)) true rfl
    have hea := mem_write_ea_run hrel (u.getX rs1) width hw' hvalid (.StoreConditional (aq, rl, .Data))
      (aq && rl) rl true rfl ⟨_, hpma⟩ wk hwk_run
    have hextr : (Sail.BitVec.extractLsb data (8 * (width : Int) - 1).toNat 0).setWidth (8 * width) = data := by
      have hidx : (8 * (width : Int) - 1).toNat = 8 * width - 1 := by
        have : 8 * (width : Int) = ((8 * width : Nat) : Int) := by simp [Int.natCast_mul]
        rw [this]; omega
      rw [hidx]; exact extractLsb_full data hwpos
    obtain ⟨σ', hwr, hregs, hrel'⟩ := mem_write_value_run hrel (u.getX rs1) width hw' hvalid data
      (.StoreConditional (aq, rl, .Data)) (aq && rl) rl true (fun _ => rfl) ⟨_, hpma⟩ wk hwk_run hwk
    refine ⟨σ', ?_, by simp only [hok, ↓reduceIte]; exact hrel', by rw [hregs]⟩
    simp only [hok]
    unfold vmem_write
    apply sailME_run_eq
    left
    rw [exceptT_bind_run _ _ σ (by
      rw [exceptT_bind_lift_run _ _ σ (get_transformed_data_addr_run hrel rs1 (zeros (n := 64)) _ width)]
      rfl)]
    rw [hzero]
    apply exceptT_lift_run _ σ
    unfold vmem_write_addr
    apply sailME_run_eq
    left
    simp only [hvalign, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      pure_bind, bits_of_virtaddr]
    rw [exceptT_bind_lift_run _ _ σ hsplit]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
    rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel _ hmprv)]
    rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
    have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
    have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else (width : Int)) = (width : Int) := by
      simp [hnot_bare]
    simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [hacc_w, Int.toNat_natCast]
    rw [exceptT_bind_run _ _ σ (by
      rw [exceptT_bind_lift_run _ _ σ (translateAddr_run hrel (u.getX rs1) _ rfl)]
      have hissc : is_store_conditional (.StoreConditional (aq, rl, mem_payload.Data)) = true := rfl
      have hmr : match_reservation (bits_of_physaddr (.Physaddr (u.getX rs1))) = true := by
        simp only [bits_of_physaddr]; rw [hres.match_eq]; exact hok
      simp only [hissc, BEq.rfl, hmr, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [exceptT_bind_lift_run _ _ σ (by rfl : (LeanRV64D.assert true "sys/vmem_utils.sail:231.48-231.49").run σ = .ok () σ)]
      rw [exceptT_bind_lift_run _ _ σ hea]
      dsimp only
      rw [hextr]
      rw [exceptT_bind_lift_run _ _ σ hwr]
      rfl)]
    rfl
  · -- Reservation does not match: store fails (`Ok false`), state unchanged
    have hok' : (u.reservation == some (u.getX rs1)) = false := Bool.eq_false_iff.mpr hok
    refine ⟨σ, ?_, by simp only [hok', Bool.false_eq_true, ↓reduceIte]; exact hrel, rfl⟩
    simp only [hok']
    unfold vmem_write
    apply sailME_run_eq
    left
    rw [exceptT_bind_run _ _ σ (by
      rw [exceptT_bind_lift_run _ _ σ (get_transformed_data_addr_run hrel rs1 (zeros (n := 64)) _ width)]
      rfl)]
    rw [hzero]
    apply exceptT_lift_run _ σ
    unfold vmem_write_addr
    apply sailME_run_eq
    left
    simp only [hvalign, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      pure_bind, bits_of_virtaddr]
    rw [exceptT_bind_lift_run _ _ σ hsplit]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
    rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
    rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel _ hmprv)]
    rw [exceptT_bind_lift_run _ _ σ (translationMode_user_run hrel)]
    have hnot_bare : (SATPMode.Bare != SATPMode.Bare) = false := rfl
    have hacc_w : (if (SATPMode.Bare != SATPMode.Bare && q >b 0) = true then p else (width : Int)) = (width : Int) := by
      simp [hnot_bare]
    simp only [hnot_bare, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [hacc_w, Int.toNat_natCast]
    rw [exceptT_bind_run _ _ σ (by
      rw [exceptT_bind_lift_run _ _ σ (translateAddr_run hrel (u.getX rs1) _ rfl)]
      have hissc : is_store_conditional (.StoreConditional (aq, rl, mem_payload.Data)) = true := rfl
      have hmr : match_reservation (bits_of_physaddr (.Physaddr (u.getX rs1))) = false := by
        simp only [bits_of_physaddr]; rw [hres.match_eq]; exact hok'
      simp only [hissc, BEq.rfl, hmr, Bool.not_false, Bool.and_true, ↓reduceIte]
      rw [exceptT_bind_lift_run _ _ σ (by rfl : (LeanRV64D.assert true "sys/vmem_utils.sail:231.48-231.49").run σ = .ok () σ)]
      rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .mstatus σ hms)]
      rw [exceptT_bind_lift_run _ _ σ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
      rw [exceptT_bind_lift_run _ _ σ (effectivePrivilege_run hrel _ hmprv)]
      rw [exceptT_bind_lift_run _ _ σ (phys_access_check_ram_run hrel (u.getX rs1) width hw_pos hvalid halign (.StoreConditional (aq, rl, .Data)) true rfl rfl)]
      rfl)]
    rfl

end RV64.User.SailEquiv
