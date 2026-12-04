import RISCV.User.SailEquiv.Spec
import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.CsrHelpers
import RISCV.User.SailEquiv.Csr
import RISCV.User.SailEquiv.ControlHelpers

/-!
# Sail ↔ User Execution Equivalence Proofs: Zicsr Extension (User FP CSRs & Illegal CSR Gating)

Per-instruction execution equivalence proofs verified against `Generated/CheckStatements.lean`.
-/

set_option linter.unusedVariables false

namespace RV64.User.SailEquiv

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-! ## Read-only `SailM` helpers -/

private def ReadOnlyOk {α : Type} (m : SailM α) (σ : SailState) : Prop :=
  ∃ v, m.run σ = .ok v σ

private theorem readOnlyOk_pure {α : Type} (a : α) (σ : SailState) :
    ReadOnlyOk (pure a) σ :=
  ⟨a, rfl⟩

private theorem readOnlyOk_of_eq {α : Type} {m : SailM α} {σ : SailState} {a : α}
    (h : m.run σ = .ok a σ) : ReadOnlyOk m σ :=
  ⟨a, h⟩

private theorem readOnlyOk_readReg {u : State} {σ : SailState} (hrel : StateRel u σ)
    (r : Register) : ReadOnlyOk (LeanRV64D.readReg r) σ := by
  have hpop := hrel.regs_populated r
  cases hget : σ.regs.get? r with
  | none => simp [hget] at hpop
  | some v => exact ⟨v, sailM_readReg_run r σ hget⟩

private theorem readOnlyOk_bind {α β : Type} {m : SailM α} {f : α → SailM β} {σ : SailState}
    (hm : ReadOnlyOk m σ) (hf : ∀ a, ReadOnlyOk (f a) σ) :
    ReadOnlyOk (m >>= f) σ := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hf a
  exact ⟨b, by rw [sailM_bind_run _ _ _ ha]; exact hb⟩

private theorem readOnlyOk_ite {α : Type} (c : Bool) {t e : SailM α} {σ : SailState}
    (ht : ReadOnlyOk t σ) (he : ReadOnlyOk e σ) :
    ReadOnlyOk (if c then t else e) σ := by
  cases c <;> assumption

/-! ## `currentlyEnabled` and `stateen` helpers under `StateRel` -/

private theorem currentlyEnabled_Zicsr_run (σ : SailState) :
    (currentlyEnabled .Ext_Zicsr).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zvl32b_run (σ : SailState) :
    (currentlyEnabled .Ext_Zvl32b).run σ = .ok (hartSupports .Ext_Zvl32b) σ := by
  simp only [currentlyEnabled]; rfl

private theorem currentlyEnabled_F_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_F).run σ = .ok true σ := by
  obtain ⟨ms, hms, hfs, _, _⟩ := hrel.mstatus_ok
  rw [currentlyEnabled]
  simp only [hartSupports, Bool.true_and]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp only [show (_get_Misa_F userMisa == 1#1) = true from by decide, hfs, Bool.and_self]
  rfl

private theorem currentlyEnabled_Zve32x_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zve32x).run σ = .ok false σ := by
  obtain ⟨ms, hms, _, hvs, _⟩ := hrel.mstatus_ok
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zvl32b_run σ)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp [hvs]

private theorem currentlyEnabled_Smstateen_run (σ : SailState) :
    (currentlyEnabled .Ext_Smstateen).run σ = .ok (hartSupports .Ext_Smstateen) σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp [Bool.and_true]

private theorem currentlyEnabled_Ssstateen_run (σ : SailState) :
    (currentlyEnabled .Ext_Ssstateen).run σ = .ok (hartSupports .Ext_Ssstateen) σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp [Bool.and_true]

private theorem currentlyEnabled_Sv_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Sv32).run σ = .ok false σ ∧
    (currentlyEnabled .Ext_Sv39).run σ = .ok false σ ∧
    (currentlyEnabled .Ext_Sv48).run σ = .ok false σ ∧
    (currentlyEnabled .Ext_Sv57).run σ = .ok false σ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    rw [currentlyEnabled]
    rw [sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
    simp [Bool.and_false])

private theorem virtual_memory_supported_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (virtual_memory_supported ()).run σ = .ok false σ := by
  obtain ⟨h32, h39, h48, h57⟩ := currentlyEnabled_Sv_run hrel
  rw [virtual_memory_supported]
  rw [sailM_bind_run _ _ _ h32]
  rw [sailM_bind_run _ _ _ h39]
  rw [sailM_bind_run _ _ _ h48]
  rw [sailM_bind_run _ _ _ h57]
  rfl

private theorem currentlyEnabled_H_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_H).run σ = .ok false σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rw [sailM_bind_run _ _ _ (virtual_memory_supported_run hrel)]
  simp [hartSupports]

private theorem is_hstateen_accessible_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (is_hstateen_accessible ()).run σ = .ok false σ := by
  rw [is_hstateen_accessible]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_H_run hrel)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Smstateen_run σ)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Ssstateen_run σ)]
  rfl

private theorem is_sstateen_accessible_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (is_sstateen_accessible ()).run σ = .ok false σ := by
  rw [is_sstateen_accessible]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Smstateen_run σ)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Ssstateen_run σ)]
  rfl

private theorem get_mstateen_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (idx : Nat) : ReadOnlyOk (get_mstateen idx) σ := by
  unfold get_mstateen
  apply readOnlyOk_ite
  · exact readOnlyOk_pure _ σ
  · rcases idx with _ | _ | _ | _ <;> exact readOnlyOk_readReg hrel _

private theorem get_hstateen_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (idx : Nat) : ReadOnlyOk (get_hstateen idx) σ := by
  rw [get_hstateen.eq_def]
  apply readOnlyOk_bind (readOnlyOk_of_eq (is_hstateen_accessible_run hrel))
  intro _
  apply readOnlyOk_ite _ (readOnlyOk_pure _ σ)
  rcases idx with _ | _ | _ | _ <;> exact readOnlyOk_readReg hrel _

private theorem get_sstateen_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (idx : Nat) : ReadOnlyOk (get_sstateen idx) σ := by
  rw [get_sstateen.eq_def]
  apply readOnlyOk_bind (readOnlyOk_of_eq (is_sstateen_accessible_run hrel))
  intro _
  dsimp only
  apply readOnlyOk_ite _ (readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ))
  rcases idx with _ | _ | _ | _ <;>
    exact readOnlyOk_bind (readOnlyOk_readReg hrel _) (fun _ => readOnlyOk_pure _ σ)

private theorem check_stateen_bit_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (priv : Privilege) (bit_idx : stateen_bit) (reg : Nat) :
    ReadOnlyOk (check_stateen_bit priv bit_idx reg) σ := by
  rw [check_stateen_bit.eq_def]
  apply readOnlyOk_bind
  · cases priv with
    | Machine => exact readOnlyOk_pure _ σ
    | Supervisor => exact get_mstateen_readOnlyOk hrel reg
    | User =>
      apply readOnlyOk_bind (get_mstateen_readOnlyOk hrel reg)
      intro _
      apply readOnlyOk_bind (get_sstateen_readOnlyOk hrel reg)
      intro _; exact readOnlyOk_pure _ σ
    | VirtualSupervisor =>
      apply readOnlyOk_bind (get_mstateen_readOnlyOk hrel reg)
      intro _
      apply readOnlyOk_bind (get_hstateen_readOnlyOk hrel reg)
      intro _; exact readOnlyOk_pure _ σ
    | VirtualUser =>
      apply readOnlyOk_bind (get_mstateen_readOnlyOk hrel reg)
      intro _
      apply readOnlyOk_bind (get_hstateen_readOnlyOk hrel reg)
      intro _
      apply readOnlyOk_bind (get_sstateen_readOnlyOk hrel reg)
      intro _; exact readOnlyOk_pure _ σ
  · intro _; exact readOnlyOk_pure _ σ

private theorem stateen_allows_CSR_access_readOnlyOk {u : State} {σ : SailState}
    (hrel : StateRel u σ) (csr : BitVec 12) (priv : Privilege) (access_type : CSRAccessType) :
    ReadOnlyOk (stateen_allows_CSR_access csr priv access_type) σ := by
  unfold stateen_allows_CSR_access
  split <;> first
    | exact readOnlyOk_pure _ σ
    | exact check_stateen_bit_readOnlyOk hrel _ _ _
    | exact readOnlyOk_ite _ (check_stateen_bit_readOnlyOk hrel _ _ _) (readOnlyOk_pure _ σ)

private theorem currentlyEnabled_Zfinx_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zfinx).run σ = .ok false σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  have hz : ReadOnlyOk (is_zfinx_enabled_by_stateen ()) σ := by
    rw [is_zfinx_enabled_by_stateen]
    exact readOnlyOk_bind (readOnlyOk_readReg hrel .cur_privilege)
      (fun p => check_stateen_bit_readOnlyOk hrel p _ 0)
  obtain ⟨b, hb⟩ := hz
  rw [sailM_bind_run _ _ _ hb]
  simp [hartSupports]

private theorem currentlyEnabled_Zicntr_run (σ : SailState) :
    (currentlyEnabled .Ext_Zicntr).run σ = .ok true σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp [hartSupports]

private theorem currentlyEnabled_Zihpm_run (σ : SailState) :
    (currentlyEnabled .Ext_Zihpm).run σ = .ok true σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp [hartSupports]

private theorem currentlyEnabled_Smcntrpmf_run (σ : SailState) :
    (currentlyEnabled .Ext_Smcntrpmf).run σ = .ok true σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicntr_run σ)]
  simp [hartSupports]

private theorem currentlyEnabled_Sscofpmf_run (σ : SailState) :
    (currentlyEnabled .Ext_Sscofpmf).run σ = .ok true σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihpm_run σ)]
  simp [hartSupports]

private theorem currentlyEnabled_Ssqosid_run (σ : SailState) :
    (currentlyEnabled .Ext_Ssqosid).run σ = .ok true σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp [hartSupports]

private theorem currentlyEnabled_U_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_U).run σ = .ok true σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp only [hartSupports, show (_get_Misa_U userMisa == 1#1) = true from by decide, Bool.and_self]
  rfl

private theorem currentlyEnabled_A_readOnlyOk {u : State} {σ : SailState}
    (hrel : StateRel u σ) : ReadOnlyOk (currentlyEnabled .Ext_A) σ := by
  rw [currentlyEnabled]
  apply readOnlyOk_bind (readOnlyOk_readReg hrel .misa)
  intro _; exact readOnlyOk_pure _ σ

private theorem currentlyEnabled_Zicfiss_readOnlyOk {u : State} {σ : SailState}
    (hrel : StateRel u σ) : ReadOnlyOk (currentlyEnabled .Ext_Zicfiss) σ := by
  rw [currentlyEnabled]
  apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Zicsr_run σ))
  intro _
  apply readOnlyOk_bind (by rw [currentlyEnabled]; exact readOnlyOk_pure _ σ)
  intro _
  apply readOnlyOk_bind
  · rw [currentlyEnabled]
    apply readOnlyOk_bind (currentlyEnabled_A_readOnlyOk hrel)
    intro _
    exact readOnlyOk_pure _ σ
  · intro _; exact readOnlyOk_pure _ σ

private theorem counter_enabled_user_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (idx : Nat) : (counter_enabled idx .User).run σ = .ok false σ := by
  unfold counter_enabled feature_enabled_for_priv_bool feature_enabled_for_priv
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mcounteren σ hrel.mcounteren_eq)]
  obtain ⟨sc, hsc⟩ := readOnlyOk_readReg hrel .scounteren
  rw [sailM_bind_run _ _ _ hsc]
  dsimp only
  rw [bind_assoc, sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
  have hbit : BitVec.access 0#32 idx = 0#1 := by
    unfold BitVec.access
    by_cases h : idx < 32
    · rw [getElem!_pos (0#32) idx h]; simp
    · rw [getElem!_neg (0#32) idx h]; rfl
  rw [hbit]
  rfl

private theorem counter_enabled_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (idx : Nat) (priv : Privilege) : ReadOnlyOk (counter_enabled idx priv) σ := by
  unfold counter_enabled feature_enabled_for_priv_bool feature_enabled_for_priv
  apply readOnlyOk_bind (readOnlyOk_readReg hrel .mcounteren)
  intro _
  apply readOnlyOk_bind (readOnlyOk_readReg hrel .scounteren)
  intro _
  apply readOnlyOk_bind
  · cases priv with
    | Machine => exact readOnlyOk_pure _ σ
    | Supervisor => exact readOnlyOk_ite _ (readOnlyOk_pure _ σ) (readOnlyOk_pure _ σ)
    | User =>
      apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_S_run hrel))
      intro _; exact readOnlyOk_ite _ (readOnlyOk_pure _ σ) (readOnlyOk_pure _ σ)
    | VirtualSupervisor =>
      exact readOnlyOk_ite _ (readOnlyOk_pure _ σ)
        (readOnlyOk_ite _ (readOnlyOk_pure _ σ) (readOnlyOk_pure _ σ))
    | VirtualUser =>
      exact readOnlyOk_ite _ (readOnlyOk_pure _ σ)
        (readOnlyOk_ite _ (readOnlyOk_pure _ σ) (readOnlyOk_pure _ σ))
  · intro _; exact readOnlyOk_pure _ σ

private theorem read_senvcfg_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ) :
    ReadOnlyOk (read_senvcfg ()) σ := by
  unfold read_senvcfg
  apply readOnlyOk_bind (readOnlyOk_readReg hrel .senvcfg)
  intro _
  apply readOnlyOk_bind (readOnlyOk_readReg hrel .menvcfg)
  intro _
  apply readOnlyOk_bind (readOnlyOk_readReg hrel .senvcfg)
  intro _; exact readOnlyOk_pure _ σ

private theorem is_ssp_accessible_user_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (is_ssp_accessible .User).run σ = .ok false σ := by
  unfold is_ssp_accessible
  obtain ⟨b1, hb1⟩ := currentlyEnabled_Zicfiss_readOnlyOk hrel
  rw [sailM_bind_run _ _ _ hb1]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .menvcfg σ hrel.menvcfg_eq)]
  obtain ⟨se, hse⟩ := read_senvcfg_readOnlyOk hrel
  rw [sailM_bind_run _ _ _ hse]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
  simp [show (_get_MEnvcfg_SSE 0#64 == 1#1) = false from by decide]

private theorem is_ssp_accessible_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (priv : Privilege) : ReadOnlyOk (is_ssp_accessible priv) σ := by
  unfold is_ssp_accessible
  apply readOnlyOk_bind (currentlyEnabled_Zicfiss_readOnlyOk hrel)
  intro _
  dsimp only
  cases priv with
  | Machine =>
    exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
  | Supervisor | VirtualSupervisor =>
    apply readOnlyOk_bind (readOnlyOk_readReg hrel .menvcfg)
    intro _
    exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
  | User =>
    apply readOnlyOk_bind (readOnlyOk_readReg hrel .menvcfg)
    intro _
    apply readOnlyOk_bind (read_senvcfg_readOnlyOk hrel)
    intro _
    apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_S_run hrel))
    intro _
    exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
  | VirtualUser =>
    apply readOnlyOk_bind (readOnlyOk_readReg hrel .menvcfg)
    intro _
    apply readOnlyOk_bind (read_senvcfg_readOnlyOk hrel)
    intro _
    exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)

private theorem is_stimecmp_accessible_readOnlyOk {u : State} {σ : SailState}
    (hrel : StateRel u σ) (priv : Privilege) :
    ReadOnlyOk (is_stimecmp_accessible priv) σ := by
  unfold is_stimecmp_accessible
  apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_S_run hrel))
  intro _
  apply readOnlyOk_bind (by rw [currentlyEnabled]; exact readOnlyOk_pure _ σ)
  intro _
  dsimp only
  cases priv with
  | Machine | User | VirtualUser =>
    exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
  | Supervisor | VirtualSupervisor =>
    apply readOnlyOk_bind (readOnlyOk_readReg hrel .mcounteren)
    intro _
    apply readOnlyOk_bind (readOnlyOk_readReg hrel .menvcfg)
    intro _
    exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)

private theorem satp_accessible_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (priv : Privilege) : ReadOnlyOk (satp_accessible priv) σ := by
  unfold satp_accessible
  cases priv with
  | Supervisor =>
    apply readOnlyOk_bind (readOnlyOk_readReg hrel .mstatus)
    intro _; exact readOnlyOk_pure _ σ
  | _ => exact readOnlyOk_pure _ σ

private theorem is_CSR_accessible_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12) (priv : Privilege) (access_type : CSRAccessType) :
    ReadOnlyOk (is_CSR_accessible csr priv access_type) σ := by
  unfold is_CSR_accessible
  dsimp only
  split
  all_goals
    try exact readOnlyOk_pure _ σ
    try exact readOnlyOk_of_eq (currentlyEnabled_S_run hrel)
    try exact readOnlyOk_of_eq (currentlyEnabled_U_run hrel)
    try exact readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_U_run hrel)) (fun _ => readOnlyOk_pure _ σ)
    try exact readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_S_run hrel)) (fun _ => readOnlyOk_pure _ σ)
  · -- 0x747
    apply readOnlyOk_bind (by rw [currentlyEnabled]; exact readOnlyOk_pure _ σ)
    intro _
    apply readOnlyOk_bind (by rw [currentlyEnabled]; exact readOnlyOk_pure _ σ)
    intro _; exact readOnlyOk_pure _ σ
  · -- 0x757
    apply readOnlyOk_bind (by rw [currentlyEnabled]; exact readOnlyOk_pure _ σ)
    intro _; exact readOnlyOk_pure _ σ
  · -- fallback (PMP + rest)
    apply readOnlyOk_ite _ (readOnlyOk_pure _ σ)
    apply readOnlyOk_ite _ (readOnlyOk_pure _ σ)
    apply readOnlyOk_ite _ (readOnlyOk_pure _ σ)
    apply readOnlyOk_ite _ (readOnlyOk_pure _ σ)
    apply readOnlyOk_ite _ (readOnlyOk_pure _ σ)
    split
    all_goals
      try exact readOnlyOk_pure _ σ
      try exact readOnlyOk_of_eq (currentlyEnabled_Zve32x_run hrel)
      try exact readOnlyOk_of_eq (currentlyEnabled_Smcntrpmf_run σ)
      try exact readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Smcntrpmf_run σ)) (fun _ => readOnlyOk_pure _ σ)
      try exact readOnlyOk_of_eq (is_hstateen_accessible_run hrel)
      try exact readOnlyOk_bind (readOnlyOk_of_eq (is_hstateen_accessible_run hrel)) (fun _ => readOnlyOk_pure _ σ)
      try exact readOnlyOk_of_eq (is_sstateen_accessible_run hrel)
      try exact satp_accessible_readOnlyOk hrel _
      try (
        apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_F_run hrel))
        intro _
        apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Zfinx_run hrel))
        intro _; exact readOnlyOk_pure _ σ)
    · -- 0x015 (seed)
      apply readOnlyOk_bind (by rw [currentlyEnabled]; exact readOnlyOk_pure _ σ)
      intro _
      split
      · exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
      · apply readOnlyOk_bind (readOnlyOk_readReg hrel .mseccfg)
        intro _
        exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
      · apply readOnlyOk_bind (readOnlyOk_readReg hrel .mseccfg)
        intro _
        exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
      · exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
      · exact readOnlyOk_bind (readOnlyOk_pure _ σ) (fun _ => readOnlyOk_pure _ σ)
    · -- HPM + remaining CSRs
      apply readOnlyOk_ite _ (readOnlyOk_of_eq (currentlyEnabled_Zihpm_run σ))
      apply readOnlyOk_ite _ (readOnlyOk_of_eq (currentlyEnabled_Zihpm_run σ))
      apply readOnlyOk_ite _ (readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Zihpm_run σ)) (fun _ => readOnlyOk_pure _ σ))
      apply readOnlyOk_ite _ (
        readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Zihpm_run σ)) (fun _ =>
        readOnlyOk_bind (counter_enabled_readOnlyOk hrel _ _) (fun _ => readOnlyOk_pure _ σ)))
      apply readOnlyOk_ite _ (
        readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Zihpm_run σ)) (fun _ =>
        readOnlyOk_bind (counter_enabled_readOnlyOk hrel _ _) (fun _ => readOnlyOk_pure _ σ)))
      apply readOnlyOk_ite _ (readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Sscofpmf_run σ)) (fun _ => readOnlyOk_pure _ σ))
      split
      all_goals
        try exact readOnlyOk_pure _ σ
        try exact readOnlyOk_of_eq (currentlyEnabled_Zicntr_run σ)
        try exact readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Zicntr_run σ)) (fun _ => readOnlyOk_pure _ σ)
        try exact is_stimecmp_accessible_readOnlyOk hrel _
        try exact readOnlyOk_bind (is_stimecmp_accessible_readOnlyOk hrel _) (fun _ => readOnlyOk_pure _ σ)
        try exact is_ssp_accessible_readOnlyOk hrel _
        try exact readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Zicntr_run σ)) (fun _ =>
          readOnlyOk_bind (counter_enabled_readOnlyOk hrel _ _) (fun _ => readOnlyOk_pure _ σ))
      · -- 0xDA0
        apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Sscofpmf_run σ))
        intro _
        apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_S_run hrel))
        intro _; exact readOnlyOk_pure _ σ
      · -- 0x181
        apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_Ssqosid_run σ))
        intro _; exact readOnlyOk_pure _ σ

private theorem check_CSR_priv_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12) (priv : Privilege) : ReadOnlyOk (check_CSR_priv csr priv) σ := by
  unfold check_CSR_priv privLevel_to_CSR_privbits
  apply readOnlyOk_bind
  · cases priv with
    | Supervisor =>
      apply readOnlyOk_bind (readOnlyOk_of_eq (currentlyEnabled_H_run hrel))
      intro b; cases b <;> exact readOnlyOk_pure _ σ
    | _ => exact readOnlyOk_pure _ σ
  · intro _; exact readOnlyOk_pure _ σ

private theorem check_CSR_readOnlyOk {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12) (priv : Privilege) (access_type : CSRAccessType) :
    ReadOnlyOk (check_CSR csr priv access_type) σ := by
  unfold check_CSR
  apply readOnlyOk_bind (check_CSR_priv_readOnlyOk hrel csr priv)
  intro _
  apply readOnlyOk_bind (is_CSR_accessible_readOnlyOk hrel csr priv access_type)
  intro _
  apply readOnlyOk_bind (stateen_allows_CSR_access_readOnlyOk hrel csr priv access_type)
  intro _; exact readOnlyOk_pure _ σ

private theorem is_CSR_exception_virtual_readOnlyOk {u : State} {σ : SailState}
    (hrel : StateRel u σ) (csr : BitVec 12) (priv : Privilege) (access_type : CSRAccessType) :
    ReadOnlyOk (is_CSR_exception_virtual csr priv access_type) σ := by
  unfold is_CSR_exception_virtual
  dsimp only
  split <;> first | exact readOnlyOk_pure _ σ | exact check_CSR_readOnlyOk hrel _ _ _

/-! ## `check_CSR_result` in User mode: FP CSRs vs Illegal CSRs -/

private theorem is_CSR_accessible_fp_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12) (hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12)
    (access_type : CSRAccessType) :
    (is_CSR_accessible csr .User access_type).run σ = .ok true σ := by
  rcases hfp with rfl | rfl | rfl
  · have hdef : is_CSR_accessible 0x001#12 .User access_type =
        (do pure ((← currentlyEnabled .Ext_F) || (← currentlyEnabled .Ext_Zfinx))) := rfl
    rw [hdef, sailM_bind_run _ _ _ (currentlyEnabled_F_run hrel),
        sailM_bind_run _ _ _ (currentlyEnabled_Zfinx_run hrel)]
    rfl
  · have hdef : is_CSR_accessible 0x002#12 .User access_type =
        (do pure ((← currentlyEnabled .Ext_F) || (← currentlyEnabled .Ext_Zfinx))) := rfl
    rw [hdef, sailM_bind_run _ _ _ (currentlyEnabled_F_run hrel),
        sailM_bind_run _ _ _ (currentlyEnabled_Zfinx_run hrel)]
    rfl
  · have hdef : is_CSR_accessible 0x003#12 .User access_type =
        (do pure ((← currentlyEnabled .Ext_F) || (← currentlyEnabled .Ext_Zfinx))) := rfl
    rw [hdef, sailM_bind_run _ _ _ (currentlyEnabled_F_run hrel),
        sailM_bind_run _ _ _ (currentlyEnabled_Zfinx_run hrel)]
    rfl

private theorem stateen_allows_fp_run (csr : BitVec 12)
    (hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12)
    (access_type : CSRAccessType) (σ : SailState) :
    (stateen_allows_CSR_access csr .User access_type).run σ = .ok true σ := by
  rcases hfp with rfl | rfl | rfl <;> (simp only [stateen_allows_CSR_access, hartSupports]; rfl)

private theorem check_CSR_result_fp_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12) (hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12)
    (access_type : CSRAccessType) :
    (check_CSR_result csr .User access_type).run σ = .ok (.CSR_Check_OK ()) σ := by
  unfold check_CSR_result check_CSR
  have hcp : (check_CSR_priv csr .User).run σ = .ok true σ := by
    rcases hfp with rfl | rfl | rfl <;> rfl
  have hca : check_CSR_access csr access_type = true := by
    rcases hfp with rfl | rfl | rfl <;> cases access_type <;> rfl
  rw [bind_assoc, sailM_bind_run _ _ _ hcp]
  rw [bind_assoc, sailM_bind_run _ _ _ (is_CSR_accessible_fp_run hrel csr hfp access_type)]
  rw [bind_assoc, sailM_bind_run _ _ _ (stateen_allows_fp_run csr hfp access_type σ)]
  rw [hca]
  rfl

private theorem is_CSR_accessible_user_false {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12)
    (hpriv : csrPriv csr = 0b00#2)
    (h1 : csr ≠ 0x001#12) (h2 : csr ≠ 0x002#12) (h3 : csr ≠ 0x003#12)
    (access_type : CSRAccessType) :
    (is_CSR_accessible csr .User access_type).run σ = .ok false σ := by
  have hpriv_ne : ∀ c : BitVec 12, csrPriv c ≠ 0b00#2 → csr ≠ c := fun c hc heq =>
    hc (heq ▸ hpriv)
  have hextr_ne : ∀ hi : BitVec 8,
      (hi == 0x3A#8 || hi == 0x3B#8 || hi == 0x3C#8 || hi == 0x3D#8 || hi == 0x3E#8) = true →
      Sail.BitVec.extractLsb csr 11 4 ≠ hi := by
    intro hi hhi heq
    have : csrPriv csr ≠ 0b00#2 := by
      simp only [csrPriv, Sail.BitVec.extractLsb] at heq ⊢
      bv_decide
    exact this hpriv
  have htop7_ne : ∀ hi : BitVec 7,
      (hi == 0b0011001#7 || hi == 0b1011000#7 || hi == 0b1011100#7 || hi == 0b0111001#7) = true →
      Sail.BitVec.extractLsb csr 11 5 ≠ hi := by
    intro hi hhi heq
    have : csrPriv csr ≠ 0b00#2 := by
      simp only [csrPriv, Sail.BitVec.extractLsb] at heq ⊢
      bv_decide
    exact this hpriv
  have h3a : (Sail.BitVec.extractLsb csr 11 4 == 0x3A#8) = false :=
    beq_eq_false_iff_ne.mpr (hextr_ne 0x3A#8 (by decide))
  have h3b : (Sail.BitVec.extractLsb csr 11 4 == 0x3B#8) = false :=
    beq_eq_false_iff_ne.mpr (hextr_ne 0x3B#8 (by decide))
  have h3c : (Sail.BitVec.extractLsb csr 11 4 == 0x3C#8) = false :=
    beq_eq_false_iff_ne.mpr (hextr_ne 0x3C#8 (by decide))
  have h3d : (Sail.BitVec.extractLsb csr 11 4 == 0x3D#8) = false :=
    beq_eq_false_iff_ne.mpr (hextr_ne 0x3D#8 (by decide))
  have h3e : (Sail.BitVec.extractLsb csr 11 4 == 0x3E#8) = false :=
    beq_eq_false_iff_ne.mpr (hextr_ne 0x3E#8 (by decide))
  have ht1 : (Sail.BitVec.extractLsb csr 11 5 == 0b0011001#7) = false :=
    beq_eq_false_iff_ne.mpr (htop7_ne 0b0011001#7 (by decide))
  have ht2 : (Sail.BitVec.extractLsb csr 11 5 == 0b1011000#7) = false :=
    beq_eq_false_iff_ne.mpr (htop7_ne 0b1011000#7 (by decide))
  have ht3 : (Sail.BitVec.extractLsb csr 11 5 == 0b1011100#7) = false :=
    beq_eq_false_iff_ne.mpr (htop7_ne 0b1011100#7 (by decide))
  have ht4 : (Sail.BitVec.extractLsb csr 11 5 == 0b0111001#7) = false :=
    beq_eq_false_iff_ne.mpr (htop7_ne 0b0111001#7 (by decide))
  unfold is_CSR_accessible
  dsimp only
  split
  all_goals
    try (rename_i hmatch; cases hmatch; exfalso; exact hpriv_ne _ (by decide) rfl)
  -- Only fallback branch remains (PMP + rest)
  rename_i hmatch; cases hmatch
  rw [h3a, if_neg (by decide)]
  rw [h3b, if_neg (by decide)]
  rw [h3c, if_neg (by decide)]
  rw [h3d, if_neg (by decide)]
  rw [h3e, if_neg (by decide)]
  split
  all_goals
    try (rename_i hmatch; cases hmatch; exfalso; exact h1 rfl)
    try (rename_i hmatch; cases hmatch; exfalso; exact h2 rfl)
    try (rename_i hmatch; cases hmatch; exfalso; exact h3 rfl)
    try (rename_i hmatch; cases hmatch; exfalso; exact hpriv_ne _ (by decide) rfl)
    try exact currentlyEnabled_Zve32x_run hrel
  · -- 0x015 (seed)
    rename_i hmatch; cases hmatch
    rw [sailM_bind_run _ _ _ (by rw [currentlyEnabled]; rfl)]
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .mseccfg σ hrel.mseccfg_eq)]
    simp [show (_get_Seccfg_USEED 0#64 == 1#1) = false from by decide]
  · -- HPM + remaining CSRs
    rename_i hmatch; cases hmatch
    rw [ht1, Bool.false_and, if_neg Bool.false_ne_true]
    rw [ht2, Bool.false_and, if_neg Bool.false_ne_true]
    rw [ht3, Bool.false_and, if_neg Bool.false_ne_true]
    by_cases hc1 : (((Sail.BitVec.extractLsb csr 11 5 == (0b1100000#7 : BitVec 7)) &&
        (let index : BitVec 5 := Sail.BitVec.extractLsb csr 4 0
         ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool) = true
    · rw [if_pos hc1]
      rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihpm_run σ)]
      rw [sailM_bind_run _ _ _ (counter_enabled_user_run hrel _)]
      rfl
    · rw [if_neg hc1]
      by_cases hc2 : (((Sail.BitVec.extractLsb csr 11 5 == (0b1100100#7 : BitVec 7)) &&
          (let index : BitVec 5 := Sail.BitVec.extractLsb csr 4 0
           ((BitVec.toNatInt index) ≥b 3) : Bool)) : Bool) = true
      · rw [if_pos hc2]
        rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihpm_run σ)]
        rw [sailM_bind_run _ _ _ (counter_enabled_user_run hrel _)]
        rfl
      · rw [if_neg hc2]
        rw [ht4, Bool.false_and, if_neg Bool.false_ne_true]
        split
        all_goals
          try (rename_i hmatch; cases hmatch; exfalso; exact hpriv_ne _ (by decide) rfl)
          try rfl
          try (rename_i hmatch; cases hmatch; exact is_ssp_accessible_user_run hrel)
          try (
            rename_i hmatch; cases hmatch
            rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicntr_run σ)]
            rw [sailM_bind_run _ _ _ (counter_enabled_user_run hrel _)]
            rfl)

private theorem zopz0zKzJ_u_zero_false {p : BitVec 2} (hp : p ≠ 0b00#2) :
    zopz0zKzJ_u 0b00#2 p = false := by
  have hcases : p = 0b00#2 ∨ p = 0b01#2 ∨ p = 0b10#2 ∨ p = 0b11#2 := by bv_decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact absurd rfl hp
  · rfl
  · rfl
  · rfl

private theorem check_CSR_user_illegal_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12) (h1 : csr ≠ 0x001#12) (h2 : csr ≠ 0x002#12) (h3 : csr ≠ 0x003#12)
    (access_type : CSRAccessType) :
    (check_CSR csr .User access_type).run σ = .ok false σ := by
  unfold check_CSR
  by_cases hpriv : csrPriv csr = 0b00#2
  · have hcp : (check_CSR_priv csr .User).run σ = .ok true σ := by
      unfold check_CSR_priv privLevel_to_CSR_privbits
      rw [sailM_bind_run _ _ _ (sailM_pure_run 0b00#2 σ), hpriv]
      rfl
    rw [sailM_bind_run _ _ _ hcp]
    rw [sailM_bind_run _ _ _ (is_CSR_accessible_user_false hrel csr hpriv h1 h2 h3 access_type)]
    obtain ⟨bs, hbs⟩ := stateen_allows_CSR_access_readOnlyOk hrel csr .User access_type
    rw [sailM_bind_run _ _ _ hbs]
    simp
  · have hcp : (check_CSR_priv csr .User).run σ = .ok false σ := by
      unfold check_CSR_priv privLevel_to_CSR_privbits
      rw [sailM_bind_run _ _ _ (sailM_pure_run 0b00#2 σ)]
      rw [zopz0zKzJ_u_zero_false hpriv]
      rfl
    rw [sailM_bind_run _ _ _ hcp]
    obtain ⟨ba, hba⟩ := is_CSR_accessible_readOnlyOk hrel csr .User access_type
    rw [sailM_bind_run _ _ _ hba]
    obtain ⟨bs, hbs⟩ := stateen_allows_CSR_access_readOnlyOk hrel csr .User access_type
    rw [sailM_bind_run _ _ _ hbs]
    rfl

private theorem check_CSR_result_illegal_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (csr : BitVec 12) (h1 : csr ≠ 0x001#12) (h2 : csr ≠ 0x002#12) (h3 : csr ≠ 0x003#12)
    (access_type : CSRAccessType) :
    (check_CSR_result csr .User access_type).run σ = .ok (.CSR_Illegal ()) σ := by
  unfold check_CSR_result
  rw [sailM_bind_run _ _ _ (check_CSR_user_illegal_run hrel csr h1 h2 h3 access_type)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bv, hbv⟩ := is_CSR_exception_virtual_readOnlyOk hrel csr .User access_type
  rw [sailM_bind_run _ _ _ hbv]
  rfl

/-! ## `read_CSR`, `write_CSR`, and callbacks for `fflags`, `frm`, `fcsr` -/

private theorem read_CSR_fflags_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (read_CSR 0x001#12).run σ = .ok (u.fflags.setWidth 64) σ := by
  have hdef : read_CSR 0x001#12 =
      (do pure (zero_extend (m := 64) (_get_Fcsr_FFLAGS (← LeanRV64D.readReg .fcsr)))) := rfl
  rw [hdef, sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ hrel.fcsr_eq)]
  have h := csrRead_fflags_eq u
  simp only [csrRead, packFcsr] at h
  have heq : zero_extend (m := 64) (_get_Fcsr_FFLAGS ((u.frm ++ u.fflags).setWidth 32)) =
      u.fflags.setWidth 64 := Option.some.inj h.symm
  rw [heq]
  rfl

private theorem read_CSR_frm_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (read_CSR 0x002#12).run σ = .ok (u.frm.setWidth 64) σ := by
  have hdef : read_CSR 0x002#12 =
      (do pure (zero_extend (m := 64) (_get_Fcsr_FRM (← LeanRV64D.readReg .fcsr)))) := rfl
  rw [hdef, sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ hrel.fcsr_eq)]
  have h := csrRead_frm_eq u
  simp only [csrRead, packFcsr] at h
  have heq : zero_extend (m := 64) (_get_Fcsr_FRM ((u.frm ++ u.fflags).setWidth 32)) =
      u.frm.setWidth 64 := Option.some.inj h.symm
  rw [heq]
  rfl

private theorem read_CSR_fcsr_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (read_CSR 0x003#12).run σ = .ok ((u.frm ++ u.fflags).setWidth 64) σ := by
  have hdef : read_CSR 0x003#12 =
      (do pure (zero_extend (m := 64) (← LeanRV64D.readReg .fcsr))) := rfl
  rw [hdef, sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ hrel.fcsr_eq)]
  have h := csrRead_fcsr_eq u
  simp only [csrRead, packFcsr] at h
  have heq : zero_extend (m := 64) ((u.frm ++ u.fflags).setWidth 32) =
      (u.frm ++ u.fflags).setWidth 64 := Option.some.inj h.symm
  rw [heq]
  rfl

private theorem write_CSR_fflags_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (v : BitVec 64) :
    ∃ σ' final_val,
      (write_CSR 0x001#12 v).run σ = .ok (.Ok final_val) σ' ∧
      StateRel (csrWrite u 0x001#12 v) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  have hdef : write_CSR 0x001#12 v = (do
      write_fcsr (_get_Fcsr_FRM (← LeanRV64D.readReg .fcsr)) (Sail.BitVec.extractLsb v 4 0)
      pure (.Ok (zero_extend (m := 64) (_get_Fcsr_FFLAGS (← LeanRV64D.readReg .fcsr))))) := rfl
  have hfrm : _get_Fcsr_FRM ((u.frm ++ u.fflags).setWidth 32) = u.frm :=
    get_Fcsr_FRM_packFcsr u.frm u.fflags
  obtain ⟨σ', hw, hrel', hnpc'⟩ := hrel.write_fcsr_run u.frm (Sail.BitVec.extractLsb v 4 0)
  have heq_u : { u with frm := u.frm, fflags := Sail.BitVec.extractLsb v 4 0 } =
      csrWrite u 0x001#12 v := by
    have hcw := (csrWrite_fflags_eq u v).2
    simp only [csrWrite, show (0x001#12).toNat = 1 from rfl] at hcw ⊢
    rw [← hcw]
  refine ⟨σ', zero_extend (m := 64) (_get_Fcsr_FFLAGS ((u.frm ++ Sail.BitVec.extractLsb v 4 0).setWidth 32)),
    ?_, heq_u ▸ hrel', hnpc'⟩
  rw [hdef]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ hrel.fcsr_eq)]
  rw [hfrm]
  rw [sailM_bind_run _ _ _ hw]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ' hrel'.fcsr_eq)]
  rfl

private theorem write_CSR_frm_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (v : BitVec 64) :
    ∃ σ' final_val,
      (write_CSR 0x002#12 v).run σ = .ok (.Ok final_val) σ' ∧
      StateRel (csrWrite u 0x002#12 v) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  have hdef : write_CSR 0x002#12 v = (do
      write_fcsr (Sail.BitVec.extractLsb v 2 0) (_get_Fcsr_FFLAGS (← LeanRV64D.readReg .fcsr))
      pure (.Ok (zero_extend (m := 64) (_get_Fcsr_FRM (← LeanRV64D.readReg .fcsr))))) := rfl
  have hff : _get_Fcsr_FFLAGS ((u.frm ++ u.fflags).setWidth 32) = u.fflags :=
    get_Fcsr_FFLAGS_packFcsr u.frm u.fflags
  obtain ⟨σ', hw, hrel', hnpc'⟩ := hrel.write_fcsr_run (Sail.BitVec.extractLsb v 2 0) u.fflags
  have heq_u : { u with frm := Sail.BitVec.extractLsb v 2 0, fflags := u.fflags } =
      csrWrite u 0x002#12 v := by
    have hcw := (csrWrite_frm_eq u v).1
    simp only [csrWrite, show (0x002#12).toNat = 2 from rfl] at hcw ⊢
    rw [← hcw]
  refine ⟨σ', zero_extend (m := 64) (_get_Fcsr_FRM ((Sail.BitVec.extractLsb v 2 0 ++ u.fflags).setWidth 32)),
    ?_, heq_u ▸ hrel', hnpc'⟩
  rw [hdef]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ hrel.fcsr_eq)]
  rw [hff]
  rw [sailM_bind_run _ _ _ hw]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ' hrel'.fcsr_eq)]
  rfl

private theorem write_CSR_fcsr_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (v : BitVec 64) :
    ∃ σ' final_val,
      (write_CSR 0x003#12 v).run σ = .ok (.Ok final_val) σ' ∧
      StateRel (csrWrite u 0x003#12 v) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  have hdef : write_CSR 0x003#12 v = (do
      write_fcsr (Sail.BitVec.extractLsb v 7 5) (Sail.BitVec.extractLsb v 4 0)
      pure (.Ok (zero_extend (m := 64) (← LeanRV64D.readReg .fcsr)))) := rfl
  obtain ⟨σ', hw, hrel', hnpc'⟩ :=
    hrel.write_fcsr_run (Sail.BitVec.extractLsb v 7 5) (Sail.BitVec.extractLsb v 4 0)
  have heq_u : { u with frm := Sail.BitVec.extractLsb v 7 5, fflags := Sail.BitVec.extractLsb v 4 0 } =
      csrWrite u 0x003#12 v := by
    have hcw := csrWrite_fcsr_eq u v
    simp only [csrWrite, show (0x003#12).toNat = 3 from rfl] at hcw ⊢
    rw [← hcw.1, ← hcw.2]
  refine ⟨σ', zero_extend (m := 64) ((Sail.BitVec.extractLsb v 7 5 ++ Sail.BitVec.extractLsb v 4 0).setWidth 32),
    ?_, heq_u ▸ hrel', hnpc'⟩
  rw [hdef]
  rw [sailM_bind_run _ _ _ hw]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .fcsr σ' hrel'.fcsr_eq)]
  rfl

private theorem csr_id_read_callback_fp_run (csr : BitVec 12)
    (hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12)
    (v : BitVec 64) (σ : SailState) :
    (csr_id_read_callback csr v).run σ = .ok () σ := by
  rcases hfp with rfl | rfl | rfl <;> rfl

private theorem csr_id_write_callback_fp_run (csr : BitVec 12)
    (hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12)
    (v : BitVec 64) (σ : SailState) :
    (csr_id_write_callback csr v).run σ = .ok () σ := by
  rcases hfp with rfl | rfl | rfl <;> rfl

/-! ## Unified `doCSR` execution equivalence -/

private theorem setX_pc_eq (u : State) (rd : BitVec 5) (v : BitVec 64) :
    (u.setX rd v).pc = u.pc := by
  simp [State.setX]; split <;> rfl

private theorem csrWrite_pc_eq (u : State) (csr : BitVec 12) (v : BitVec 64) :
    (csrWrite u csr v).pc = u.pc := by
  unfold csrWrite; split <;> rfl

private def csrNextState (u : State) (op : CsrOp) (rd src : BitVec 5) (csr : BitVec 12)
    (old v : BitVec 64) : State :=
  let writes := op == .rw || src != 0
  let new := match op with
    | .rw => v
    | .rs => old ||| v
    | .rc => old &&& ~~~v
  let s' := if writes then csrWrite u csr new else u
  s'.setX rd old

private theorem csrNextState_pc (u : State) (op : CsrOp) (rd src : BitVec 5) (csr : BitVec 12)
    (old v : BitVec 64) : (csrNextState u op rd src csr old v).pc = u.pc := by
  unfold csrNextState
  dsimp only
  rw [setX_pc_eq]
  split <;> first | exact csrWrite_pc_eq _ _ _ | rfl

private theorem doCSR_fp_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (op : CsrOp) (rd src : BitVec 5) (csr : BitVec 12) (v : BitVec 64)
    (hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12) :
    ∃ old σ',
      csrRead u csr = some old ∧
      (doCSR csr v (.Regidx rd) (toSailCsrOp op)
        (csr_access_type (toSailCsrOp op) (rd == 0#5) (src == 0#5))).run σ =
        .ok RETIRE_SUCCESS σ' ∧
      StateRel (csrNextState u op rd src csr old v) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  have hread : ∃ old, csrRead u csr = some old ∧ (read_CSR csr).run σ = .ok old σ := by
    rcases hfp with rfl | rfl | rfl
    · exact ⟨u.fflags.setWidth 64, rfl, read_CSR_fflags_run hrel⟩
    · exact ⟨u.frm.setWidth 64, rfl, read_CSR_frm_run hrel⟩
    · exact ⟨(u.frm ++ u.fflags).setWidth 64, rfl, read_CSR_fcsr_run hrel⟩
  obtain ⟨old, hcsrRead, hreadRun⟩ := hread
  have hwrites : (csr_access_type (toSailCsrOp op) (rd == 0#5) (src == 0#5) != CSRAccessType.CSRRead) =
      (op == .rw || src != 0) :=
    csr_writes_eq op (rd == 0#5) src
  generalize hat : csr_access_type (toSailCsrOp op) (rd == 0#5) (src == 0#5) = access_type at hwrites ⊢
  cases access_type with
  | CSRRead =>
    -- Read-only path (`writes = false`)
    have hwf : (op == .rw || src != 0) = false := by
      rw [← hwrites]; rfl
    obtain ⟨σ', hwx, hrel', hnpc'⟩ := hrel.wX_bits_run rd old
    refine ⟨old, σ', hcsrRead, ?_, ?_, hnpc'⟩
    · unfold doCSR
      rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
      rw [sailM_bind_run _ _ _ (check_CSR_result_fp_run hrel csr hfp .CSRRead)]
      rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
      rw [show (LeanRV64D.Functions.not (ext_check_CSR csr .User .CSRRead)) = false from rfl,
          if_neg Bool.false_ne_true]
      rw [show (CSRAccessType.CSRRead != CSRAccessType.CSRWrite) = true from rfl, if_pos rfl]
      rw [sailM_bind_run _ _ _ hreadRun]
      rw [sailM_bind_run (a := old) (σ₁ := σ) _ _ _ (by rcases hfp with rfl | rfl | rfl <;> rfl)]
      rw [show (CSRAccessType.CSRRead == CSRAccessType.CSRRead) = true from rfl, if_pos rfl]
      rw [sailM_bind_run _ _ _ (csr_id_read_callback_fp_run csr hfp old σ)]
      rw [sailM_bind_run _ _ _ hwx]
      rfl
    · unfold csrNextState
      dsimp only
      rw [hwf, if_neg Bool.false_ne_true]
      exact hrel'
  | CSRWrite =>
    -- Write-only path (`op = .rw` and `rd = 0#5`, `writes = true`)
    have hwt : (op == .rw || src != 0) = true := by
      rw [← hwrites]; rfl
    have hop_rd : op = .rw ∧ rd = 0#5 := by
      cases op with
      | rw =>
        by_cases hrd : rd = 0#5
        · exact ⟨rfl, hrd⟩
        · simp [csr_access_type, toSailCsrOp, beq_eq_false_iff_ne.mpr hrd] at hat
      | rs =>
        cases hsrc : (src == 0#5) <;> cases hrd : (rd == 0#5) <;>
          simp [csr_access_type, toSailCsrOp, hsrc, hrd] at hat
      | rc =>
        cases hsrc : (src == 0#5) <;> cases hrd : (rd == 0#5) <;>
          simp [csr_access_type, toSailCsrOp, hsrc, hrd] at hat
    obtain ⟨rfl, rfl⟩ := hop_rd
    have hwrite : ∃ σ1 final_val,
        (write_CSR csr v).run σ = .ok (.Ok final_val) σ1 ∧
        StateRel (csrWrite u csr v) σ1 ∧
        σ1.regs.get? .nextPC = σ.regs.get? .nextPC := by
      rcases hfp with rfl | rfl | rfl
      · exact write_CSR_fflags_run hrel v
      · exact write_CSR_frm_run hrel v
      · exact write_CSR_fcsr_run hrel v
    obtain ⟨σ1, final_val, hwr, hrel1, hnpc1⟩ := hwrite
    refine ⟨old, σ1, hcsrRead, ?_, ?_, hnpc1⟩
    · unfold doCSR
      rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
      rw [sailM_bind_run _ _ _ (check_CSR_result_fp_run hrel csr hfp .CSRWrite)]
      rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
      rw [show (LeanRV64D.Functions.not (ext_check_CSR csr .User .CSRWrite)) = false from rfl,
          if_neg Bool.false_ne_true]
      rw [show (CSRAccessType.CSRWrite != CSRAccessType.CSRWrite) = false from rfl,
          if_neg Bool.false_ne_true]
      rw [sailM_bind_run _ _ _ (sailM_pure_run (zeros (n := 64)) σ)]
      rw [sailM_bind_run (a := zeros (n := 64)) (σ₁ := σ) _ _ _ (by rcases hfp with rfl | rfl | rfl <;> rfl)]
      rw [show (CSRAccessType.CSRWrite == CSRAccessType.CSRRead) = false from rfl,
          if_neg Bool.false_ne_true]
      dsimp only [toSailCsrOp]
      rw [sailM_bind_run _ _ _ hwr]
      rw [sailM_bind_run _ _ _ (wX_bits_zero _ σ1)]
      rw [sailM_bind_run _ _ _ (csr_id_write_callback_fp_run csr hfp final_val σ1)]
      rfl
    · unfold csrNextState
      dsimp only
      rw [hwt, if_pos rfl]
      simpa [State.setX] using hrel1
  | CSRReadWrite =>
    -- Read-write path (`writes = true`)
    have hwt : (op == .rw || src != 0) = true := by
      rw [← hwrites]; rfl
    let new := match op with
      | .rw => v
      | .rs => old ||| v
      | .rc => old &&& ~~~v
    have hwrite : ∃ σ1 final_val,
        (write_CSR csr new).run σ = .ok (.Ok final_val) σ1 ∧
        StateRel (csrWrite u csr new) σ1 ∧
        σ1.regs.get? .nextPC = σ.regs.get? .nextPC := by
      rcases hfp with rfl | rfl | rfl
      · exact write_CSR_fflags_run hrel new
      · exact write_CSR_frm_run hrel new
      · exact write_CSR_fcsr_run hrel new
    obtain ⟨σ1, final_val, hwr, hrel1, hnpc1⟩ := hwrite
    obtain ⟨σ2, hwx, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd old
    refine ⟨old, σ2, hcsrRead, ?_, ?_, hnpc2.trans hnpc1⟩
    · unfold doCSR
      rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
      rw [sailM_bind_run _ _ _ (check_CSR_result_fp_run hrel csr hfp .CSRReadWrite)]
      rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
      rw [show (LeanRV64D.Functions.not (ext_check_CSR csr .User .CSRReadWrite)) = false from rfl,
          if_neg Bool.false_ne_true]
      rw [show (CSRAccessType.CSRReadWrite != CSRAccessType.CSRWrite) = true from rfl, if_pos rfl]
      rw [sailM_bind_run _ _ _ hreadRun]
      rw [sailM_bind_run (a := old) (σ₁ := σ) _ _ _ (by rcases hfp with rfl | rfl | rfl <;> rfl)]
      rw [show (CSRAccessType.CSRReadWrite == CSRAccessType.CSRRead) = false from rfl,
          if_neg Bool.false_ne_true]
      dsimp only
      rw [sailM_bind_run (a := .Ok final_val) (σ₁ := σ1) _ _ _ (by cases op <;> exact hwr)]
      rw [sailM_bind_run _ _ _ hwx]
      rw [sailM_bind_run _ _ _ (csr_id_write_callback_fp_run csr hfp final_val σ2)]
      rfl
    · unfold csrNextState
      dsimp only
      rw [hwt, if_pos rfl]
      exact hrel2

private theorem doCSR_illegal_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    (op : CsrOp) (rd src : BitVec 5) (csr : BitVec 12) (v : BitVec 64)
    (h1 : csr ≠ 0x001#12) (h2 : csr ≠ 0x002#12) (h3 : csr ≠ 0x003#12) :
    (doCSR csr v (.Regidx rd) (toSailCsrOp op)
      (csr_access_type (toSailCsrOp op) (rd == 0#5) (src == 0#5))).run σ =
      .ok (.Illegal_Instruction ()) σ := by
  unfold doCSR
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  rw [sailM_bind_run _ _ _ (check_CSR_result_illegal_run hrel csr h1 h2 h3 _)]
  rfl

private theorem csrRead_none_of_ne (u : State) (csr : BitVec 12)
    (h1 : csr ≠ 0x001#12) (h2 : csr ≠ 0x002#12) (h3 : csr ≠ 0x003#12) :
    csrRead u csr = none := by
  have hn1 : csr.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have hn2 : csr.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  have hn3 : csr.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
  unfold csrRead
  split
  · exfalso; exact hn1 (by assumption)
  · exfalso; exact hn2 (by assumption)
  · exfalso; exact hn3 (by assumption)
  · rfl

private theorem exec_csr_reg_equiv (op : CsrOp) (u : State) (rd src : Reg) (csr : BitVec 12)
    (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRReg csr (.Regidx src) (.Regidx rd) (toSailCsrOp op))
      (exec (Instr.csr op Bool.false rd src csr) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hz_eq : ∀ r : BitVec 5, (regidx.Regidx r == zreg) = (r == 0#5) := fun r => rfl
  by_cases hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12
  · obtain ⟨old, σ2, hcsrRead, hdo, hrel2, hnpc2⟩ :=
      doCSR_fp_run hrel1 op rd src csr (u.getX src) hfp
    have hact : (execute_CSRReg csr (.Regidx src) (.Regidx rd) (toSailCsrOp op)).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
      unfold execute_CSRReg
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq src)]
      simpa [hz_eq] using hdo
    have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
    have hexec : exec (Instr.csr op Bool.false rd src csr) len u =
        .ok { csrNextState u op rd src csr old (u.getX src) with pc := u.pc + len } := by
      simp only [exec, hcsrRead, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, State.next,
        ← csrNextState_pc u op rd src csr old (u.getX src)]
      rfl
    rw [hexec]
    exact hres
  · have h1 : csr ≠ 0x001#12 := fun h => hfp (.inl h)
    have h2 : csr ≠ 0x002#12 := fun h => hfp (.inr (.inl h))
    have h3 : csr ≠ 0x003#12 := fun h => hfp (.inr (.inr h))
    have hact : (execute_CSRReg csr (.Regidx src) (.Regidx rd) (toSailCsrOp op)).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold execute_CSRReg
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq src)]
      simpa [hz_eq] using doCSR_illegal_run hrel1 op rd src csr (u.getX src) h1 h2 h3
    have hres := execEquiv_of_illegal hrel hact hrel1
    have hexec : exec (Instr.csr op Bool.false rd src csr) len u = .error .illegal := by
      simp only [exec, csrRead_none_of_ne u csr h1 h2 h3, throw, throwThe, MonadExceptOf.throw]
    rw [hexec]
    exact hres

private theorem exec_csr_imm_equiv (op : CsrOp) (u : State) (rd : Reg) (src : BitVec 5) (csr : BitVec 12)
    (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRImm csr src (.Regidx rd) (toSailCsrOp op))
      (exec (Instr.csr op Bool.true rd src csr) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  have hz_eq : (regidx.Regidx rd == zreg) = (rd == 0#5) := rfl
  have hz5 : (zeros (n := 5) : BitVec 5) = 0#5 := rfl
  by_cases hfp : csr = 0x001#12 ∨ csr = 0x002#12 ∨ csr = 0x003#12
  · obtain ⟨old, σ2, hcsrRead, hdo, hrel2, hnpc2⟩ :=
      doCSR_fp_run hrel1 op rd src csr (src.setWidth 64) hfp
    have hact : (execute_CSRImm csr src (.Regidx rd) (toSailCsrOp op)).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
      unfold execute_CSRImm
      rw [csr_imm_extend_eq]
      simpa [hz_eq, hz5] using hdo
    have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
    have hexec : exec (Instr.csr op Bool.true rd src csr) len u =
        .ok { csrNextState u op rd src csr old (src.setWidth 64) with pc := u.pc + len } := by
      simp only [exec, hcsrRead, ↓reduceIte, pure, Except.pure, State.next,
        ← csrNextState_pc u op rd src csr old (src.setWidth 64)]
      rfl
    rw [hexec]
    exact hres
  · have h1 : csr ≠ 0x001#12 := fun h => hfp (.inl h)
    have h2 : csr ≠ 0x002#12 := fun h => hfp (.inr (.inl h))
    have h3 : csr ≠ 0x003#12 := fun h => hfp (.inr (.inr h))
    have hact : (execute_CSRImm csr src (.Regidx rd) (toSailCsrOp op)).run
        (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) (setSailReg σ .nextPC (u.pc + len)) := by
      unfold execute_CSRImm
      rw [csr_imm_extend_eq]
      simpa [hz_eq, hz5] using doCSR_illegal_run hrel1 op rd src csr (src.setWidth 64) h1 h2 h3
    have hres := execEquiv_of_illegal hrel hact hrel1
    have hexec : exec (Instr.csr op Bool.true rd src csr) len u = .error .illegal := by
      simp only [exec, csrRead_none_of_ne u csr h1 h2 h3, throw, throwThe, MonadExceptOf.throw]
    rw [hexec]
    exact hres

theorem exec_csr_rw_false_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (src : Reg) (csr : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRReg csr (regidx.Regidx src) (regidx.Regidx rd) csrop.CSRRW) (exec (Instr.csr CsrOp.rw Bool.false rd src csr) len u) len u σ :=
  exec_csr_reg_equiv .rw u rd src csr len hlen σ hrel

theorem exec_csr_rs_false_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (src : Reg) (csr : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRReg csr (regidx.Regidx src) (regidx.Regidx rd) csrop.CSRRS) (exec (Instr.csr CsrOp.rs Bool.false rd src csr) len u) len u σ :=
  exec_csr_reg_equiv .rs u rd src csr len hlen σ hrel

theorem exec_csr_rc_false_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (src : Reg) (csr : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRReg csr (regidx.Regidx src) (regidx.Regidx rd) csrop.CSRRC) (exec (Instr.csr CsrOp.rc Bool.false rd src csr) len u) len u σ :=
  exec_csr_reg_equiv .rc u rd src csr len hlen σ hrel

theorem exec_csr_rw_true_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (src : BitVec 5) (csr : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRImm csr src (regidx.Regidx rd) csrop.CSRRW) (exec (Instr.csr CsrOp.rw Bool.true rd src csr) len u) len u σ :=
  exec_csr_imm_equiv .rw u rd src csr len hlen σ hrel

theorem exec_csr_rs_true_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (src : BitVec 5) (csr : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRImm csr src (regidx.Regidx rd) csrop.CSRRS) (exec (Instr.csr CsrOp.rs Bool.true rd src csr) len u) len u σ :=
  exec_csr_imm_equiv .rs u rd src csr len hlen σ hrel

theorem exec_csr_rc_true_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (src : BitVec 5) (csr : BitVec 12) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) :
    ExecEquiv (execute_CSRImm csr src (regidx.Regidx rd) csrop.CSRRC) (exec (Instr.csr CsrOp.rc Bool.true rd src csr) len u) len u σ :=
  exec_csr_imm_equiv .rc u rd src csr len hlen σ hrel

end RV64.User.SailEquiv
