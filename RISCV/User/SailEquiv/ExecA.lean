import RISCV.User.SailEquiv.Spec
import RISCV.User.SailEquiv.MemHelpers
import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.Base

/-!
# Sail ↔ User Execution Equivalence Proofs: A Extension (Load-Reserved, Store-Conditional, AMOs)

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

/-! ## Private helpers for `A` extension equivalence proofs -/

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

private theorem exceptT_throw_run {ε α : Type} (e : ε) (σ : SailState) :
    (ExceptT.run (LeanRV64D.SailME.throw e : SailME ε α)).run σ = .ok (.error (.inr e)) σ := rfl

private theorem StateRel.with_reservation {u : State} {σ : SailState} (h : StateRel u σ)
    (r : Option (BitVec 64)) : StateRel { u with reservation := r } σ :=
  StateRel.with_mem h rfl rfl rfl rfl rfl rfl (fun a => h.mem_eq a)

private theorem execEquiv_of_atomic_misaligned {act : SailM ExecutionResult} {u : State}
    {σ σ₁ : SailState} {len : BitVec 64} {exc : sync_exception} {tpc : BitVec 64}
    (hrel : StateRel u σ)
    (hact : act.run (setSailReg σ .nextPC (u.pc + len)) = .ok (.Trap (.User, exc, tpc)) σ₁)
    (htrap : IsAtomicMisalignedTrap exc.trap)
    (hrel1 : StateRel u σ₁) :
    ExecEquiv act (.error .misalignedAtomic) len u σ := by
  unfold ExecEquiv ExecOutcomeRel sailExec
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .nextPC (u.pc + len) σ)]
  rw [sailM_bind_run _ _ _ hact]
  exact ⟨σ₁, exc, tpc, rfl, htrap, hrel1⟩

private theorem setX_pc_eq (u : State) (rd : BitVec 5) (v : BitVec 64) :
    (u.setX rd v).pc = u.pc := by
  simp [State.setX]; split <;> rfl

private theorem write32_pc_eq (u : State) (a : BitVec 64) (v : BitVec 32) :
    (u.write32 a v).pc = u.pc := by
  simp [State.write32, State.write16, State.write8]

private theorem write64_pc_eq (u : State) (a : BitVec 64) (v : BitVec 64) :
    (u.write64 a v).pc = u.pc := by
  simp [State.write64, State.write32, State.write16, State.write8]

private theorem toSailAmoOp_ne_AMOCAS (op : AmoOp) :
    (toSailAmoOp op == amoop.AMOCAS) = false := by
  cases op <;> rfl

private theorem sign_extend_self_32 (v : BitVec 32) :
    sign_extend (m := 32) v = v := by
  simp [sign_extend, Sail.BitVec.signExtend]

private theorem sign_extend_self_64 (v : BitVec 64) :
    sign_extend (m := 64) v = v := by
  simp [sign_extend, Sail.BitVec.signExtend]

private theorem extract_sc_32_eq (v : BitVec 64) :
    BitVec.setWidth (4 * 8)
      (Sail.BitVec.extractLsb v ((fun x y => x - y) ((fun x y => x * y) (↑(4 : Nat) : Int) 8) 1).toNat 0) =
      v.extractLsb' 0 32 := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

private theorem extract_sc_64_eq (v : BitVec 64) :
    BitVec.setWidth (8 * 8)
      (Sail.BitVec.extractLsb v ((fun x y => x - y) ((fun x y => x * y) (↑(8 : Nat) : Int) 8) 1).toNat 0) =
      v := by
  simp only [Sail.BitVec.extractLsb]
  bv_decide

private theorem exec_amo_w_equiv (op : AmoOp) (u : State) (rd : Reg) (rs1 : Reg) (rs2 : Reg)
    (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState)
    (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO (toSailAmoOp op) aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd))
      (exec (Instr.amo op Width.w rd rs1 rs2) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let σ1 := setSailReg σ .nextPC (u.pc + len)
  let a := u.getX rs1
  have hzero : a + zeros (n := 64) = a := by simp [zeros]
  have hwidth_le2 : ((4 : Nat) ≤b ((LeanRV64D.Functions.xlen_bytes : Int) *i 2).toNat) = true := rfl
  have hwidth_le : ((4 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) = true := rfl
  by_cases hal : a.toNat % 4 = 0
  · -- Aligned case
    have hvalign : is_aligned_vaddr (.Virtaddr a) 4 = true := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 4 = true := hvalign
    have hne : (a.toNat % 4 != 0) = false := by simp [hal]
    have hexec : exec (Instr.amo op Width.w rd rs1 rs2) len u =
        .ok (((u.write32 a (evalAmo op 32 (u.read32 a) ((u.getX rs2).extractLsb' 0 32))).setX rd
          ((u.read32 a).signExtend 64)).next len) := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    let loaded := u.read32 a
    let rs2_val := (u.getX rs2).extractLsb' 0 32
    let res := evalAmo op 32 loaded rs2_val
    obtain ⟨σ2, hwr, hregs2, hrel2⟩ := mem_write_value_amo_aligned_run hrel1 a 4 (Or.inl rfl)
      hmem hpalign res (toSailAmoOp op) aq rl
    rw [writeMemBytes_4] at hrel2
    obtain ⟨σ3, hwx, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd (loaded.signExtend 64)
    have hact : (execute_AMO (toSailAmoOp op) aq rl (.Regidx rs2) (.Regidx rs1) 4 (.Regidx rd)).run σ1 =
        .ok RETIRE_SUCCESS σ3 := by
      unfold execute_AMO
      apply sailME_run_eq
      left
      dsimp only
      rw [exceptT_bind_lift_run _ _ σ1 (by rfl : (LeanRV64D.assert ((4 : Nat) ≤b ((LeanRV64D.Functions.xlen_bytes : Int) *i 2).toNat) "extensions/A/zaamo_insts.sail:73.32-73.33").run σ1 = .ok () σ1)]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (get_transformed_data_addr_run hrel1 rs1 (zeros (n := 64)) _ 4)]
        rfl)]
      rw [hzero]
      simp only [hvalign, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        pure_bind]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (translateAddr_run hrel1 a _ rfl)]
        rfl)]
      rw [exceptT_bind_run (a := loaded) (σ₁ := σ1) _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (mem_write_ea_amo_aligned_run hrel1 a 4 (Or.inl rfl) hmem hpalign (toSailAmoOp op) aq rl)]
        rw [exceptT_bind_lift_run _ _ σ1 (mem_read_amo_aligned_run hrel1 a 4 (Or.inl rfl) hmem hpalign (toSailAmoOp op) aq rl)]
        rw [readMemBytes_4]
        simp only [BitVec.setWidth_eq]
        rfl)]
      rw [exceptT_bind_run (a := rs2_val) (σ₁ := σ1) _ _ σ1 (by
        simp only [hwidth_le, ↓reduceIte]
        rw [exceptT_bind_lift_run _ _ σ1 (hrel1.xreg_eq rs2)]
        exact congrArg (fun x => EStateM.Result.ok (Except.ok x) σ1) (amo_trunc_32_eq (u.getX rs2)))]
      simp only [hwidth_le, ↓reduceIte]
      rw [exceptT_bind_lift_run _ _ σ1 (hrel1.xreg_eq rd)]
      have hcas : (toSailAmoOp op == amoop.AMOCAS) = false := toSailAmoOp_ne_AMOCAS op
      have hcomp : (match toSailAmoOp op with
          | .AMOSWAP => (rs2_val : BitVec (4 * 8))
          | .AMOADD => (rs2_val : BitVec (4 * 8)) + loaded
          | .AMOXOR => (rs2_val : BitVec (4 * 8)) ^^^ loaded
          | .AMOAND => (rs2_val : BitVec (4 * 8)) &&& loaded
          | .AMOOR => (rs2_val : BitVec (4 * 8)) ||| loaded
          | .AMOMIN => if zopz0zI_s (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
          | .AMOMAX => if zopz0zK_s (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
          | .AMOMINU => if zopz0zI_u (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
          | .AMOMAXU => if zopz0zK_u (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
          | .AMOCAS => (rs2_val : BitVec (4 * 8))) = res := evalAmo_eq_sailAmoCompute op (4 * 8) loaded rs2_val
      simp only [hcas, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hwr' : (mem_write_value (.Physaddr a) 4
          (sign_extend (m := (8 *i (4 : Nat)).toNat)
            (match toSailAmoOp op with
            | .AMOSWAP => (rs2_val : BitVec (4 * 8))
            | .AMOADD => (rs2_val : BitVec (4 * 8)) + loaded
            | .AMOXOR => (rs2_val : BitVec (4 * 8)) ^^^ loaded
            | .AMOAND => (rs2_val : BitVec (4 * 8)) &&& loaded
            | .AMOOR => (rs2_val : BitVec (4 * 8)) ||| loaded
            | .AMOMIN => if zopz0zI_s (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
            | .AMOMAX => if zopz0zK_s (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
            | .AMOMINU => if zopz0zI_u (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
            | .AMOMAXU => if zopz0zK_u (rs2_val : BitVec (4 * 8)) loaded then rs2_val else loaded
            | .AMOCAS => (rs2_val : BitVec (4 * 8))))
          (.Atomic (toSailAmoOp op, aq, rl, .Data, .Data)) .PBMT_PMA (aq && rl) rl true).run σ1 =
          .ok (.Ok true) σ2 := by
        rw [hcomp]
        have hse32 : sign_extend (m := (8 *i (4 : Nat)).toNat) (res : BitVec (4 * 8)) = res := sign_extend_self_32 res
        rw [hse32]
        exact hwr
      refine (exceptT_bind_lift_run _ _ σ1 hwr').trans ?_
      dsimp only
      refine (exceptT_bind_lift_run _ _ σ2 (by rw [amo_sign_extend_32_eq]; exact hwx)).trans ?_
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hregs2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hret := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3
    simpa [State.next, setX_pc_eq, write32_pc_eq] using hret
  · -- Misaligned case
    have hvalign : is_aligned_vaddr (.Virtaddr a) 4 = false := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 4 = false := hvalign
    have hne : (a.toNat % 4 != 0) = true := by simp [hal]
    have hexec : exec (Instr.amo op Width.w rd rs1 rs2) len u = .error .misalignedAtomic := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    have hact : (execute_AMO (toSailAmoOp op) aq rl (.Regidx rs2) (.Regidx rs1) 4 (.Regidx rd)).run σ1 =
        .ok (.Trap (.User, make_sync_exception (.E_SAMO_Addr_Align ()) a, u.pc)) σ1 := by
      unfold execute_AMO
      apply sailME_run_eq
      right
      dsimp only
      rw [exceptT_bind_lift_run _ _ σ1 (by rfl : (LeanRV64D.assert ((4 : Nat) ≤b ((LeanRV64D.Functions.xlen_bytes : Int) *i 2).toNat) "extensions/A/zaamo_insts.sail:73.32-73.33").run σ1 = .ok () σ1)]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (get_transformed_data_addr_run hrel1 rs1 (zeros (n := 64)) _ 4)]
        rfl)]
      rw [hzero]
      have hplat : plat_misaligned_exception (.Atomic (toSailAmoOp op, aq, rl, .Data, .Data)) false = none := rfl
      simp only [hvalign, hplat, LeanRV64D.Functions.not, Bool.not_false, ↓reduceIte, pure_bind]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (translateAddr_run hrel1 a _ rfl)]
        rfl)]
      apply exceptT_bind_throw_run
      rw [exceptT_bind_lift_run _ _ σ1 (mem_write_ea_amo_misaligned_run hrel1 a 4 (by omega) hmem hpalign (toSailAmoOp op) aq rl (Or.inr (by omega)))]
      rw [exceptT_bind_lift_run _ _ σ1 (by
        have heq : (physaddr.Physaddr a == physaddr.Physaddr a) = true := by
          change (a == a) = true; exact BEq.rfl
        simp only [heq]
        rfl : (LeanRV64D.assert (physaddr.Physaddr a == physaddr.Physaddr a) "extensions/A/zaamo_insts.sail:104.29-104.30").run σ1 = .ok () σ1)]
      rw [exceptT_bind_lift_run _ _ σ1 (memory_exception_run hrel1 a (.E_SAMO_Addr_Align ()))]
      exact exceptT_throw_run _ σ1
    exact execEquiv_of_atomic_misaligned hrel hact (Or.inl rfl) hrel1

private theorem exec_amo_d_equiv (op : AmoOp) (u : State) (rd : Reg) (rs1 : Reg) (rs2 : Reg)
    (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState)
    (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO (toSailAmoOp op) aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd))
      (exec (Instr.amo op Width.d rd rs1 rs2) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let σ1 := setSailReg σ .nextPC (u.pc + len)
  let a := u.getX rs1
  have hzero : a + zeros (n := 64) = a := by simp [zeros]
  have hwidth_le : ((8 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) = true := rfl
  by_cases hal : a.toNat % 8 = 0
  · -- Aligned case
    have hvalign : is_aligned_vaddr (.Virtaddr a) 8 = true := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 8 = true := hvalign
    have hne : (a.toNat % 8 != 0) = false := by simp [hal]
    have hexec : exec (Instr.amo op Width.d rd rs1 rs2) len u =
        .ok (((u.write64 a (evalAmo op 64 (u.read64 a) (u.getX rs2))).setX rd (u.read64 a)).next len) := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    let loaded := u.read64 a
    let rs2_val := u.getX rs2
    let res := evalAmo op 64 loaded rs2_val
    obtain ⟨σ2, hwr, hregs2, hrel2⟩ := mem_write_value_amo_aligned_run hrel1 a 8 (Or.inr rfl)
      hmem hpalign res (toSailAmoOp op) aq rl
    rw [writeMemBytes_8] at hrel2
    obtain ⟨σ3, hwx, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd loaded
    have hact : (execute_AMO (toSailAmoOp op) aq rl (.Regidx rs2) (.Regidx rs1) 8 (.Regidx rd)).run σ1 =
        .ok RETIRE_SUCCESS σ3 := by
      unfold execute_AMO
      apply sailME_run_eq
      left
      dsimp only
      rw [exceptT_bind_lift_run _ _ σ1 (by rfl : (LeanRV64D.assert ((8 : Nat) ≤b ((LeanRV64D.Functions.xlen_bytes : Int) *i 2).toNat) "extensions/A/zaamo_insts.sail:73.32-73.33").run σ1 = .ok () σ1)]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (get_transformed_data_addr_run hrel1 rs1 (zeros (n := 64)) _ 8)]
        rfl)]
      rw [hzero]
      simp only [hvalign, LeanRV64D.Functions.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        pure_bind]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (translateAddr_run hrel1 a _ rfl)]
        rfl)]
      rw [exceptT_bind_run (a := loaded) (σ₁ := σ1) _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (mem_write_ea_amo_aligned_run hrel1 a 8 (Or.inr rfl) hmem hpalign (toSailAmoOp op) aq rl)]
        rw [exceptT_bind_lift_run _ _ σ1 (mem_read_amo_aligned_run hrel1 a 8 (Or.inr rfl) hmem hpalign (toSailAmoOp op) aq rl)]
        rw [readMemBytes_8]
        simp only [BitVec.setWidth_eq]
        rfl)]
      rw [exceptT_bind_run (a := rs2_val) (σ₁ := σ1) _ _ σ1 (by
        simp only [hwidth_le, ↓reduceIte]
        rw [exceptT_bind_lift_run _ _ σ1 (hrel1.xreg_eq rs2)]
        exact congrArg (fun x => EStateM.Result.ok (Except.ok x) σ1) (amo_trunc_64_eq (u.getX rs2)))]
      simp only [hwidth_le, ↓reduceIte]
      rw [exceptT_bind_lift_run _ _ σ1 (hrel1.xreg_eq rd)]
      have hcas : (toSailAmoOp op == amoop.AMOCAS) = false := toSailAmoOp_ne_AMOCAS op
      have hcomp : (match toSailAmoOp op with
          | .AMOSWAP => (rs2_val : BitVec (8 * 8))
          | .AMOADD => (rs2_val : BitVec (8 * 8)) + loaded
          | .AMOXOR => (rs2_val : BitVec (8 * 8)) ^^^ loaded
          | .AMOAND => (rs2_val : BitVec (8 * 8)) &&& loaded
          | .AMOOR => (rs2_val : BitVec (8 * 8)) ||| loaded
          | .AMOMIN => if zopz0zI_s (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
          | .AMOMAX => if zopz0zK_s (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
          | .AMOMINU => if zopz0zI_u (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
          | .AMOMAXU => if zopz0zK_u (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
          | .AMOCAS => (rs2_val : BitVec (8 * 8))) = res := evalAmo_eq_sailAmoCompute op (8 * 8) loaded rs2_val
      simp only [hcas, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hwr' : (mem_write_value (.Physaddr a) 8
          (sign_extend (m := (8 *i (8 : Nat)).toNat)
            (match toSailAmoOp op with
            | .AMOSWAP => (rs2_val : BitVec (8 * 8))
            | .AMOADD => (rs2_val : BitVec (8 * 8)) + loaded
            | .AMOXOR => (rs2_val : BitVec (8 * 8)) ^^^ loaded
            | .AMOAND => (rs2_val : BitVec (8 * 8)) &&& loaded
            | .AMOOR => (rs2_val : BitVec (8 * 8)) ||| loaded
            | .AMOMIN => if zopz0zI_s (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
            | .AMOMAX => if zopz0zK_s (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
            | .AMOMINU => if zopz0zI_u (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
            | .AMOMAXU => if zopz0zK_u (rs2_val : BitVec (8 * 8)) loaded then rs2_val else loaded
            | .AMOCAS => (rs2_val : BitVec (8 * 8))))
          (.Atomic (toSailAmoOp op, aq, rl, .Data, .Data)) .PBMT_PMA (aq && rl) rl true).run σ1 =
          .ok (.Ok true) σ2 := by
        rw [hcomp]
        have hse64 : sign_extend (m := (8 *i (8 : Nat)).toNat) (res : BitVec (8 * 8)) = res := sign_extend_self_64 res
        rw [hse64]
        exact hwr
      refine (exceptT_bind_lift_run _ _ σ1 hwr').trans ?_
      dsimp only
      refine (exceptT_bind_lift_run _ _ σ2 (by rw [amo_sign_extend_64_eq]; exact hwx)).trans ?_
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hregs2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hret := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen) hrel3
    simpa [State.next, setX_pc_eq, write64_pc_eq] using hret
  · -- Misaligned case
    have hvalign : is_aligned_vaddr (.Virtaddr a) 8 = false := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 8 = false := hvalign
    have hne : (a.toNat % 8 != 0) = true := by simp [hal]
    have hexec : exec (Instr.amo op Width.d rd rs1 rs2) len u = .error .misalignedAtomic := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    have hact : (execute_AMO (toSailAmoOp op) aq rl (.Regidx rs2) (.Regidx rs1) 8 (.Regidx rd)).run σ1 =
        .ok (.Trap (.User, make_sync_exception (.E_SAMO_Addr_Align ()) a, u.pc)) σ1 := by
      unfold execute_AMO
      apply sailME_run_eq
      right
      dsimp only
      rw [exceptT_bind_lift_run _ _ σ1 (by rfl : (LeanRV64D.assert ((8 : Nat) ≤b ((LeanRV64D.Functions.xlen_bytes : Int) *i 2).toNat) "extensions/A/zaamo_insts.sail:73.32-73.33").run σ1 = .ok () σ1)]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (get_transformed_data_addr_run hrel1 rs1 (zeros (n := 64)) _ 8)]
        rfl)]
      rw [hzero]
      have hplat : plat_misaligned_exception (.Atomic (toSailAmoOp op, aq, rl, .Data, .Data)) false = none := rfl
      simp only [hvalign, hplat, LeanRV64D.Functions.not, Bool.not_false, ↓reduceIte, pure_bind]
      rw [exceptT_bind_run _ _ σ1 (by
        rw [exceptT_bind_lift_run _ _ σ1 (translateAddr_run hrel1 a _ rfl)]
        rfl)]
      apply exceptT_bind_throw_run
      rw [exceptT_bind_lift_run _ _ σ1 (mem_write_ea_amo_misaligned_run hrel1 a 8 (by omega) hmem hpalign (toSailAmoOp op) aq rl (Or.inr (by omega)))]
      rw [exceptT_bind_lift_run _ _ σ1 (by
        have heq : (physaddr.Physaddr a == physaddr.Physaddr a) = true := by
          change (a == a) = true; exact BEq.rfl
        simp only [heq]
        rfl : (LeanRV64D.assert (physaddr.Physaddr a == physaddr.Physaddr a) "extensions/A/zaamo_insts.sail:104.29-104.30").run σ1 = .ok () σ1)]
      rw [exceptT_bind_lift_run _ _ σ1 (memory_exception_run hrel1 a (.E_SAMO_Addr_Align ()))]
      exact exceptT_throw_run _ σ1
    exact execEquiv_of_atomic_misaligned hrel hact (Or.inl rfl) hrel1

theorem exec_amo_swap_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOSWAP aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.swap Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .swap u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_swap_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOSWAP aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.swap Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .swap u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_and_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOAND aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.and Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .and u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_and_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOAND aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.and Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .and u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_or_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOOR aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.or Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .or u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_or_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOOR aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.or Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .or u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_xor_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOXOR aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.xor Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .xor u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_xor_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOXOR aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.xor Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .xor u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_add_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOADD aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.add Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .add u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_add_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOADD aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.add Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .add u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_min_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOMIN aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.min Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .min u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_min_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOMIN aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.min Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .min u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_max_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOMAX aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.max Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .max u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_max_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOMAX aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.max Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .max u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_minu_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOMINU aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.minu Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .minu u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_minu_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOMINU aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.minu Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .minu u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_maxu_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_AMO amoop.AMOMAXU aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.maxu Width.w rd rs1 rs2) len u) len u σ :=
  exec_amo_w_equiv .maxu u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_amo_maxu_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_AMO amoop.AMOMAXU aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.amo AmoOp.maxu Width.d rd rs1 rs2) len u) len u σ :=
  exec_amo_d_equiv .maxu u rd rs1 rs2 aq rl len hlen σ hrel hmem

theorem exec_lr_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_LOADRES aq rl (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.lr Width.w rd rs1) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let σ1 := setSailReg σ .nextPC (u.pc + len)
  let a := u.getX rs1
  by_cases hal : a.toNat % 4 = 0
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 4 = true := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 4 = true := hvalign
    have hne : (a.toNat % 4 != 0) = false := by simp [hal]
    have hexec : exec (Instr.lr Width.w rd rs1) len u =
        .ok ({ u.setX rd ((u.read32 a).signExtend 64) with reservation := some a }.next len) := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    obtain ⟨σ2, hwx, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd ((u.read32 a).signExtend 64)
    have hact : (execute_LOADRES aq rl (.Regidx rs1) 4 (.Regidx rd)).run σ1 =
        .ok RETIRE_SUCCESS σ2 := by
      unfold execute_LOADRES
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((4 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:43.28-43.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (vmem_read_lr_aligned_run hrel1 hres rs1 4 (Or.inl rfl) hmem hpalign aq rl)]
      rw [readMemBytes_4]
      dsimp only
      rw [amo_sign_extend_32_eq]
      rw [sailM_bind_run _ _ _ hwx]
      rfl
    have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hret := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen)
      (hrel2.with_reservation (some a))
    simpa [State.next, setX_pc_eq] using hret
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 4 = false := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hne : (a.toNat % 4 != 0) = true := by simp [hal]
    have hexec : exec (Instr.lr Width.w rd rs1) len u = .error .misalignedAtomic := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    have hact : (execute_LOADRES aq rl (.Regidx rs1) 4 (.Regidx rd)).run σ1 =
        .ok (.Trap (.User, make_sync_exception (.E_Load_Access_Fault ()) a, u.pc)) σ1 := by
      unfold execute_LOADRES
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((4 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:43.28-43.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (vmem_read_lr_misaligned_run hrel1 rs1 4 hvalign aq rl)]
      rfl
    exact execEquiv_of_atomic_misaligned hrel hact (Or.inr (Or.inr (Or.inr rfl))) hrel1

theorem exec_lr_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_LOADRES aq rl (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.lr Width.d rd rs1) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let σ1 := setSailReg σ .nextPC (u.pc + len)
  let a := u.getX rs1
  by_cases hal : a.toNat % 8 = 0
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 8 = true := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 8 = true := hvalign
    have hne : (a.toNat % 8 != 0) = false := by simp [hal]
    have hexec : exec (Instr.lr Width.d rd rs1) len u =
        .ok ({ u.setX rd (u.read64 a) with reservation := some a }.next len) := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    obtain ⟨σ2, hwx, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (u.read64 a)
    have hact : (execute_LOADRES aq rl (.Regidx rs1) 8 (.Regidx rd)).run σ1 =
        .ok RETIRE_SUCCESS σ2 := by
      unfold execute_LOADRES
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((8 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:43.28-43.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (vmem_read_lr_aligned_run hrel1 hres rs1 8 (Or.inr rfl) hmem hpalign aq rl)]
      rw [readMemBytes_8]
      dsimp only
      rw [amo_sign_extend_64_eq]
      rw [sailM_bind_run _ _ _ hwx]
      rfl
    have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hret := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen)
      (hrel2.with_reservation (some a))
    simpa [State.next, setX_pc_eq] using hret
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 8 = false := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hne : (a.toNat % 8 != 0) = true := by simp [hal]
    have hexec : exec (Instr.lr Width.d rd rs1) len u = .error .misalignedAtomic := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    have hact : (execute_LOADRES aq rl (.Regidx rs1) 8 (.Regidx rd)).run σ1 =
        .ok (.Trap (.User, make_sync_exception (.E_Load_Access_Fault ()) a, u.pc)) σ1 := by
      unfold execute_LOADRES
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((8 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:43.28-43.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (vmem_read_lr_misaligned_run hrel1 rs1 8 hvalign aq rl)]
      rfl
    exact execEquiv_of_atomic_misaligned hrel hact (Or.inr (Or.inr (Or.inr rfl))) hrel1

theorem exec_sc_w_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 4) :
    ExecEquiv (execute_STORECON aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 4 (regidx.Regidx rd)) (exec (Instr.sc Width.w rd rs1 rs2) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let σ1 := setSailReg σ .nextPC (u.pc + len)
  let a := u.getX rs1
  let data := (u.getX rs2).extractLsb' 0 32
  by_cases hal : a.toNat % 4 = 0
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 4 = true := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 4 = true := hvalign
    have hne : (a.toNat % 4 != 0) = false := by simp [hal]
    let ok := (u.reservation == some a)
    let u' := if ok then u.write32 a data else u
    have hexec : exec (Instr.sc Width.w rd rs1 rs2) len u =
        .ok ({ u'.setX rd (if ok then 0#64 else 1#64) with reservation := none }.next len) := by
      simp [exec, a, data, ok, u', hne]; rfl
    rw [hexec]
    obtain ⟨σ2, hwr, hrel2, hnpc2⟩ := vmem_write_sc_aligned_run hrel1 hres rs1 4 (Or.inl rfl)
      hmem hpalign data aq rl
    rw [writeMemBytes_4] at hrel2
    obtain ⟨σ3, hwx, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd (if ok then 0#64 else 1#64)
    have hact : (execute_STORECON aq rl (.Regidx rs2) (.Regidx rs1) 4 (.Regidx rd)).run σ1 =
        .ok RETIRE_SUCCESS σ3 := by
      unfold execute_STORECON
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((4 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:68.28-68.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
      rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ1)]
      rw [extract_sc_32_eq]
      rw [sailM_bind_run _ _ _ hwr]
      dsimp only
      rw [storecon_result_eq ok]
      rw [sailM_bind_run _ _ _ hwx]
      rw [hres.cancel_eq]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hret := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen)
      (hrel3.with_reservation none)
    have hpc_u' : u'.pc = u.pc := by dsimp only [u']; split <;> simp [write32_pc_eq]
    have hnext : { ({ u'.setX rd (if ok then 0#64 else 1#64) with reservation := none }) with pc := u.pc + len } =
        ({ u'.setX rd (if ok then 0#64 else 1#64) with reservation := none }).next len := by
      simp [State.next, setX_pc_eq, hpc_u']
    rw [← hnext]
    exact hret
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 4 = false := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hne : (a.toNat % 4 != 0) = true := by simp [hal]
    have hexec : exec (Instr.sc Width.w rd rs1 rs2) len u = .error .misalignedAtomic := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    have hact : (execute_STORECON aq rl (.Regidx rs2) (.Regidx rs1) 4 (.Regidx rd)).run σ1 =
        .ok (.Trap (.User, make_sync_exception (.E_SAMO_Access_Fault ()) a, u.pc)) σ1 := by
      unfold execute_STORECON
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((4 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:68.28-68.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
      rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ1)]
      rw [extract_sc_32_eq]
      rw [sailM_bind_run _ _ _ (vmem_write_sc_misaligned_run hrel1 rs1 4 data hvalign aq rl)]
      rfl
    exact execEquiv_of_atomic_misaligned hrel hact (Or.inr (Or.inl rfl)) hrel1

theorem exec_sc_d_equiv (u : State) (hres : ReservationAxioms u) (rd : Reg) (rs1 : Reg) (rs2 : Reg) (aq : Bool) (rl : Bool) (len : BitVec 64) (hlen : ValidInstrLen len) (σ : SailState) (hrel : StateRel u σ) (hmem : ValidMemRange (State.getX u rs1) 8) :
    ExecEquiv (execute_STORECON aq rl (regidx.Regidx rs2) (regidx.Regidx rs1) 8 (regidx.Regidx rd)) (exec (Instr.sc Width.d rd rs1 rs2) len u) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  let σ1 := setSailReg σ .nextPC (u.pc + len)
  let a := u.getX rs1
  let data := u.getX rs2
  by_cases hal : a.toNat % 8 = 0
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 8 = true := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hpalign : is_aligned_paddr (.Physaddr a) 8 = true := hvalign
    have hne : (a.toNat % 8 != 0) = false := by simp [hal]
    let ok := (u.reservation == some a)
    let u' := if ok then u.write64 a data else u
    have hexec : exec (Instr.sc Width.d rd rs1 rs2) len u =
        .ok ({ u'.setX rd (if ok then 0#64 else 1#64) with reservation := none }.next len) := by
      simp [exec, a, data, ok, u', hne]; rfl
    rw [hexec]
    obtain ⟨σ2, hwr, hrel2, hnpc2⟩ := vmem_write_sc_aligned_run hrel1 hres rs1 8 (Or.inr rfl)
      hmem hpalign data aq rl
    rw [writeMemBytes_8] at hrel2
    obtain ⟨σ3, hwx, hrel3, hnpc3⟩ := hrel2.wX_bits_run rd (if ok then 0#64 else 1#64)
    have hact : (execute_STORECON aq rl (.Regidx rs2) (.Regidx rs1) 8 (.Regidx rd)).run σ1 =
        .ok RETIRE_SUCCESS σ3 := by
      unfold execute_STORECON
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((8 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:68.28-68.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
      rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ1)]
      rw [extract_sc_64_eq]
      rw [sailM_bind_run _ _ _ hwr]
      dsimp only
      rw [storecon_result_eq ok]
      rw [sailM_bind_run _ _ _ hwx]
      rw [hres.cancel_eq]
      rfl
    have hnpc3' : σ3.regs.get? .nextPC = some (u.pc + len) := by
      rw [hnpc3, hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
    have hret := execEquiv_of_retire hrel hact hnpc3' (next_pc_aligned hrel.pc_aligned hlen)
      (hrel3.with_reservation none)
    have hpc_u' : u'.pc = u.pc := by dsimp only [u']; split <;> simp [write64_pc_eq]
    have hnext : { ({ u'.setX rd (if ok then 0#64 else 1#64) with reservation := none }) with pc := u.pc + len } =
        ({ u'.setX rd (if ok then 0#64 else 1#64) with reservation := none }).next len := by
      simp [State.next, setX_pc_eq, hpc_u']
    rw [← hnext]
    exact hret
  · have hvalign : is_aligned_vaddr (.Virtaddr a) 8 = false := by
      rw [is_aligned_vaddr_eq]; simpa using hal
    have hne : (a.toNat % 8 != 0) = true := by simp [hal]
    have hexec : exec (Instr.sc Width.d rd rs1 rs2) len u = .error .misalignedAtomic := by
      simp [exec, a, hne]; rfl
    rw [hexec]
    have hact : (execute_STORECON aq rl (.Regidx rs2) (.Regidx rs1) 8 (.Regidx rd)).run σ1 =
        .ok (.Trap (.User, make_sync_exception (.E_SAMO_Access_Fault ()) a, u.pc)) σ1 := by
      unfold execute_STORECON
      rw [sailM_bind_run _ _ _ (by rfl : (LeanRV64D.assert ((8 : Nat) ≤b LeanRV64D.Functions.xlen_bytes) "extensions/A/zalrsc_insts.sail:68.28-68.29").run σ1 = .ok () σ1)]
      rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
      rw [sailM_bind_run _ _ _ (sailM_pure_run _ σ1)]
      rw [extract_sc_64_eq]
      rw [sailM_bind_run _ _ _ (vmem_write_sc_misaligned_run hrel1 rs1 8 data hvalign aq rl)]
      rfl
    exact execEquiv_of_atomic_misaligned hrel hact (Or.inr (Or.inl rfl)) hrel1

end RV64.User.SailEquiv
