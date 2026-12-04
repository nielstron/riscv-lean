import LeanRV64D.ZicsrInsts
import RISCV.User.Exec

/-!
# Sail equivalence proofs for Zicsr (`fflags`, `frm`, `fcsr`)

Proves that `csrRead`, `csrWrite`, CSR access-type write gating, CSR read-modify-write value
computation, and `State.raise` (`accrue_fflags`) in `RISCV.User.Exec` are equivalent to their
authoritative Sail definitions in `LeanRV64D`.
-/

namespace RV64.User.SailEquiv

open LeanRV64D.Functions
open LeanRV64D.Defs
open RV64.User

def toSailCsrOp : CsrOp → csrop
  | .rw => csrop.CSRRW
  | .rs => csrop.CSRRS
  | .rc => csrop.CSRRC

/-- Pack user-mode `frm` and `fflags` into Sail's 32-bit `fcsr` register layout. -/
def packFcsr (frm : BitVec 3) (fflags : BitVec 5) : BitVec 32 :=
  (frm ++ fflags).setWidth 32

theorem get_Fcsr_FFLAGS_packFcsr (frm : BitVec 3) (fflags : BitVec 5) :
    _get_Fcsr_FFLAGS (packFcsr frm fflags) = fflags := by
  simp only [_get_Fcsr_FFLAGS, packFcsr, Sail.BitVec.extractLsb]
  bv_decide

theorem get_Fcsr_FRM_packFcsr (frm : BitVec 3) (fflags : BitVec 5) :
    _get_Fcsr_FRM (packFcsr frm fflags) = frm := by
  simp only [_get_Fcsr_FRM, packFcsr, Sail.BitVec.extractLsb]
  bv_decide

/-! ## `csrRead` equivalence for `fflags` (`0x001`), `frm` (`0x002`), `fcsr` (`0x003`) -/

theorem csrRead_fflags_eq (s : State) :
    csrRead s 0x001#12 = some (zero_extend (m := 64) (_get_Fcsr_FFLAGS (packFcsr s.frm s.fflags))) := by
  rw [get_Fcsr_FFLAGS_packFcsr]
  simp [csrRead, zero_extend, Sail.BitVec.zeroExtend]

theorem csrRead_frm_eq (s : State) :
    csrRead s 0x002#12 = some (zero_extend (m := 64) (_get_Fcsr_FRM (packFcsr s.frm s.fflags))) := by
  rw [get_Fcsr_FRM_packFcsr]
  simp [csrRead, zero_extend, Sail.BitVec.zeroExtend]

theorem csrRead_fcsr_eq (s : State) :
    csrRead s 0x003#12 = some (zero_extend (m := 64) (packFcsr s.frm s.fflags)) := by
  simp only [csrRead, packFcsr, zero_extend, Sail.BitVec.zeroExtend]
  congr 1

/-! ## `csrWrite` equivalence for `fflags`, `frm`, `fcsr` -/

theorem csrWrite_fflags_eq (s : State) (v : BitVec 64) :
    let s' := csrWrite s 0x001#12 v
    s'.frm = _get_Fcsr_FRM (packFcsr s.frm s.fflags) ∧
    s'.fflags = Sail.BitVec.extractLsb v 4 0 := by
  rw [get_Fcsr_FRM_packFcsr]
  simp only [csrWrite, Sail.BitVec.extractLsb]
  refine ⟨rfl, ?_⟩
  bv_decide

theorem csrWrite_frm_eq (s : State) (v : BitVec 64) :
    let s' := csrWrite s 0x002#12 v
    s'.frm = Sail.BitVec.extractLsb v 2 0 ∧
    s'.fflags = _get_Fcsr_FFLAGS (packFcsr s.frm s.fflags) := by
  rw [get_Fcsr_FFLAGS_packFcsr]
  simp only [csrWrite, Sail.BitVec.extractLsb]
  refine ⟨?_, rfl⟩
  bv_decide

theorem csrWrite_fcsr_eq (s : State) (v : BitVec 64) :
    let s' := csrWrite s 0x003#12 v
    s'.frm = Sail.BitVec.extractLsb v 7 5 ∧
    s'.fflags = Sail.BitVec.extractLsb v 4 0 := by
  simp only [csrWrite, Sail.BitVec.extractLsb]
  constructor <;> bv_decide

/-! ## `accrue_fflags` equivalence with `State.raise` -/

theorem accrue_fflags_packFcsr (frm : BitVec 3) (fflags flags : BitVec 5) :
    Sail.BitVec.updateSubrange (packFcsr frm fflags) 4 0
      (_get_Fcsr_FFLAGS (packFcsr frm fflags) ||| flags) =
    packFcsr frm (fflags ||| flags) := by
  rw [get_Fcsr_FFLAGS_packFcsr]
  simp only [packFcsr, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  bv_decide

/-! ## CSR write-gating and value computation (`csr_access_type`, `doCSR`) -/

theorem csr_writes_eq (op : CsrOp) (rd_is_x0 : Bool) (src : BitVec 5) :
    (csr_access_type (toSailCsrOp op) rd_is_x0 (src == 0#5) != CSRAccessType.CSRRead) =
    (op == .rw || src != 0) := by
  cases op <;> cases rd_is_x0 <;> cases h : (src == 0#5) <;>
    simp [csr_access_type, toSailCsrOp, bne, h] <;> decide

theorem csr_write_val_eq (op : CsrOp) (old v : BitVec 64) :
    (match toSailCsrOp op with
     | .CSRRW => v
     | .CSRRS => old ||| v
     | .CSRRC => old &&& Complement.complement v) =
    (match op with
     | .rw => v
     | .rs => old ||| v
     | .rc => old &&& ~~~v) := by
  cases op <;> rfl

theorem csr_imm_extend_eq (imm : BitVec 5) :
    zero_extend (m := 64) imm = imm.setWidth 64 := by
  simp [zero_extend, Sail.BitVec.zeroExtend]

end RV64.User.SailEquiv
