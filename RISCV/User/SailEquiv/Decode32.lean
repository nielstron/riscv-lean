import RISCV.User.SailEquiv.Generated.InstrRel
import RISCV.User.SailEquiv.ControlHelpers

/-!
# Sail ↔ User 32-Bit Decode Equivalence Proofs (`decode32` ↔ Sail `ext_decode`)

Per-opcode 32-bit decode equivalence proofs verified against `Generated/CheckStatements.lean` and
routed via `Generated/DecodeRouter.lean`.
-/

namespace RV64.User.SailEquiv

open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

set_option maxRecDepth 8192

/-! ## Private bit-field and Sail decode helpers -/

private theorem extractLsb_eq_ofNat_fld (w : BitVec 32) (hi lo : Nat) (h : lo ≤ hi) :
    Sail.BitVec.extractLsb w hi lo = BitVec.ofNat (hi - lo + 1) (fld w.toNat hi lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, fld]
  have h1 : hi + 1 - lo = hi - lo + 1 := by omega
  rw [h1, Nat.mod_mod]

private theorem extractLsb_fld_eq {w : BitVec 32} {hi lo k : Nat} (hle : lo ≤ hi)
    (h : fld w.toNat hi lo = k) :
    Sail.BitVec.extractLsb w hi lo = BitVec.ofNat (hi - lo + 1) k := by
  rw [extractLsb_eq_ofNat_fld w hi lo hle, h]

private theorem extractLsb_opc_eq {w : BitVec 32} {k : Nat}
    (h : fld w.toNat 6 0 = k) :
    Sail.BitVec.extractLsb w 6 0 = BitVec.ofNat 7 k := by
  rw [extractLsb_eq_ofNat_fld w 6 0 (by omega), h]

private theorem extractLsb_f3_eq {w : BitVec 32} {k : Nat}
    (h : fld w.toNat 14 12 = k) :
    Sail.BitVec.extractLsb w 14 12 = BitVec.ofNat 3 k := by
  rw [extractLsb_eq_ofNat_fld w 14 12 (by omega), h]

private theorem beq_extractLsb_sub_false {hi lo bhi blo : Nat} {w : BitVec 32}
    {val : BitVec (bhi - blo + 1)} {c : BitVec (hi - lo + 1)}
    (hval : Sail.BitVec.extractLsb w bhi blo = val)
    (hlo : lo ≤ blo) (hhi : bhi ≤ hi) (hble : blo ≤ bhi)
    (hne : (val == c.extractLsb' (blo - lo) (bhi - blo + 1)) = false) :
    (Sail.BitVec.extractLsb w hi lo == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have hsub : (Sail.BitVec.extractLsb w hi lo).extractLsb' (blo - lo) (bhi - blo + 1) =
      c.extractLsb' (blo - lo) (bhi - blo + 1) :=
    congrArg (fun x => x.extractLsb' (blo - lo) (bhi - blo + 1)) heq
  have hcomp : (Sail.BitVec.extractLsb w hi lo).extractLsb' (blo - lo) (bhi - blo + 1) =
      Sail.BitVec.extractLsb w bhi blo := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat]
    have hsh : ((w.toNat >>> lo) % 2 ^ (hi - lo + 1)) >>> (blo - lo) =
        ((w.toNat >>> lo) >>> (blo - lo)) % 2 ^ (hi - lo + 1 - (blo - lo)) := by
      simp only [Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (hi - lo + 1) = 2 ^ (hi - lo + 1 - (blo - lo)) * 2 ^ (blo - lo) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mod_mul_left_div_self]
    rw [hsh, ← Nat.shiftRight_add]
    have hblo : lo + (blo - lo) = blo := by omega
    rw [hblo]
    have hdvd : 2 ^ (bhi - blo + 1) ∣ 2 ^ (hi - lo + 1 - (blo - lo)) :=
      Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mod_mod_of_dvd _ hdvd
  rw [hcomp, hval] at hsub
  simp [hsub] at hne

private theorem beq_bv32_sub_false {bhi blo : Nat} {w : BitVec 32}
    {val : BitVec (bhi - blo + 1)} {c : BitVec 32}
    (hval : Sail.BitVec.extractLsb w bhi blo = val)
    (hne : (val == c.extractLsb' blo (bhi - blo + 1)) = false) :
    (w == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  subst heq
  have hsub : Sail.BitVec.extractLsb w bhi blo = w.extractLsb' blo (bhi - blo + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
  rw [hsub] at hval
  simp [hval] at hne

private theorem extractLsb_sub_eq {hi lo bhi blo : Nat} {w : BitVec 32}
    {val : BitVec (hi - lo + 1)}
    (hval : Sail.BitVec.extractLsb w hi lo = val)
    (hlo : lo ≤ blo) (hhi : bhi ≤ hi) (hble : blo ≤ bhi) :
    Sail.BitVec.extractLsb w bhi blo = val.extractLsb' (blo - lo) (bhi - blo + 1) := by
  rw [← hval]
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat]
  have hsh : ((w.toNat >>> lo) % 2 ^ (hi - lo + 1)) >>> (blo - lo) =
      ((w.toNat >>> lo) >>> (blo - lo)) % 2 ^ (hi - lo + 1 - (blo - lo)) := by
    simp only [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (hi - lo + 1) = 2 ^ (hi - lo + 1 - (blo - lo)) * 2 ^ (blo - lo) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mod_mul_left_div_self]
  rw [hsh, ← Nat.shiftRight_add]
  have hblo : lo + (blo - lo) = blo := by omega
  rw [hblo]
  have hdvd : 2 ^ (bhi - blo + 1) ∣ 2 ^ (hi - lo + 1 - (blo - lo)) :=
    Nat.pow_dvd_pow 2 (by omega)
  exact (Nat.mod_mod_of_dvd _ hdvd).symm

private theorem reg_fld_eq (w : BitVec 32) (hi lo : Nat) (h : hi - lo + 1 = 5) (hle : lo ≤ hi) :
    reg (fld w.toNat hi lo) = BitVec.cast h (Sail.BitVec.extractLsb w hi lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [reg, fld, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, BitVec.toNat_cast]
  have h1 : hi + 1 - lo = 5 := by omega
  rw [h1, h, Nat.mod_mod]

private theorem fld_eq_toNat_extractLsb (w : BitVec 32) (hi lo : Nat) (h : lo ≤ hi) :
    fld w.toNat hi lo = (Sail.BitVec.extractLsb w hi lo).toNat := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, fld]
  have h1 : hi + 1 - lo = hi - lo + 1 := by omega
  rw [h1]

private theorem ofNat_toNat_zeroExtend {m n : Nat} (x : BitVec m) :
    BitVec.ofNat n x.toNat = x.zeroExtend n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend]

private theorem immS_eq (w : BitVec 32) :
    (Sail.BitVec.extractLsb w 31 25 +++ Sail.BitVec.extractLsb w 11 7 : BitVec 12) =
    BitVec.ofNat 12 (fld w.toNat 31 25 * 32 + fld w.toNat 11 7) := by
  rw [fld_eq_toNat_extractLsb w 31 25 (by omega), fld_eq_toNat_extractLsb w 11 7 (by omega),
      BitVec.ofNat_add, BitVec.ofNat_mul, ofNat_toNat_zeroExtend, ofNat_toNat_zeroExtend]
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]
  bv_decide

private theorem immB_eq (w : BitVec 32) :
    ((((Sail.BitVec.extractLsb w 31 31 +++ Sail.BitVec.extractLsb w 7 7) +++
       Sail.BitVec.extractLsb w 30 25) +++ Sail.BitVec.extractLsb w 11 8) +++ 0#1 : BitVec 13) =
    BitVec.ofNat 13 (fld w.toNat 31 31 <<< 12 ||| fld w.toNat 7 7 <<< 11 |||
      fld w.toNat 30 25 <<< 5 ||| fld w.toNat 11 8 <<< 1) := by
  rw [fld_eq_toNat_extractLsb w 31 31 (by omega), fld_eq_toNat_extractLsb w 7 7 (by omega),
      fld_eq_toNat_extractLsb w 30 25 (by omega), fld_eq_toNat_extractLsb w 11 8 (by omega)]
  simp only [Nat.shiftLeft_eq, BitVec.ofNat_or, BitVec.ofNat_mul, ofNat_toNat_zeroExtend,
    Sail.BitVec.extractLsb, BitVec.extractLsb]
  bv_decide

private theorem immJ_eq (w : BitVec 32) :
    ((((Sail.BitVec.extractLsb w 31 31 +++ Sail.BitVec.extractLsb w 19 12) +++
       Sail.BitVec.extractLsb w 20 20) +++ Sail.BitVec.extractLsb w 30 21) +++ 0#1 : BitVec 21) =
    BitVec.ofNat 21 (fld w.toNat 31 31 <<< 20 ||| fld w.toNat 19 12 <<< 12 |||
      fld w.toNat 20 20 <<< 11 ||| fld w.toNat 30 21 <<< 1) := by
  rw [fld_eq_toNat_extractLsb w 31 31 (by omega), fld_eq_toNat_extractLsb w 19 12 (by omega),
      fld_eq_toNat_extractLsb w 20 20 (by omega), fld_eq_toNat_extractLsb w 30 21 (by omega)]
  simp only [Nat.shiftLeft_eq, BitVec.ofNat_or, BitVec.ofNat_mul, ofNat_toNat_zeroExtend,
    Sail.BitVec.extractLsb, BitVec.extractLsb]
  bv_decide

private theorem append_zero1_bit0 {n : Nat} (x : BitVec n) :
    (x +++ 0#1).extractLsb' 0 1 = 0#1 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', BitVec.toNat_append, Nat.shiftLeft_eq]

private theorem ite_false_jp_run {c : Bool} {t : SailM instruction} {rest : SailM instruction}
    {σ : SailState} (hc : c = false) :
    (if c = true then t else (pure (none : Option instruction) >>= fun x =>
       match x with | some result => pure result | none => rest)).run σ = rest.run σ := by
  simp [hc]

private theorem ite_true_jp_some {c : Bool} {m : SailM (Option instruction)}
    {rest : SailM instruction} {σ : SailState} {res : instruction}
    (hc : c = true) (hm : m.run σ = .ok (some res) σ) :
    (if c = true then (m >>= fun x =>
       match x with | some result => pure result | none => rest)
     else (pure (none : Option instruction) >>= fun x =>
       match x with | some result => pure result | none => rest)).run σ = .ok res σ := by
  simp only [hc, ↓reduceIte]
  rw [sailM_bind_run _ _ _ hm]
  rfl

private theorem ite_true_jp_none {c : Bool} {m : SailM (Option instruction)}
    {rest : SailM instruction} {σ : SailState}
    (hc : c = true) (hm : m.run σ = .ok none σ) :
    (if c = true then (m >>= fun x =>
       match x with | some result => pure result | none => rest)
     else (pure (none : Option instruction) >>= fun x =>
       match x with | some result => pure result | none => rest)).run σ = rest.run σ := by
  simp only [hc, ↓reduceIte]
  rw [sailM_bind_run _ _ _ hm]

private theorem ite_either_jp_none {c : Bool} {m : SailM (Option instruction)}
    {rest : SailM instruction} {σ : SailState}
    (hm : m.run σ = .ok none σ) :
    (if c = true then (m >>= fun x =>
       match x with | some result => pure result | none => rest)
     else (pure (none : Option instruction) >>= fun x =>
       match x with | some result => pure result | none => rest)).run σ = rest.run σ := by
  cases c
  · simp
  · simp only [↓reduceIte]; rw [sailM_bind_run _ _ _ hm]

private theorem bind_jp_none {m : SailM (Option instruction)} {rest : SailM instruction}
    {σ : SailState} (hm : m.run σ = .ok none σ) :
    (m >>= fun x => match x with | some result => pure result | none => rest).run σ = rest.run σ := by
  rw [sailM_bind_run _ _ _ hm]

private theorem bind_jp_some {m : SailM (Option instruction)} {rest : SailM instruction}
    {σ : SailState} {res : instruction} (hm : m.run σ = .ok (some res) σ) :
    (m >>= fun x => match x with | some result => pure result | none => rest).run σ = .ok res σ := by
  rw [sailM_bind_run _ _ _ hm]
  rfl

private theorem ite_false_run {α : Type} {c : Bool} {t e : SailM α} {σ : SailState}
    (hc : c = false) :
    (if c = true then t else e).run σ = e.run σ := by
  simp [hc]

private theorem ite_true_run {α : Type} {c : Bool} {t e : SailM α} {σ : SailState}
    (hc : c = true) :
    (if c = true then t else e).run σ = t.run σ := by
  simp [hc]

private theorem currentlyEnabled_Zihintpause_run (σ : SailState) :
    (currentlyEnabled .Ext_Zihintpause).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Svinval_run (σ : SailState) :
    (currentlyEnabled .Ext_Svinval).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zawrs_run (σ : SailState) :
    (currentlyEnabled .Ext_Zawrs).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zifencei_run (σ : SailState) :
    (currentlyEnabled .Ext_Zifencei).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zicsr_run (σ : SailState) :
    (currentlyEnabled .Ext_Zicsr).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zihintntl_run (σ : SailState) :
    (currentlyEnabled .Ext_Zihintntl).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zbkb_run (σ : SailState) :
    (currentlyEnabled .Ext_Zbkb).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zicond_run (σ : SailState) :
    (currentlyEnabled .Ext_Zicond).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_A_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_A).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_Zaamo_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zaamo).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_Zalrsc_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zalrsc).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_M_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_M).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_Zmmul_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zmmul).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_B_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_B).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_Zba_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zba).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_Zbb_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zbb).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_Zbs_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zbs).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_F_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_F).run σ = .ok true σ := by
  obtain ⟨ms, hms, hfs, _, _⟩ := hrel.mstatus_ok
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  simp [hfs]; rfl

private theorem currentlyEnabled_D_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_D).run σ = .ok true σ := by
  obtain ⟨ms, hms, hfs, _, _⟩ := hrel.mstatus_ok
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  simp only [hfs, LeanRV64D.Functions.flen, userMisa]
  rfl

private theorem currentlyEnabled_Smstateen_run (σ : SailState) :
    (currentlyEnabled .Ext_Smstateen).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Ssstateen_run (σ : SailState) :
    (currentlyEnabled .Ext_Ssstateen).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem is_sstateen_accessible_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (is_sstateen_accessible ()).run σ = .ok false σ := by
  simp only [is_sstateen_accessible]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_S_run hrel)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Smstateen_run σ)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Ssstateen_run σ)]
  rfl

private theorem get_sstateen0_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (get_sstateen 0).run σ = .ok 0xFFFFFFFF_FFFFFFFF#64 σ := by
  simp only [get_sstateen]
  rw [sailM_bind_run _ _ _ (is_sstateen_accessible_run hrel)]
  rfl

private theorem is_zfinx_enabled_by_stateen_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (is_zfinx_enabled_by_stateen ()).run σ = .ok true σ := by
  simp only [is_zfinx_enabled_by_stateen]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .cur_privilege σ hrel.priv_user)]
  simp only [check_stateen_bit, get_mstateen, is_mstateen_accessible, LeanRV64D.Functions.not,
    hartSupports, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [bind_assoc, sailM_bind_run _ _ _ (sailM_readReg_run .mstateen0 σ hrel.mstateen0_eq)]
  rw [bind_assoc, sailM_bind_run _ _ _ (get_sstateen0_run hrel)]
  rfl

private theorem currentlyEnabled_Zfinx_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zfinx).run σ = .ok false σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_pure_run true σ)]
  rw [sailM_bind_run _ _ _ (is_zfinx_enabled_by_stateen_run hrel)]
  rfl

private theorem haveSingleFPU_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (haveSingleFPU ()).run σ = .ok true σ := by
  unfold haveSingleFPU
  rw [sailM_bind_run _ _ _ (currentlyEnabled_F_run hrel)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zfinx_run hrel)]
  rfl

private theorem haveDoubleFPU_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (haveDoubleFPU ()).run σ = .ok true σ := by
  unfold haveDoubleFPU
  rw [sailM_bind_run _ _ _ (currentlyEnabled_D_run hrel)]
  have h : (currentlyEnabled .Ext_Zdinx).run σ = .ok false σ := by
    simp only [currentlyEnabled, hartSupports]
    rw [bind_assoc, sailM_bind_run _ _ _ (sailM_pure_run true σ)]
    rw [bind_assoc, sailM_bind_run _ _ _ (is_zfinx_enabled_by_stateen_run hrel)]
    rfl
  rw [sailM_bind_run _ _ _ h]
  rfl

private theorem amo_encoding_valid_run {u : State} {σ : SailState} (hrel : StateRel u σ)
    {width : Nat} (hw : width = 4 ∨ width = 8) {op : amoop} (hop : (op == .AMOCAS) = false)
    (rs2 rd : regidx) :
    (amo_encoding_valid width op rs2 rd).run σ = .ok true σ := by
  rcases rs2 with ⟨r2⟩; rcases rd with ⟨r3⟩
  unfold amo_encoding_valid
  simp only [hop, Bool.false_eq_true, ↓reduceIte]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zaamo_run hrel)]
  rcases hw with rfl | rfl <;> (
    simp only [show ((4 : Nat) <b 4) = false by decide, show ((8 : Nat) <b 4) = false by decide,
      Bool.false_eq_true, ↓reduceIte, LeanRV64D.Functions.xlen_bytes,
      Bool.false_and, Bool.true_and, amocas_odd_register_reserved_behavior]
    split <;> rfl)

private theorem encdec_freg_backwards_matches_eq (r : BitVec 5) :
    encdec_freg_backwards_matches r = true := rfl

private theorem bool_bit_backwards_matches_eq (b : BitVec 1) :
    bool_bit_backwards_matches b = true := by
  have h : b = 0#1 ∨ b = 1#1 := by bv_decide
  rcases h with rfl | rfl <;> rfl

private theorem width_enc_backwards_2 : width_enc_backwards 2#2 = 4 := rfl
private theorem width_enc_backwards_3 : width_enc_backwards 3#2 = 8 := rfl

private theorem float_load_store_width_supported_4_run {u : State} {σ : SailState}
    (hrel : StateRel u σ) :
    (float_load_store_width_supported (4 : Int).toNat).run σ = .ok true σ :=
  currentlyEnabled_F_run hrel

private theorem float_load_store_width_supported_8_run {u : State} {σ : SailState}
    (hrel : StateRel u σ) :
    (float_load_store_width_supported (8 : Int).toNat).run σ = .ok true σ :=
  currentlyEnabled_D_run hrel

private theorem encdec_rounding_mode_backwards_eq (srm : rounding_mode) (σ : SailState) :
    (encdec_rounding_mode_backwards (encdec_rounding_mode_forwards srm)).run σ = .ok srm σ := by
  cases srm <;> rfl

private theorem encdec_rounding_mode_backwards_matches_eq (srm : rounding_mode) :
    encdec_rounding_mode_backwards_matches (encdec_rounding_mode_forwards srm) = true := by
  cases srm <;> rfl

private theorem encdec_reg_backwards_run (r : BitVec 5) (σ : SailState) :
    (encdec_reg_backwards r).run σ = .ok (.Regidx r) σ := by
  simp only [encdec_reg_backwards, LeanRV64D.Functions.not, LeanRV64D.Functions.base_E_enabled,
    Bool.not_false, Bool.true_or, ↓reduceIte]
  have hr : Sail.BitVec.extractLsb r (Int.toNat ((LeanRV64D.Functions.regidx_bit_width : Int) - 1)) 0 = r := by
    simp only [LeanRV64D.Functions.regidx_bit_width, Sail.BitVec.extractLsb]; bv_decide
  rw [hr]; rfl

private theorem encdec_reg_backwards_matches_eq (r : BitVec 5) :
    encdec_reg_backwards_matches r = true := rfl

private theorem encdec_uop_backwards_lui (σ : SailState) :
    (encdec_uop_backwards 0b0110111#7).run σ = .ok .LUI σ := rfl

private theorem encdec_uop_backwards_auipc (σ : SailState) :
    (encdec_uop_backwards 0b0010111#7).run σ = .ok .AUIPC σ := rfl

private theorem lsop_matches_false {w : BitVec 32} {opc : BitVec 7}
    (hopc : Sail.BitVec.extractLsb w 6 0 = opc)
    (h : encdec_lsop_backwards_matches opc = false) :
    encdec_lsop_backwards_matches (Sail.BitVec.extractLsb w 6 0) = false := by
  rw [hopc]; exact h

/-- Skip one pure-guard clause of `encdec_backwards` whose guard evaluates to `false` under `h` (opcode). -/
local macro "skip_clause" h:ident : tactic =>
  `(tactic| (
    refine (ite_false_jp_run ?_).trans ?_
    · simp (config := { decide := true }) only [beq_extractLsb_sub_false $h, beq_bv32_sub_false $h,
        lsop_matches_false $h, Bool.and_false, Bool.false_and]))

/-- Skip one pure-guard clause whose guard evaluates to `false` under any non-opcode bit-field hypothesis `h`. -/
local macro "skip_clause_sub" h:ident : tactic =>
  `(tactic| (
    refine (ite_false_jp_run ?_).trans ?_
    · simp (config := { decide := true }) only [beq_extractLsb_sub_false $h, beq_bv32_sub_false $h,
        Bool.and_false, Bool.false_and]))

/-- Skip Clause 3 (`PAUSE` / `LPAD` / `UTYPE`) when `opc ∉ {0x0f, 0x17, 0x37}`. -/
local macro "skip_clause3" hopc:ident hrel:ident σ:ident : tactic =>
  `(tactic| (
    rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintpause_run $σ)]
    refine (ite_false_run (by simp (config := { decide := true }) only [beq_bv32_sub_false $hopc, Bool.and_false])).trans ?_
    refine (bind_jp_none ?_).trans ?_
    · rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicfilp_run $hrel)]
      refine (ite_false_run (by simp)).trans ?_
      refine (ite_false_run (by simp [$hopc:ident, encdec_uop_backwards_matches])).trans rfl))

/-- Skip Clause 32 (`FENCE`, after `repeat skip_clause` already skipped `FENCE_TSO`) when `opc ≠ 0x0f`. -/
local macro "skip_clause32" hopc:ident : tactic =>
  `(tactic| (
    refine (bind_jp_none ?_).trans ?_
    · refine (ite_false_run ?_).trans rfl
      simp (config := { decide := true }) only [beq_extractLsb_sub_false $hopc, Bool.and_false, Bool.false_and]))

/-- Skip Clause 33 (`ECALL` / `MRET` / `SRET` / `EBREAK` / `WFI` / `SFENCE_VMA`) when `opc ≠ 0x73`. -/
local macro "skip_clause33" hopc:ident : tactic =>
  `(tactic| (
    refine (bind_jp_none ?_).trans ?_
    · repeat (refine (ite_false_run ?_).trans ?_; · simp (config := { decide := true }) only [beq_bv32_sub_false $hopc, beq_extractLsb_sub_false $hopc, Bool.and_false, Bool.false_and])
      rfl))

/-- Skip Clause 368 (`SFENCE_W_INVAL` / `SFENCE_INVAL_IR` / `WRS`) when `opc ≠ 0x73`. -/
local macro "skip_clause368" hopc:ident σ:ident : tactic =>
  `(tactic| (
    rw [sailM_bind_run _ _ _ (currentlyEnabled_Svinval_run $σ)]
    refine (ite_false_run ?_).trans ?_
    · simp (config := { decide := true }) only [beq_bv32_sub_false $hopc, Bool.and_false]
    refine (bind_jp_none ?_).trans ?_
    · rw [sailM_bind_run _ _ _ (currentlyEnabled_Svinval_run $σ)]
      refine (ite_false_run ?_).trans ?_
      · simp (config := { decide := true }) only [beq_bv32_sub_false $hopc, Bool.and_false]
      refine (ite_false_run ?_).trans rfl
      simp (config := { decide := true }) only [beq_extractLsb_sub_false $hopc, Bool.and_false]))

/-- Finish a Sail decode body after `ite_true_jp_some` by stepping all register decodes and
extension checks (`currentlyEnabled`). -/
local macro "finish_decode_body" hrel:ident σ:ident : tactic =>
  `(tactic| (
    repeat (first
      | rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ $σ)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_M_run $hrel)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_Zmmul_run $hrel)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_Zba_run $hrel)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_Zbb_run $hrel)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_Zbs_run $hrel)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_Zbkb_run $σ)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicond_run $σ)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintntl_run $σ)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_F_run $hrel)]
      | rw [sailM_bind_run _ _ _ (currentlyEnabled_D_run $hrel)]
      | rw [sailM_bind_run _ _ _ (haveSingleFPU_run $hrel)]
      | rw [sailM_bind_run _ _ _ (haveDoubleFPU_run $hrel)])
    try rfl
    try (simp only [LeanRV64D.Functions.xlen]; rfl)))

/-- Opcode `0x03` (Sail: `LOAD`). -/
theorem decode32_opc_0x03 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x03) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x03#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeLoad] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have himm : BitVec.ofNat 12 (fld w.toNat 31 20) = Sail.BitVec.extractLsb w 31 20 := (extractLsb_eq_ofNat_fld w 31 20 (by omega)).symm
  split at hdec <;> (first | (simp at hdec; done) | (
    simp only [Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hf3' : Sail.BitVec.extractLsb w 14 12 = _ := extractLsb_f3_eq (by assumption)
    have h14 := extractLsb_sub_eq hf3' (bhi := 14) (blo := 14) (by omega) (by omega) (by omega)
    have h13 := extractLsb_sub_eq hf3' (bhi := 13) (blo := 12) (by omega) (by omega) (by omega)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, by first | exact .load_lb _ _ _ | exact .load_lh _ _ _ | exact .load_lw _ _ _ | exact .load_ld _ _ _ | exact .load_lbu _ _ _ | exact .load_lhu _ _ _ | exact .load_lwu _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'
    skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', h14, h13, encdec_reg_backwards_matches_eq, bool_bit_backwards_matches, width_enc_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    simp only [h14, h13, bool_bit_backwards, width_enc_backwards, valid_load_encdec, LeanRV64D.Functions.xlen_bytes]
    rfl))

private theorem rm_matches_false {w : BitVec 32} {rm : BitVec 3}
    (hrm : Sail.BitVec.extractLsb w 14 12 = rm)
    (h : encdec_rounding_mode_backwards_matches rm = false) :
    encdec_rounding_mode_backwards_matches (Sail.BitVec.extractLsb w 14 12) = false := by
  rw [hrm]; exact h

/-- Skip one pure-guard clause whose guard evaluates to `false` under reserved `rm` (`5#3` or `6#3`). -/
local macro "skip_clause_rm" hrm:ident : tactic =>
  `(tactic| (
    refine (ite_false_jp_run ?_).trans ?_
    · simp (config := { decide := true }) only [rm_matches_false $hrm, Bool.and_false, Bool.false_and]))

/-- Opcode `0x07` (Sail: `LOAD_FP`). -/
theorem decode32_opc_0x07 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x07) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x07#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeWidth] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have himm : BitVec.ofNat 12 (fld w.toNat 31 20) = Sail.BitVec.extractLsb w 31 20 := (extractLsb_eq_ofNat_fld w 31 20 (by omega)).symm
  split at hdec <;> (first | (simp at hdec; done) | (
    simp only [Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hf3' : Sail.BitVec.extractLsb w 14 12 = _ := extractLsb_f3_eq (by assumption)
    have h14 := extractLsb_sub_eq hf3' (bhi := 14) (blo := 14) (by omega) (by omega) (by omega)
    have h13 := extractLsb_sub_eq hf3' (bhi := 13) (blo := 12) (by omega) (by omega) (by omega)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, by first | exact .fload_w _ _ _ | exact .fload_d _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'
    skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    skip_clause32 hopc'
    skip_clause hopc'
    skip_clause33 hopc'
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', h14, h13, encdec_reg_backwards_matches_eq, encdec_freg_backwards_matches_eq, width_enc_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [h13]
    simp only [show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 2#3 = 2#2 from rfl,
      show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 3#3 = 3#2 from rfl,
      width_enc_backwards_2, width_enc_backwards_3, encdec_freg_backwards]
    first
    | (rw [sailM_bind_run _ _ _ (float_load_store_width_supported_4_run hrel)]; rfl)
    | (rw [sailM_bind_run _ _ _ (float_load_store_width_supported_8_run hrel)]; rfl)))

/-- Opcode `0x0f` (Sail: `PAUSE, FENCE_TSO, FENCE, FENCEI`). -/
theorem decode32_opc_0x0f (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x0f) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x0f#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc] at hdec
  split at hdec
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 0#3 := extractLsb_f3_eq (by assumption)
    refine ⟨trivial, ?_⟩
    by_cases hpause : w = 0x0100000F#32
    · subst hpause
      refine ⟨.PAUSE (), ?_, .fence_via_PAUSE⟩
      unfold ext_decode encdec_backwards
      skip_clause hopc'
      skip_clause hopc'
      rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintpause_run σ)]
      rfl
    · have hpause_f : (w == 0x0100000F#32) = false := beq_eq_false_iff_ne.mpr hpause
      by_cases htso : w = 0x8330000F#32
      · subst htso
        refine ⟨.FENCE_TSO (), ?_, .fence_via_FENCE_TSO⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'
        skip_clause hopc'
        rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintpause_run σ)]
        refine (ite_false_run (by simp [hpause_f])).trans ?_
        refine (bind_jp_none ?_).trans ?_
        · rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicfilp_run hrel)]
          refine (ite_false_run (by simp)).trans ?_
          refine (ite_false_run (by simp [hopc', encdec_uop_backwards_matches])).trans rfl
        repeat skip_clause hopc'
        rfl
      · have htso_f : (w == 0x8330000F#32) = false := beq_eq_false_iff_ne.mpr htso
        refine ⟨.FENCE (Sail.BitVec.extractLsb w 31 28, Sail.BitVec.extractLsb w 27 24,
            Sail.BitVec.extractLsb w 23 20, .Regidx (Sail.BitVec.extractLsb w 19 15),
            .Regidx (Sail.BitVec.extractLsb w 11 7)), ?_, .fence _ _ _ _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'
        skip_clause hopc'
        rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintpause_run σ)]
        refine (ite_false_run (by simp [hpause_f])).trans ?_
        refine (bind_jp_none ?_).trans ?_
        · rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicfilp_run hrel)]
          refine (ite_false_run (by simp)).trans ?_
          refine (ite_false_run (by simp [hopc', encdec_uop_backwards_matches])).trans rfl
        repeat skip_clause hopc'
        refine (ite_false_run (by simp [htso_f])).trans ?_
        refine bind_jp_some ?_
        refine (ite_true_run (by simp [hopc', hf3', encdec_reg_backwards_matches_eq])).trans ?_
        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rfl
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 1#3 := extractLsb_f3_eq (by assumption)
    refine ⟨trivial, .FENCEI (Sail.BitVec.extractLsb w 31 20,
        .Regidx (Sail.BitVec.extractLsb w 19 15),
        .Regidx (Sail.BitVec.extractLsb w 11 7)), ?_, .fencei _ _ _⟩
    have hpause_f : (w == 0x0100000F#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; exact absurd hf3' (by decide)
    have htso_f : (w == 0x8330000F#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; exact absurd hf3' (by decide)
    unfold ext_decode encdec_backwards
    skip_clause hopc'
    skip_clause hopc'
    rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintpause_run σ)]
    refine (ite_false_run (by simp [hpause_f])).trans ?_
    refine (bind_jp_none ?_).trans ?_
    · rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicfilp_run hrel)]
      refine (ite_false_run (by simp)).trans ?_
      refine (ite_false_run (by simp [hopc', encdec_uop_backwards_matches])).trans rfl
    repeat skip_clause hopc'
    refine (ite_false_run (by simp [htso_f])).trans ?_
    refine (bind_jp_none ?_).trans ?_
    · refine (ite_false_run (by simp [hf3'])).trans rfl
    skip_clause hopc'
    skip_clause33 hopc'
    repeat skip_clause hopc'
    skip_clause368 hopc' σ
    repeat (first | skip_clause hopc' | skip_clause_sub hf3')
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rfl
  · simp at hdec

set_option maxHeartbeats 800000 in
/-- Opcode `0x13` (Sail: `ITYPE, SHIFTIOP, RORI, ZBB_EXTOP, REV8, ORCB, CPOP, CLZ, CTZ, ZBS_IOP, BREV8`). -/
theorem decode32_opc_0x13 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x13) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x13#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have himm : BitVec.ofNat 12 (fld w.toNat 31 20) = Sail.BitVec.extractLsb w 31 20 := (extractLsb_eq_ofNat_fld w 31 20 (by omega)).symm
  have hsh6 : BitVec.ofNat 6 (fld w.toNat 25 20) = Sail.BitVec.extractLsb w 25 20 := (extractLsb_eq_ofNat_fld w 25 20 (by omega)).symm
  split at hdec
  · -- f3 = 0: ADDI
    injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 0#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, .opImm_addi _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq, encdec_iop_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ), hf3',
        sailM_bind_run _ _ _ (by rfl : (encdec_iop_backwards 0#3).run σ = .ok .ADDI σ),
        sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]; rfl
  · -- f3 = 2: SLTI
    injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 2#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, .opImm_slti _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq, encdec_iop_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ), hf3',
        sailM_bind_run _ _ _ (by rfl : (encdec_iop_backwards 2#3).run σ = .ok .SLTI σ),
        sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]; rfl
  · -- f3 = 3: SLTIU
    injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 3#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, .opImm_sltiu _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq, encdec_iop_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ), hf3',
        sailM_bind_run _ _ _ (by rfl : (encdec_iop_backwards 3#3).run σ = .ok .SLTIU σ),
        sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]; rfl
  · -- f3 = 4: XORI
    injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 4#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, .opImm_xori _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq, encdec_iop_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ), hf3',
        sailM_bind_run _ _ _ (by rfl : (encdec_iop_backwards 4#3).run σ = .ok .XORI σ),
        sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]; rfl
  · -- f3 = 6: ORI (note: ZICBOP prefetch hints share f3 = 6, rd = 0, rs2 ∈ {0,1,3})
    injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 6#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    by_cases hzic : (encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        (Sail.BitVec.extractLsb w 14 0 == 0b110000000010011#15)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hzic
      obtain ⟨hcb_m, h14_0⟩ := hzic
      have hrd0 : Sail.BitVec.extractLsb w 11 7 = BitVec.ofNat 5 0 := by
        have h := extractLsb_sub_eq h14_0 (bhi := 11) (blo := 7) (by omega) (by omega) (by omega)
        exact h.trans (by decide)
      have hcb_cases : ∃ cbop, (encdec_cbop_zicbop_backwards (Sail.BitVec.extractLsb w 24 20)).run σ = .ok cbop σ := by
        generalize Sail.BitVec.extractLsb w 24 20 = a at hcb_m ⊢
        unfold encdec_cbop_zicbop_backwards_matches at hcb_m
        split at hcb_m
        · exact ⟨.PREFETCH_I, rfl⟩
        · exact ⟨.PREFETCH_R, rfl⟩
        · exact ⟨.PREFETCH_W, rfl⟩
        · simp at hcb_m
      obtain ⟨cbop, hcb_run⟩ := hcb_cases
      have hzic_en : (currentlyEnabled .Ext_Zicbop).run σ = .ok true σ := by
        simp only [currentlyEnabled, hartSupports]; rfl
      rw [hrd0]
      refine ⟨trivial, _, ?_, .opImm_ori_via_ZICBOP cbop _ _ (Sail.BitVec.extractLsb w 31 25 +++ 0b00000#5)⟩
      unfold ext_decode encdec_backwards
      refine ite_true_jp_some (by simp [hcb_m, h14_0, encdec_reg_backwards_matches_eq]) ?_
      rw [sailM_bind_run _ _ _ hcb_run, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ),
          sailM_bind_run _ _ _ hzic_en]
      rfl
    · have hzic_f : (encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
          (Sail.BitVec.extractLsb w 14 0 == 0b110000000010011#15)) = false := Bool.eq_false_iff.mpr hzic
      refine ⟨trivial, _, ?_, .opImm_ori _ _ _⟩
      unfold ext_decode encdec_backwards
      refine (ite_false_jp_run ?_).trans ?_
      · simp only [encdec_reg_backwards_matches_eq, Bool.and_true, hzic_f]
      skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat skip_clause hopc'
      refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq, encdec_iop_backwards_matches]) ?_
      rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ), hf3',
          sailM_bind_run _ _ _ (by rfl : (encdec_iop_backwards 6#3).run σ = .ok .ORI σ),
          sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]; rfl
  · -- f3 = 7: ANDI
    injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 7#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, .opImm_andi _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq, encdec_iop_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ), hf3',
        sailM_bind_run _ _ _ (by rfl : (encdec_iop_backwards 7#3).run σ = .ok .ANDI σ),
        sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]; rfl
  · -- f3 = 1: SLLI, BCLRI, BSETI, BINVI, CLZ, CTZ, CPOP, SEXTB, SEXTH
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 1#3 := extractLsb_f3_eq (by assumption)
    split at hdec
    · -- f6 = 0x00: SLLI
      injection hdec with hui; subst hui
      have hf6' := extractLsb_fld_eq (hi := 31) (lo := 26) (by omega) (by assumption)
      rw [hrd, hrs1, hsh6]
      refine ⟨trivial, _, ?_, .shiftImm_slli _ _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' |
        (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
      refine ite_true_jp_some (by simp [hopc', hf3', hf6', encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · -- f6 = 0x12: BCLRI
      injection hdec with hui; subst hui
      have hf6' := extractLsb_fld_eq (hi := 31) (lo := 26) (by omega) (by assumption)
      rw [hrd, hrs1, hsh6]
      refine ⟨trivial, _, ?_, .shiftImm_bclri _ _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' |
        (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
      skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6')
      refine ite_true_jp_some (by simp [hopc', hf3', hf6', encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · -- f6 = 0x0A: BSETI
      injection hdec with hui; subst hui
      have hf6' := extractLsb_fld_eq (hi := 31) (lo := 26) (by omega) (by assumption)
      rw [hrd, hrs1, hsh6]
      refine ⟨trivial, _, ?_, .shiftImm_bseti _ _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' |
        (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
      skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6')
      refine ite_true_jp_some (by simp [hopc', hf3', hf6', encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · -- f6 = 0x1A: BINVI
      injection hdec with hui; subst hui
      have hf6' := extractLsb_fld_eq (hi := 31) (lo := 26) (by omega) (by assumption)
      rw [hrd, hrs1, hsh6]
      refine ⟨trivial, _, ?_, .shiftImm_binvi _ _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' |
        (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
      skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6')
      refine ite_true_jp_some (by simp [hopc', hf3', hf6', encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · -- f6 = 0x18: CLZ, CTZ, CPOP, SEXTB, SEXTH
      have hf6' := extractLsb_fld_eq (hi := 31) (lo := 26) (by omega) (by assumption)
      split at hdec <;> (first | (simp at hdec; done) | (
        injection hdec with hui; subst hui
        have hlo6' := extractLsb_fld_eq (hi := 25) (lo := 20) (by omega) (by assumption)
        have himm12 : Sail.BitVec.extractLsb w 31 20 =
            BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 26 +++ Sail.BitVec.extractLsb w 25 20) := by
          simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
        rw [hf6', hlo6'] at himm12
        rw [hrd, hrs1]
        refine ⟨trivial, _, ?_, by
          first | exact .unary_clz _ _ | exact .unary_ctz _ _ | exact .unary_cpop _ _
                | exact .unary_sextb _ _ | exact .unary_sexth _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
        repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' |
          (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' | skip_clause_sub himm12)
        refine ite_true_jp_some (by simp [hopc', hf3', himm12, encdec_reg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ))
    · simp at hdec
  · -- f3 = 5: ORCB, REV8, BREV8, SRLI, SRAI, RORI, BEXTI
    have hf3_lt : fld w.toNat 14 12 < 8 := Nat.mod_lt _ (by decide)
    have hf3_eq5 : fld w.toNat 14 12 = 5 := by
      have : ∀ n < 8, n ≠ 0 → n ≠ 2 → n ≠ 3 → n ≠ 4 → n ≠ 6 → n ≠ 7 → n ≠ 1 → n = 5 := by omega
      exact this _ hf3_lt (by intro h; simp_all) (by intro h; simp_all) (by intro h; simp_all)
        (by intro h; simp_all) (by intro h; simp_all) (by intro h; simp_all) (by intro h; simp_all)
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 5#3 := extractLsb_f3_eq hf3_eq5
    split at hdec
    · -- 0x287: ORCB
      injection hdec with hui; subst hui
      have himm12 := extractLsb_fld_eq (hi := 31) (lo := 20) (by omega) (by assumption)
      have hf6' := extractLsb_sub_eq himm12 (bhi := 31) (blo := 26) (by omega) (by omega) (by omega)
      rw [hrd, hrs1]
      refine ⟨trivial, _, ?_, .unary_orcb _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' | skip_clause_sub himm12 |
        (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
      skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' | skip_clause_sub himm12)
      refine ite_true_jp_some (by simp [hopc', hf3', himm12, encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · -- 0x6B8: REV8
      injection hdec with hui; subst hui
      have himm12 := extractLsb_fld_eq (hi := 31) (lo := 20) (by omega) (by assumption)
      have hf6' := extractLsb_sub_eq himm12 (bhi := 31) (blo := 26) (by omega) (by omega) (by omega)
      rw [hrd, hrs1]
      refine ⟨trivial, _, ?_, .unary_rev8 _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' | skip_clause_sub himm12 |
        (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
      skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' | skip_clause_sub himm12)
      refine ite_true_jp_some (by simp [hopc', hf3', himm12, encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · -- 0x687: BREV8
      injection hdec with hui; subst hui
      have himm12 := extractLsb_fld_eq (hi := 31) (lo := 20) (by omega) (by assumption)
      have hf6' := extractLsb_sub_eq himm12 (bhi := 31) (blo := 26) (by omega) (by omega) (by omega)
      rw [hrd, hrs1]
      refine ⟨trivial, _, ?_, .unary_brev8 _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' | skip_clause_sub himm12 |
        (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
      skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' | skip_clause_sub himm12)
      refine ite_true_jp_some (by simp [hopc', hf3', himm12, encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · -- SRLI, SRAI, RORI, BEXTI
      split at hdec <;> (first | (simp at hdec; done) | (
        injection hdec with hui; subst hui
        have hf6' := extractLsb_fld_eq (hi := 31) (lo := 26) (by omega) (by assumption)
        rw [hrd, hrs1, hsh6]
        refine ⟨trivial, _, ?_, by
          first | exact .shiftImm_srli _ _ _ | exact .shiftImm_srai _ _ _
                | exact .shiftImm_rori _ _ _ | exact .shiftImm_bexti _ _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause_sub hf3'; skip_clause hopc'; skip_clause3 hopc' hrel σ
        repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6' |
          (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_iop_backwards_matches]))
        try (
          skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
          repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6'))
        refine ite_true_jp_some (by simp [hopc', hf3', hf6', encdec_reg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ))

/-- Opcode `0x17` (Sail: `UTYPE`). -/
theorem decode32_opc_0x17 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x17) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x17#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, Option.some.injEq] at hdec
  subst hdec
  rw [reg_fld_eq w 11 7 rfl (by omega), ← extractLsb_eq_ofNat_fld w 31 12 (by omega)]
  refine ⟨trivial, _, ?_, .auipc _ _⟩
  unfold ext_decode encdec_backwards
  skip_clause hopc'; skip_clause hopc'
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintpause_run σ)]
  refine (ite_false_run (by simp (config := { decide := true }) only [beq_bv32_sub_false hopc', Bool.and_false])).trans ?_
  refine bind_jp_some ?_
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicfilp_run hrel)]
  refine (ite_false_run (by simp)).trans ?_
  refine (ite_true_run (by simp [hopc', encdec_reg_backwards_matches_eq, encdec_uop_backwards_matches])).trans ?_
  rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
  rw [hopc', sailM_bind_run _ _ _ (encdec_uop_backwards_auipc σ)]
  rfl

/-- Opcode `0x1b` (Sail: `ADDIW, SHIFTIWOP, SLLIUW, RORIW, CPOPW, CLZW, CTZW`). -/
theorem decode32_opc_0x1b (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x1b) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x1b#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have himm : BitVec.ofNat 12 (fld w.toNat 31 20) = Sail.BitVec.extractLsb w 31 20 := (extractLsb_eq_ofNat_fld w 31 20 (by omega)).symm
  have hsh5 : BitVec.ofNat 5 (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := (extractLsb_eq_ofNat_fld w 24 20 (by omega)).symm
  have hsh6 : BitVec.ofNat 6 (fld w.toNat 25 20) = Sail.BitVec.extractLsb w 25 20 := (extractLsb_eq_ofNat_fld w 25 20 (by omega)).symm
  split at hdec
  · -- f3 = 0: ADDIW
    injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 0#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    refine ⟨trivial, _, ?_, .opImm_addiw _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq]) ?_
    finish_decode_body hrel σ
  · -- f3 = 1: SLLIW, SLLIUW, CLZW, CTZW, CPOPW
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 1#3 := extractLsb_f3_eq (by assumption)
    split at hdec
    · rename_i hf7; simp only [beq_iff_eq] at hf7
      have hf7' := extractLsb_fld_eq (hi := 31) (lo := 25) (by omega) hf7
      injection hdec with hui; subst hui
      rw [hrd, hrs1, hsh5]
      refine ⟨trivial, _, ?_, .shiftImmW_slliw _ _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3')
      refine ite_true_jp_some (by simp [hopc', hf3', hf7', encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ
    · split at hdec
      · rename_i hf6; simp only [beq_iff_eq] at hf6
        have hf6' := extractLsb_fld_eq (hi := 31) (lo := 26) (by omega) hf6
        injection hdec with hui; subst hui
        rw [hrd, hrs1, hsh6]
        refine ⟨trivial, _, ?_, .shiftImm_slliuw _ _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
        repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6')
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf6')
        refine ite_true_jp_some (by simp [hopc', hf3', hf6', encdec_reg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ
      · split at hdec
        · rename_i hf7; simp only [beq_iff_eq] at hf7
          have hf7' := extractLsb_fld_eq (hi := 31) (lo := 25) (by omega) hf7
          split at hdec <;> (first | (simp at hdec; done) | (
            injection hdec with hui; subst hui
            have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) (by assumption)
            have himm12 : Sail.BitVec.extractLsb w 31 20 =
                BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 25 +++ Sail.BitVec.extractLsb w 24 20) := by
              simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
            rw [hf7', hrs2'] at himm12
            have hf6' := extractLsb_sub_eq hf7' (bhi := 31) (blo := 26) (by omega) (by omega) (by omega)
            rw [hrd, hrs1]
            refine ⟨trivial, _, ?_, by first | exact .unary_clzw _ _ | exact .unary_ctzw _ _ | exact .unary_cpopw _ _⟩
            unfold ext_decode encdec_backwards
            skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
            repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7')
            skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
            repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7' | skip_clause_sub hf6' | skip_clause_sub himm12)
            refine ite_true_jp_some (by simp [hopc', hf3', himm12, encdec_reg_backwards_matches_eq]) ?_
            finish_decode_body hrel σ))
        · simp at hdec
  · -- f3 = 5: SRLIW, SRAIW, RORIW
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 5#3 := extractLsb_f3_eq (by assumption)
    split at hdec <;> (first | (simp at hdec; done) | (
      injection hdec with hui; subst hui
      have hf7' := extractLsb_fld_eq (hi := 31) (lo := 25) (by omega) (by assumption)
      rw [hrd, hrs1, hsh5]
      refine ⟨trivial, _, ?_, by first | exact .shiftImmW_srliw _ _ _ | exact .shiftImmW_sraiw _ _ _ | exact .shiftImmW_roriw _ _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7')
      try (skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'; repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7'))
      refine ite_true_jp_some (by simp [hopc', hf3', hf7', encdec_reg_backwards_matches_eq]) ?_
      finish_decode_body hrel σ))
  · simp at hdec

/-- Opcode `0x23` (Sail: `STORE`). -/
theorem decode32_opc_0x23 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x23) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x23#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeStore] at hdec
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
  split at hdec <;> (first | (simp at hdec; done) | (
    simp only [Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hf3' : Sail.BitVec.extractLsb w 14 12 = _ := extractLsb_f3_eq (by assumption)
    have h14 := extractLsb_sub_eq hf3' (bhi := 14) (blo := 14) (by omega) (by omega) (by omega)
    have h13 := extractLsb_sub_eq hf3' (bhi := 13) (blo := 12) (by omega) (by omega) (by omega)
    rw [hrs1, hrs2, ← immS_eq w]
    refine ⟨trivial, _, ?_, by first | exact .store_sb _ _ _ | exact .store_sh _ _ _ | exact .store_sw _ _ _ | exact .store_sd _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'
    skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', h14, h13, encdec_reg_backwards_matches_eq, width_enc_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    simp only [h13, width_enc_backwards, LeanRV64D.Functions.xlen_bytes]
    rfl))

/-- Opcode `0x27` (Sail: `STORE_FP`). -/
theorem decode32_opc_0x27 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x27) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x27#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeWidth] at hdec
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
  split at hdec <;> (first | (simp at hdec; done) | (
    simp only [Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hf3' : Sail.BitVec.extractLsb w 14 12 = _ := extractLsb_f3_eq (by assumption)
    have h14 := extractLsb_sub_eq hf3' (bhi := 14) (blo := 14) (by omega) (by omega) (by omega)
    have h13 := extractLsb_sub_eq hf3' (bhi := 13) (blo := 12) (by omega) (by omega) (by omega)
    rw [hrs1, hrs2, ← immS_eq w]
    refine ⟨trivial, _, ?_, by first | exact .fstore_w _ _ _ | exact .fstore_d _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'
    skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    skip_clause32 hopc'
    skip_clause hopc'
    skip_clause33 hopc'
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', h14, h13, encdec_reg_backwards_matches_eq, encdec_freg_backwards_matches_eq, width_enc_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [h13]
    simp only [show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 2#3 = 2#2 from rfl,
      show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 3#3 = 3#2 from rfl,
      width_enc_backwards_2, width_enc_backwards_3, encdec_freg_backwards]
    first
    | (rw [sailM_bind_run _ _ _ (float_load_store_width_supported_4_run hrel)]; rfl)
    | (rw [sailM_bind_run _ _ _ (float_load_store_width_supported_8_run hrel)]; rfl)))

/-- Opcode `0x2f` (Sail: `AMO, LOADRES, STORECON`). -/
theorem decode32_opc_0x2f (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x2f) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x2f#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeWidth] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
  split at hdec <;> (first | (simp at hdec; done) | (
    simp only [bind, Option.bind] at hdec
    have hf3' : Sail.BitVec.extractLsb w 14 12 = _ := extractLsb_f3_eq (by assumption)
    have h14 := extractLsb_sub_eq hf3' (bhi := 14) (blo := 14) (by omega) (by omega) (by omega)
    have h13 := extractLsb_sub_eq hf3' (bhi := 13) (blo := 12) (by omega) (by omega) (by omega)
    split at hdec
    · -- LOADRES (f5 = 0x02)
      have hf5' : Sail.BitVec.extractLsb w 31 27 = 0x02#5 := by
        rw [extractLsb_eq_ofNat_fld w 31 27 (by omega), show fld w.toNat 31 27 = 2 from by assumption]
      split at hdec
      · rename_i hrs2z
        simp only [beq_iff_eq] at hrs2z
        have hrs2' : Sail.BitVec.extractLsb w 24 20 = 0#5 := by
          rw [extractLsb_eq_ofNat_fld w 24 20 (by omega), hrs2z]
        injection hdec with hui; subst hui
        rw [hrd, hrs1]
        refine ⟨trivial, _, ?_, by first | exact .lr_w _ _ (bool_bit_backwards (Sail.BitVec.extractLsb w 26 26)) (bool_bit_backwards (Sail.BitVec.extractLsb w 25 25)) | exact .lr_d _ _ (bool_bit_backwards (Sail.BitVec.extractLsb w 26 26)) (bool_bit_backwards (Sail.BitVec.extractLsb w 25 25))⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'
        skip_clause3 hopc' hrel σ
        repeat skip_clause hopc'
        skip_clause32 hopc'
        skip_clause hopc'
        skip_clause33 hopc'
        -- Clause 34 (AMO): encdec_amoop_backwards_matches (0x02#5) = false
        refine (ite_false_jp_run (by simp [hf5', encdec_amoop_backwards_matches])).trans ?_
        -- Clause 35 (LOADRES)
        refine ite_true_jp_some (by simp [hopc', hf5', hrs2', h14, h13, encdec_reg_backwards_matches_eq, bool_bit_backwards_matches_eq, width_enc_backwards_matches]) ?_
        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_bind_run _ _ _ (currentlyEnabled_Zalrsc_run hrel)]
        simp only [h13, show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 2#3 = 2#2 from rfl,
          show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 3#3 = 3#2 from rfl,
          width_enc_backwards_2, width_enc_backwards_3]
        rfl
      · simp at hdec
    · -- STORECON (f5 = 0x03)
      have hf5' : Sail.BitVec.extractLsb w 31 27 = 0x03#5 := by
        rw [extractLsb_eq_ofNat_fld w 31 27 (by omega), show fld w.toNat 31 27 = 3 from by assumption]
      injection hdec with hui; subst hui
      rw [hrd, hrs1, hrs2]
      refine ⟨trivial, _, ?_, by first | exact .sc_w _ _ _ (bool_bit_backwards (Sail.BitVec.extractLsb w 26 26)) (bool_bit_backwards (Sail.BitVec.extractLsb w 25 25)) | exact .sc_d _ _ _ (bool_bit_backwards (Sail.BitVec.extractLsb w 26 26)) (bool_bit_backwards (Sail.BitVec.extractLsb w 25 25))⟩
      unfold ext_decode encdec_backwards
      skip_clause hopc'; skip_clause hopc'
      skip_clause3 hopc' hrel σ
      repeat skip_clause hopc'
      skip_clause32 hopc'
      skip_clause hopc'
      skip_clause33 hopc'
      refine (ite_false_jp_run (by simp [hf5', encdec_amoop_backwards_matches])).trans ?_
      skip_clause_sub hf5'
      -- Clause 36 (STORECON)
      refine ite_true_jp_some (by simp [hopc', hf5', h14, h13, encdec_reg_backwards_matches_eq, bool_bit_backwards_matches_eq, width_enc_backwards_matches]) ?_
      rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
      rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
      rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
      rw [sailM_bind_run _ _ _ (currentlyEnabled_Zalrsc_run hrel)]
      simp only [h13, show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 2#3 = 2#2 from rfl,
        show BitVec.extractLsb' (12 - 12) (13 - 12 + 1) 3#3 = 3#2 from rfl,
        width_enc_backwards_2, width_enc_backwards_3]
      rfl
    · -- AMO
      simp only [decodeAmo] at hdec
      split at hdec <;> (first | (simp at hdec; done) | (
        simp only [Option.map_some, Option.some.injEq] at hdec
        subst hdec
        have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
        rw [hrd, hrs1, hrs2]
        let aq := bool_bit_backwards (Sail.BitVec.extractLsb w 26 26)
        let rl := bool_bit_backwards (Sail.BitVec.extractLsb w 25 25)
        refine ⟨trivial, _, ?_, by
          first
          | exact .amo_swap_w _ _ _ aq rl | exact .amo_swap_d _ _ _ aq rl
          | exact .amo_add_w _ _ _ aq rl | exact .amo_add_d _ _ _ aq rl
          | exact .amo_xor_w _ _ _ aq rl | exact .amo_xor_d _ _ _ aq rl
          | exact .amo_and_w _ _ _ aq rl | exact .amo_and_d _ _ _ aq rl
          | exact .amo_or_w _ _ _ aq rl | exact .amo_or_d _ _ _ aq rl
          | exact .amo_min_w _ _ _ aq rl | exact .amo_min_d _ _ _ aq rl
          | exact .amo_max_w _ _ _ aq rl | exact .amo_max_d _ _ _ aq rl
          | exact .amo_minu_w _ _ _ aq rl | exact .amo_minu_d _ _ _ aq rl
          | exact .amo_maxu_w _ _ _ aq rl | exact .amo_maxu_d _ _ _ aq rl⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'
        skip_clause3 hopc' hrel σ
        repeat skip_clause hopc'
        skip_clause32 hopc'
        skip_clause hopc'
        skip_clause33 hopc'
        -- Clause 34 (AMO)
        refine ite_true_jp_some (by simp [hopc', hf5', hf3', encdec_amoop_backwards_matches, bool_bit_backwards_matches_eq, encdec_reg_backwards_matches_eq, width_enc_wide_backwards_matches]) ?_
        rw [hf5', hf3']
        rw [sailM_bind_run _ _ _ (by rfl : (encdec_amoop_backwards _).run σ = .ok _ σ)]
        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_bind_run _ _ _ (by rfl : (width_enc_wide_backwards _).run σ = .ok _ σ)]
        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_bind_run _ _ _ (amo_encoding_valid_run hrel (by decide) (by decide) _ _)]
        rfl))))

private theorem decodeOp_cases {f7 f3 : Nat} {op : ROp} (h : decodeOp f7 f3 = some op) :
    (f7 = 0x00 ∧ f3 = 0 ∧ op = .add) ∨ (f7 = 0x20 ∧ f3 = 0 ∧ op = .sub) ∨
    (f7 = 0x00 ∧ f3 = 1 ∧ op = .sll) ∨ (f7 = 0x00 ∧ f3 = 2 ∧ op = .slt) ∨
    (f7 = 0x00 ∧ f3 = 3 ∧ op = .sltu) ∨ (f7 = 0x00 ∧ f3 = 4 ∧ op = .xor) ∨
    (f7 = 0x00 ∧ f3 = 5 ∧ op = .srl) ∨ (f7 = 0x20 ∧ f3 = 5 ∧ op = .sra) ∨
    (f7 = 0x00 ∧ f3 = 6 ∧ op = .or) ∨ (f7 = 0x00 ∧ f3 = 7 ∧ op = .and) ∨
    (f7 = 0x01 ∧ f3 = 0 ∧ op = .mul) ∨ (f7 = 0x01 ∧ f3 = 1 ∧ op = .mulh) ∨
    (f7 = 0x01 ∧ f3 = 2 ∧ op = .mulhsu) ∨ (f7 = 0x01 ∧ f3 = 3 ∧ op = .mulhu) ∨
    (f7 = 0x01 ∧ f3 = 4 ∧ op = .div) ∨ (f7 = 0x01 ∧ f3 = 5 ∧ op = .divu) ∨
    (f7 = 0x01 ∧ f3 = 6 ∧ op = .rem) ∨ (f7 = 0x01 ∧ f3 = 7 ∧ op = .remu) ∨
    (f7 = 0x10 ∧ f3 = 2 ∧ op = .sh1add) ∨ (f7 = 0x10 ∧ f3 = 4 ∧ op = .sh2add) ∨
    (f7 = 0x10 ∧ f3 = 6 ∧ op = .sh3add) ∨ (f7 = 0x20 ∧ f3 = 7 ∧ op = .andn) ∨
    (f7 = 0x20 ∧ f3 = 6 ∧ op = .orn) ∨ (f7 = 0x20 ∧ f3 = 4 ∧ op = .xnor) ∨
    (f7 = 0x05 ∧ f3 = 6 ∧ op = .max) ∨ (f7 = 0x05 ∧ f3 = 7 ∧ op = .maxu) ∨
    (f7 = 0x05 ∧ f3 = 4 ∧ op = .min) ∨ (f7 = 0x05 ∧ f3 = 5 ∧ op = .minu) ∨
    (f7 = 0x30 ∧ f3 = 1 ∧ op = .rol) ∨ (f7 = 0x30 ∧ f3 = 5 ∧ op = .ror) ∨
    (f7 = 0x24 ∧ f3 = 1 ∧ op = .bclr) ∨ (f7 = 0x24 ∧ f3 = 5 ∧ op = .bext) ∨
    (f7 = 0x34 ∧ f3 = 1 ∧ op = .binv) ∨ (f7 = 0x14 ∧ f3 = 1 ∧ op = .bset) ∨
    (f7 = 0x04 ∧ f3 = 4 ∧ op = .pack) ∨ (f7 = 0x04 ∧ f3 = 7 ∧ op = .packh) ∨
    (f7 = 0x07 ∧ f3 = 5 ∧ op = .czeroeqz) ∨ (f7 = 0x07 ∧ f3 = 7 ∧ op = .czeronez) := by
  match f7, f3, h with
  | 0x00, 0, rfl => simp | 0x20, 0, rfl => simp | 0x00, 1, rfl => simp | 0x00, 2, rfl => simp
  | 0x00, 3, rfl => simp | 0x00, 4, rfl => simp | 0x00, 5, rfl => simp | 0x20, 5, rfl => simp
  | 0x00, 6, rfl => simp | 0x00, 7, rfl => simp | 0x01, 0, rfl => simp | 0x01, 1, rfl => simp
  | 0x01, 2, rfl => simp | 0x01, 3, rfl => simp | 0x01, 4, rfl => simp | 0x01, 5, rfl => simp
  | 0x01, 6, rfl => simp | 0x01, 7, rfl => simp | 0x10, 2, rfl => simp | 0x10, 4, rfl => simp
  | 0x10, 6, rfl => simp | 0x20, 7, rfl => simp | 0x20, 6, rfl => simp | 0x20, 4, rfl => simp
  | 0x05, 6, rfl => simp | 0x05, 7, rfl => simp | 0x05, 4, rfl => simp | 0x05, 5, rfl => simp
  | 0x30, 1, rfl => simp | 0x30, 5, rfl => simp | 0x24, 1, rfl => simp | 0x24, 5, rfl => simp
  | 0x34, 1, rfl => simp | 0x14, 1, rfl => simp | 0x04, 4, rfl => simp | 0x04, 7, rfl => simp
  | 0x07, 5, rfl => simp | 0x07, 7, rfl => simp

set_option maxHeartbeats 1600000 in
/-- Opcode `0x33` (Sail: `NTL, RTYPE, MUL, DIV, REM, ZBA_RTYPE, ZBB_RTYPE, ZBS_RTYPE, ZBKB_RTYPE, ZICOND_RTYPE`). -/
theorem decode32_opc_0x33 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x33) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x33#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc] at hdec
  cases hop : decodeOp (fld w.toNat 31 25) (fld w.toNat 14 12) with
  | none => simp [hop] at hdec
  | some op =>
    simp only [hop, Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
    have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
    have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
    rw [hrd, hrs1, hrs2]
    rcases decodeOp_cases hop with
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩
    · -- (0x00, 0) = add (special case: NTL at Clause 2 when rd = 0, rs1 = 0, rs2 ∈ {2,3,4,5})
      have hf7' := extractLsb_fld_eq (hi := 31) (lo := 25) (by omega) hf7
      have hf3' := extractLsb_f3_eq hf3
      by_cases hntl : (encdec_ntl_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
          (Sail.BitVec.extractLsb w 19 0 == 0x00033#20)) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hntl
        obtain ⟨hntlm, hlo20⟩ := hntl
        have hrd0 : Sail.BitVec.extractLsb w 11 7 = 0#5 :=
          extractLsb_sub_eq hlo20 (bhi := 11) (blo := 7) (by omega) (by omega) (by omega)
        have hrs10 : Sail.BitVec.extractLsb w 19 15 = 0#5 :=
          extractLsb_sub_eq hlo20 (bhi := 19) (blo := 15) (by omega) (by omega) (by omega)
        have hrs2_cases : Sail.BitVec.extractLsb w 24 20 = 2#5 ∨ Sail.BitVec.extractLsb w 24 20 = 3#5 ∨
            Sail.BitVec.extractLsb w 24 20 = 4#5 ∨ Sail.BitVec.extractLsb w 24 20 = 5#5 := by
          revert hntlm; generalize Sail.BitVec.extractLsb w 24 20 = r
          intro h; unfold encdec_ntl_backwards_matches at h; split at h <;> simp_all
        rw [hrd0, hrs10]
        rcases hrs2_cases with h2 | h2 | h2 | h2 <;> (
          rw [h2]
          refine ⟨trivial, _, ?_, by
            first | exact .op_add_via_NTL_NTL_P1 | exact .op_add_via_NTL_NTL_PALL
                  | exact .op_add_via_NTL_NTL_S1 | exact .op_add_via_NTL_NTL_ALL⟩
          unfold ext_decode encdec_backwards
          skip_clause hopc'
          refine ite_true_jp_some (by simp [hf7', hlo20, h2, encdec_ntl_backwards_matches]) ?_
          rw [h2, sailM_bind_run _ _ _ (by rfl : (encdec_ntl_backwards _).run σ = .ok _ σ)]
          rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintntl_run σ)]
          rfl)
      · have hntl_f : (encdec_ntl_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
            (Sail.BitVec.extractLsb w 19 0 == 0x00033#20)) = false := Bool.eq_false_iff.mpr hntl
        refine ⟨trivial, _, ?_, .op_add _ _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'
        refine (ite_false_jp_run ?_).trans ?_
        · simp only [hf7', beq_self_eq_true, Bool.true_and, hntl_f]
        skip_clause3 hopc' hrel σ
        repeat skip_clause hopc'
        refine ite_true_jp_some (by simp [hopc', hf3', hf7', encdec_reg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ
    all_goals (
      have hf7' := extractLsb_fld_eq (hi := 31) (lo := 25) (by omega) hf7
      have hf3' := extractLsb_f3_eq hf3
      have hf3_hi := extractLsb_sub_eq hf3' (bhi := 14) (blo := 13) (by omega) (by omega) (by omega)
      have hf3_lo := extractLsb_sub_eq hf3' (bhi := 12) (blo := 12) (by omega) (by omega) (by omega)
      refine ⟨trivial, _, ?_, by
        first
        | exact .op_sub _ _ _ | exact .op_sll _ _ _ | exact .op_slt _ _ _ | exact .op_sltu _ _ _
        | exact .op_xor _ _ _ | exact .op_srl _ _ _ | exact .op_sra _ _ _ | exact .op_or _ _ _ | exact .op_and _ _ _
        | exact .op_mul _ _ _ | exact .op_mulh _ _ _ | exact .op_mulhsu _ _ _ | exact .op_mulhu _ _ _
        | exact .op_div _ _ _ | exact .op_divu _ _ _ | exact .op_rem _ _ _ | exact .op_remu _ _ _
        | exact .op_sh1add _ _ _ | exact .op_sh2add _ _ _ | exact .op_sh3add _ _ _
        | exact .op_andn _ _ _ | exact .op_orn _ _ _ | exact .op_xnor _ _ _
        | exact .op_max _ _ _ | exact .op_maxu _ _ _ | exact .op_min _ _ _ | exact .op_minu _ _ _
        | exact .op_rol _ _ _ | exact .op_ror _ _ _
        | exact .op_bclr _ _ _ | exact .op_bext _ _ _ | exact .op_binv _ _ _ | exact .op_bset _ _ _
        | exact .op_pack _ _ _ | exact .op_packh _ _ _
        | exact .op_czeroeqz _ _ _ | exact .op_czeronez _ _ _⟩
      unfold ext_decode encdec_backwards
      skip_clause hopc'
      first | skip_clause_sub hf3' | skip_clause_sub hf7'
      skip_clause3 hopc' hrel σ
      repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7')
      try (
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first
          | skip_clause hopc'
          | skip_clause_sub hf3'
          | skip_clause_sub hf3_hi
          | skip_clause_sub hf7'
          | (refine (ite_false_jp_run ?_).trans ?_; · simp [hf3', encdec_mul_op_backwards_matches])))
      try (
        -- Clause 62 (ZEXTH for RV32, xlen == 32 is false) for pack (f7 = 0x04, f3 = 4)
        refine (ite_either_jp_none ?_).trans ?_
        · repeat rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
          rw [sailM_bind_run _ _ _ (currentlyEnabled_Zbb_run hrel)]
          simp only [LeanRV64D.Functions.xlen]; rfl
        repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7'))
      try (skip_clause368 hopc' σ; repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7'))
      refine ite_true_jp_some (by simp [hopc', hf3', hf7', hf3_hi, hf3_lo, encdec_reg_backwards_matches_eq, bool_bit_backwards_matches_eq, encdec_mul_op_backwards_matches, encdec_zicondop_backwards_matches]) ?_
      try rw [hf3_lo]
      try rw [hf3_hi]
      repeat rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
      try (rw [hf3', sailM_bind_run _ _ _ (by rfl : (encdec_mul_op_backwards _).run σ = .ok _ σ)])
      try (rw [hf3', sailM_bind_run _ _ _ (by rfl : (encdec_zicondop_backwards _).run σ = .ok _ σ)])
      finish_decode_body hrel σ)

/-- Opcode `0x37` (Sail: `UTYPE`). -/
theorem decode32_opc_0x37 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x37) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x37#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, Option.some.injEq] at hdec
  subst hdec
  rw [reg_fld_eq w 11 7 rfl (by omega), ← extractLsb_eq_ofNat_fld w 31 12 (by omega)]
  refine ⟨trivial, _, ?_, .lui _ _⟩
  unfold ext_decode encdec_backwards
  skip_clause hopc'; skip_clause hopc'
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintpause_run σ)]
  refine (ite_false_run (by simp (config := { decide := true }) only [beq_bv32_sub_false hopc', Bool.and_false])).trans ?_
  refine bind_jp_some ?_
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicfilp_run hrel)]
  refine (ite_false_run (by simp)).trans ?_
  refine (ite_true_run (by simp [hopc', encdec_reg_backwards_matches_eq, encdec_uop_backwards_matches])).trans ?_
  rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
  rw [hopc', sailM_bind_run _ _ _ (encdec_uop_backwards_lui σ)]
  rfl

private theorem decodeOp32_cases {f7 f3 : Nat} {op : ROp} (h : decodeOp32 f7 f3 = some op) :
    (f7 = 0x00 ∧ f3 = 0 ∧ op = .addw) ∨ (f7 = 0x20 ∧ f3 = 0 ∧ op = .subw) ∨
    (f7 = 0x00 ∧ f3 = 1 ∧ op = .sllw) ∨ (f7 = 0x00 ∧ f3 = 5 ∧ op = .srlw) ∨
    (f7 = 0x20 ∧ f3 = 5 ∧ op = .sraw) ∨ (f7 = 0x01 ∧ f3 = 0 ∧ op = .mulw) ∨
    (f7 = 0x01 ∧ f3 = 4 ∧ op = .divw) ∨ (f7 = 0x01 ∧ f3 = 5 ∧ op = .divuw) ∨
    (f7 = 0x01 ∧ f3 = 6 ∧ op = .remw) ∨ (f7 = 0x01 ∧ f3 = 7 ∧ op = .remuw) ∨
    (f7 = 0x04 ∧ f3 = 0 ∧ op = .adduw) ∨ (f7 = 0x10 ∧ f3 = 2 ∧ op = .sh1adduw) ∨
    (f7 = 0x10 ∧ f3 = 4 ∧ op = .sh2adduw) ∨ (f7 = 0x10 ∧ f3 = 6 ∧ op = .sh3adduw) ∨
    (f7 = 0x30 ∧ f3 = 1 ∧ op = .rolw) ∨ (f7 = 0x30 ∧ f3 = 5 ∧ op = .rorw) ∨
    (f7 = 0x04 ∧ f3 = 4 ∧ op = .packw) := by
  match f7, f3, h with
  | 0x00, 0, rfl => simp | 0x20, 0, rfl => simp | 0x00, 1, rfl => simp | 0x00, 5, rfl => simp
  | 0x20, 5, rfl => simp | 0x01, 0, rfl => simp | 0x01, 4, rfl => simp | 0x01, 5, rfl => simp
  | 0x01, 6, rfl => simp | 0x01, 7, rfl => simp | 0x04, 0, rfl => simp | 0x10, 2, rfl => simp
  | 0x10, 4, rfl => simp | 0x10, 6, rfl => simp | 0x30, 1, rfl => simp | 0x30, 5, rfl => simp
  | 0x04, 4, rfl => simp

set_option maxHeartbeats 800000 in
/-- Opcode `0x3b` (Sail: `RTYPEW, MULW, DIVW, REMW, ZBA_RTYPEUW, ZBB_RTYPEW, ZBB_EXTOP, ZBKB_PACKW`). -/
theorem decode32_opc_0x3b (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x3b) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x3b#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc] at hdec
  cases hop : decodeOp32 (fld w.toNat 31 25) (fld w.toNat 14 12) with
  | none => simp [hop] at hdec
  | some op =>
    simp only [hop, Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
    have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
    have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
    rw [hrd, hrs1, hrs2]
    rcases decodeOp32_cases hop with
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ | ⟨hf7, hf3, rfl⟩ |
      ⟨hf7, hf3, rfl⟩
    all_goals (
      have hf7' := extractLsb_fld_eq (hi := 31) (lo := 25) (by omega) hf7
      have hf3' := extractLsb_f3_eq hf3
      first
      | ( -- packw: special split on rs2 = 0 (ZEXTH at Clause 63) vs rs2 ≠ 0 (ZBKB_PACKW at Clause 320)
          by_cases hrs2z : Sail.BitVec.extractLsb w 24 20 = 0#5
          · rw [hrs2z]
            have himm12 : Sail.BitVec.extractLsb w 31 20 = 0x080#12 := by
              have : Sail.BitVec.extractLsb w 31 20 =
                  BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 25 +++ Sail.BitVec.extractLsb w 24 20) := by
                simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
              rw [this, hf7', hrs2z]; rfl
            refine ⟨trivial, _, ?_, .op_packw_via_ZBB_EXTOP_ZEXTH _ _⟩
            unfold ext_decode encdec_backwards
            skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
            repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7')
            skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
            repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7')
            refine ite_true_jp_some (by simp [hopc', hf3', himm12, encdec_reg_backwards_matches_eq]) ?_
            finish_decode_body hrel σ
          · have himm12_ne : (Sail.BitVec.extractLsb w 31 20 == 0x080#12) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; apply hrs2z
              have h1 := congrArg (fun x => x.extractLsb' 0 5) heq
              rw [show (Sail.BitVec.extractLsb w 31 20).extractLsb' 0 5 = Sail.BitVec.extractLsb w 24 20 by
                simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide] at h1
              exact h1
            refine ⟨trivial, _, ?_, .op_packw _ _ _⟩
            unfold ext_decode encdec_backwards
            skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
            repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7')
            skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
            repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7' |
              (refine (ite_false_jp_run ?_).trans ?_; · simp only [himm12_ne, Bool.and_false, Bool.false_and]))
            refine ite_true_jp_some (by simp [hopc', hf3', hf7', encdec_reg_backwards_matches_eq]) ?_
            finish_decode_body hrel σ)
      | ( -- all other 16 OP-32 instructions
          refine ⟨trivial, _, ?_, by
            first
            | exact .op_addw _ _ _ | exact .op_subw _ _ _ | exact .op_sllw _ _ _
            | exact .op_srlw _ _ _ | exact .op_sraw _ _ _ | exact .op_mulw _ _ _
            | exact .op_divw _ _ _ | exact .op_divuw _ _ _ | exact .op_remw _ _ _ | exact .op_remuw _ _ _
            | exact .op_adduw _ _ _ | exact .op_sh1adduw _ _ _ | exact .op_sh2adduw _ _ _ | exact .op_sh3adduw _ _ _
            | exact .op_rolw _ _ _ | exact .op_rorw _ _ _⟩
          have hf3_hi := extractLsb_sub_eq hf3' (bhi := 14) (blo := 13) (by omega) (by omega) (by omega)
          have hf3_lo := extractLsb_sub_eq hf3' (bhi := 12) (blo := 12) (by omega) (by omega) (by omega)
          unfold ext_decode encdec_backwards
          skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
          repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf7')
          try (skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'; repeat (first | skip_clause hopc' | skip_clause_sub hf3' | skip_clause_sub hf3_hi | skip_clause_sub hf7'))
          refine ite_true_jp_some (by simp [hopc', hf3', hf7', hf3_hi, hf3_lo, encdec_reg_backwards_matches_eq, bool_bit_backwards_matches_eq]) ?_
          try rw [hf3_lo]
          try rw [hf3_hi]
          finish_decode_body hrel σ))

/-- Helper macro for the 4 FMA opcodes (`0x43`, `0x47`, `0x4b`, `0x4f`). -/
local macro "prove_fma_opc" w:ident hopc:ident hrel:ident σ:ident hdec:ident
    relS:ident relD:ident : tactic =>
  `(tactic| (
    have hopc' : Sail.BitVec.extractLsb $w 6 0 = BitVec.ofNat 7 _ := extractLsb_opc_eq $hopc
    simp only [decode32, $hopc:ident, decodeFFmt] at $hdec:ident
    have hrd : reg (fld ($w).toNat 11 7) = Sail.BitVec.extractLsb $w 11 7 := reg_fld_eq $w 11 7 rfl (by omega)
    have hrs1 : reg (fld ($w).toNat 19 15) = Sail.BitVec.extractLsb $w 19 15 := reg_fld_eq $w 19 15 rfl (by omega)
    have hrs2 : reg (fld ($w).toNat 24 20) = Sail.BitVec.extractLsb $w 24 20 := reg_fld_eq $w 24 20 rfl (by omega)
    have hrs3 : reg (fld ($w).toNat 31 27) = Sail.BitVec.extractLsb $w 31 27 := reg_fld_eq $w 31 27 rfl (by omega)
    have hrm_eq : BitVec.ofNat 3 (fld ($w).toNat 14 12) = Sail.BitVec.extractLsb $w 14 12 := (extractLsb_eq_ofNat_fld $w 14 12 (by omega)).symm
    have hill : encdec_rounding_mode_backwards_matches (Sail.BitVec.extractLsb $w 14 12) = false →
        (ext_decode $w).run $σ = .ok (.ILLEGAL $w) $σ := fun hrm_f => by
      unfold ext_decode encdec_backwards
      skip_clause hopc'; skip_clause hopc'
      skip_clause3 hopc' $hrel $σ
      repeat skip_clause hopc'
      skip_clause32 hopc'
      skip_clause hopc'
      skip_clause33 hopc'
      repeat (first | skip_clause hopc' | (refine (ite_false_jp_run ?_).trans ?_; · simp only [hrm_f, Bool.and_false, Bool.false_and]))
      skip_clause368 hopc' $σ
      repeat skip_clause hopc'
      rfl
    split at $hdec:ident <;> (first | (simp at $hdec:ident; done) | (
      simp only [bind, Option.bind, Option.some.injEq] at $hdec:ident
      subst $hdec:ident
      have hfmt' := extractLsb_fld_eq (hi := 26) (lo := 25) (by omega) (by assumption)
      rw [hrd, hrs1, hrs2, hrs3, hrm_eq]
      rcases rm_dichotomy (Sail.BitVec.extractLsb $w 14 12) with ⟨srm, hsrm⟩ | hres
      · rw [hsrm]
        refine ⟨trivial, _, ?_, by first | exact $relS _ _ _ _ srm | exact $relD _ _ _ _ srm⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'
        skip_clause3 hopc' $hrel $σ
        repeat skip_clause hopc'
        skip_clause32 hopc'
        skip_clause hopc'
        skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hfmt')
        refine ite_true_jp_some (by simp [hopc', hfmt', hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
        rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm $σ)]
        first
        | (rw [sailM_bind_run _ _ _ (haveSingleFPU_run $hrel)]; rfl)
        | (rw [sailM_bind_run _ _ _ (haveDoubleFPU_run $hrel)]; rfl)
      · refine ⟨trivial, .ILLEGAL $w, hill ?_, .fma_reserved_rm _ _ _ _ _ _ _ $w hres⟩
        rcases hres with hrm | hrm <;> simp [hrm, encdec_rounding_mode_backwards_matches]))))

/-- Opcode `0x43` (Sail: `F_MADD_TYPE_S, F_MADD_TYPE_D`). -/
theorem decode32_opc_0x43 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x43) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  prove_fma_opc w hopc hrel σ hdec InstrRel.fma_fmadd_s InstrRel.fma_fmadd_d

/-- Opcode `0x47` (Sail: `F_MADD_TYPE_S, F_MADD_TYPE_D`). -/
theorem decode32_opc_0x47 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x47) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  prove_fma_opc w hopc hrel σ hdec InstrRel.fma_fmsub_s InstrRel.fma_fmsub_d

/-- Opcode `0x4b` (Sail: `F_MADD_TYPE_S, F_MADD_TYPE_D`). -/
theorem decode32_opc_0x4b (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x4b) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  prove_fma_opc w hopc hrel σ hdec InstrRel.fma_fnmsub_s InstrRel.fma_fnmsub_d

/-- Opcode `0x4f` (Sail: `F_MADD_TYPE_S, F_MADD_TYPE_D`). -/
theorem decode32_opc_0x4f (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x4f) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  prove_fma_opc w hopc hrel σ hdec InstrRel.fma_fnmadd_s InstrRel.fma_fnmadd_d

private theorem ext_decode_0x53_reserved_rm {w : BitVec 32} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hopc' : Sail.BitVec.extractLsb w 6 0 = 0x53#7)
    (hrm : Sail.BitVec.extractLsb w 14 12 = 5#3 ∨ Sail.BitVec.extractLsb w 14 12 = 6#3)
    (hf5_ne14 : Sail.BitVec.extractLsb w 31 27 ≠ 0x14#5) :
    (ext_decode w).run σ = .ok (.ILLEGAL w) σ := by
  have hrm_f : encdec_rounding_mode_backwards_matches (Sail.BitVec.extractLsb w 14 12) = false := by
    rcases hrm with h | h <;> simp [h, encdec_rounding_mode_backwards_matches]
  have hf5_ne_f : ∀ {hi lo : Nat} {c : BitVec (hi - lo + 1)}, lo ≤ 27 → 31 ≤ hi →
      (c.extractLsb' (27 - lo) 5 == 0x14#5) = true → (Sail.BitVec.extractLsb w hi lo == c) = false := by
    intro hi lo c hlo hhi hc
    rw [beq_iff_eq] at hc
    rw [beq_eq_false_iff_ne]; intro heq; apply hf5_ne14
    have h1 := extractLsb_sub_eq heq (bhi := 31) (blo := 27) hlo hhi (by omega)
    rw [h1, hc]
  rcases hrm with hrm5 | hrm6 <;> (
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
    repeat (first
      | skip_clause hopc'
      | skip_clause_sub hrm5
      | skip_clause_sub hrm6
      | (refine (ite_false_jp_run ?_).trans ?_; · simp only [hrm_f, Bool.and_false, Bool.false_and])
      | (refine (ite_false_jp_run ?_).trans ?_; · rw [hf5_ne_f (by decide) (by decide) (by decide)]; simp only [Bool.and_false, Bool.false_and]))
    skip_clause368 hopc' σ
    repeat (first | skip_clause hopc' | (refine (ite_false_jp_run ?_).trans ?_; · simp only [hrm_f, Bool.and_false, Bool.false_and]))
    rfl)

set_option maxHeartbeats 1200000 in
private theorem decode32_opc_0x53_lo (w : BitVec 32) (ui : Instr)
    (u : State) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x53)
    (hfmt_val : fld w.toNat 26 25 = 0 ∨ fld w.toNat 26 25 = 1)
    (hf5_lo : fld w.toNat 31 27 < 0x10)
    (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x53#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeOpFp, decodeFFmt] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
  have hrm_eq : BitVec.ofNat 3 (fld w.toNat 14 12) = Sail.BitVec.extractLsb w 14 12 := (extractLsb_eq_ofNat_fld w 14 12 (by omega)).symm
  rcases hfmt_val with hfmt0 | hfmt1 <;> (
    try rw [hfmt0] at hdec
    try rw [hfmt1] at hdec
    simp only [bind, Option.bind] at hdec
    have hfmt' := extractLsb_fld_eq (hi := 26) (lo := 25) (by omega) (by assumption)
    split at hdec
    · -- 0x00: FADD
      injection hdec with hui; subst hui
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      have hf7' : Sail.BitVec.extractLsb w 31 25 = BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) := by
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
      rw [hf5', hfmt'] at hf7'; rw [hrd, hrs1, hrs2, hrm_eq]
      rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
      · rw [hsrm]; refine ⟨trivial, _, ?_, by first | exact .fbin_add_s _ _ _ srm | exact .fbin_add_d _ _ _ srm⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf7')
        refine ite_true_jp_some (by simp [hopc', hf7', hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
        rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
        finish_decode_body hrel σ
      · exact ⟨trivial, .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fbin_reserved_rm _ _ _ _ _ _ w hres⟩
    · -- 0x01: FSUB
      injection hdec with hui; subst hui
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      have hf7' : Sail.BitVec.extractLsb w 31 25 = BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) := by
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
      rw [hf5', hfmt'] at hf7'; rw [hrd, hrs1, hrs2, hrm_eq]
      rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
      · rw [hsrm]; refine ⟨trivial, _, ?_, by first | exact .fbin_sub_s _ _ _ srm | exact .fbin_sub_d _ _ _ srm⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf7')
        refine ite_true_jp_some (by simp [hopc', hf7', hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
        rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
        finish_decode_body hrel σ
      · exact ⟨trivial, .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fbin_reserved_rm _ _ _ _ _ _ w hres⟩
    · -- 0x02: FMUL
      injection hdec with hui; subst hui
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      have hf7' : Sail.BitVec.extractLsb w 31 25 = BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) := by
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
      rw [hf5', hfmt'] at hf7'; rw [hrd, hrs1, hrs2, hrm_eq]
      rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
      · rw [hsrm]; refine ⟨trivial, _, ?_, by first | exact .fbin_mul_s _ _ _ srm | exact .fbin_mul_d _ _ _ srm⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf7')
        refine ite_true_jp_some (by simp [hopc', hf7', hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
        rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
        finish_decode_body hrel σ
      · exact ⟨trivial, .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fbin_reserved_rm _ _ _ _ _ _ w hres⟩
    · -- 0x03: FDIV
      injection hdec with hui; subst hui
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      have hf7' : Sail.BitVec.extractLsb w 31 25 = BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) := by
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
      rw [hf5', hfmt'] at hf7'; rw [hrd, hrs1, hrs2, hrm_eq]
      rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
      · rw [hsrm]; refine ⟨trivial, _, ?_, by first | exact .fbin_div_s _ _ _ srm | exact .fbin_div_d _ _ _ srm⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf7')
        refine ite_true_jp_some (by simp [hopc', hf7', hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
        rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
        finish_decode_body hrel σ
      · exact ⟨trivial, .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fbin_reserved_rm _ _ _ _ _ _ w hres⟩
    · -- 0x0B: FSQRT
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      split at hdec
      · rename_i hrs2z; simp only [beq_iff_eq] at hrs2z
        have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) hrs2z
        injection hdec with hui; subst hui
        have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
          simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
        rw [hf5', hfmt', hrs2'] at himm12; rw [hrd, hrs1, hrm_eq]
        rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
        · rw [hsrm]; refine ⟨trivial, _, ?_, by first | exact .fsqrt_s _ _ srm | exact .fsqrt_d _ _ srm⟩
          unfold ext_decode encdec_backwards
          skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
          skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
          repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5')
          refine ite_true_jp_some (by simp [hopc', himm12, hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
          rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
          finish_decode_body hrel σ
        · exact ⟨trivial, .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fsqrt_reserved_rm _ _ _ _ w hres⟩
      · simp at hdec
    · -- 0x04: FSGNJ / FSGNJN / FSGNJX
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      have hf7' : Sail.BitVec.extractLsb w 31 25 = BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) := by
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
      rw [hf5', hfmt'] at hf7'
      split at hdec <;> (first | (simp at hdec; done) | (
        injection hdec with hui; subst hui
        have hf3' := extractLsb_f3_eq (by assumption)
        rw [hrd, hrs1, hrs2]
        refine ⟨trivial, _, ?_, by
          first | exact .fsgnj_sgnj_s _ _ _ | exact .fsgnj_sgnjn_s _ _ _ | exact .fsgnj_sgnjx_s _ _ _
                | exact .fsgnj_sgnj_d _ _ _ | exact .fsgnj_sgnjn_d _ _ _ | exact .fsgnj_sgnjx_d _ _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf7' | skip_clause_sub hf3')
        refine ite_true_jp_some (by simp [hopc', hf7', hf3', encdec_freg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ))
    · -- 0x05: FMIN / FMAX
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      have hf7' : Sail.BitVec.extractLsb w 31 25 = BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) := by
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
      rw [hf5', hfmt'] at hf7'
      split at hdec <;> (first | (simp at hdec; done) | (
        injection hdec with hui; subst hui
        have hf3' := extractLsb_f3_eq (by assumption)
        rw [hrd, hrs1, hrs2]
        refine ⟨trivial, _, ?_, by
          first | exact .fminmax_false_s _ _ _ | exact .fminmax_true_s _ _ _
                | exact .fminmax_false_d _ _ _ | exact .fminmax_true_d _ _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf7' | skip_clause_sub hf3')
        refine ite_true_jp_some (by simp [hopc', hf7', hf3', encdec_freg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ))
    · -- 0x08: FCVT.S.D / FCVT.D.S
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      cases hrs2_v : fld w.toNat 24 20 with
      | zero =>
        rw [hrs2_v] at hdec
        first
        | (simp at hdec; done)
        | (injection hdec with hui; subst hui
           have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) hrs2_v
           have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
             simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
           rw [hf5', hfmt', hrs2'] at himm12; rw [hrd, hrs1, hrm_eq]
           rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
           · rw [hsrm]; refine ⟨by simp [WellFormedInstr], _, ?_, .fcvtFF_d_s _ _ srm⟩
             unfold ext_decode encdec_backwards
             skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
             skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
             repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5')
             refine ite_true_jp_some (by simp [hopc', himm12, hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
             rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
             finish_decode_body hrel σ
           · exact ⟨by simp [WellFormedInstr], .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fcvtFF_reserved_rm _ _ _ _ _ w (by decide) hres⟩)
      | succ n =>
        cases n with
        | zero =>
          rw [hrs2_v] at hdec
          first
          | (simp at hdec; done)
          | (injection hdec with hui; subst hui
             have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) hrs2_v
             have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
               simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
             rw [hf5', hfmt', hrs2'] at himm12; rw [hrd, hrs1, hrm_eq]
             rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
             · rw [hsrm]; refine ⟨by simp [WellFormedInstr], _, ?_, .fcvtFF_s_d _ _ srm⟩
               unfold ext_decode encdec_backwards
               skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
               skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
               repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5')
               refine ite_true_jp_some (by simp [hopc', himm12, hsrm, encdec_freg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
               rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
               finish_decode_body hrel σ
             · exact ⟨by simp [WellFormedInstr], .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fcvtFF_reserved_rm _ _ _ _ _ w (by decide) hres⟩)
        | succ m => rw [hrs2_v] at hdec; simp at hdec
    · omega
    · omega
    · omega
    · omega
    · omega
    · simp at hdec)

set_option maxHeartbeats 1200000 in
private theorem decode32_opc_0x53_mid (w : BitVec 32) (ui : Instr)
    (u : State) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x53)
    (hfmt_val : fld w.toNat 26 25 = 0 ∨ fld w.toNat 26 25 = 1)
    (hf5_mid : 0x10 ≤ fld w.toNat 31 27 ∧ fld w.toNat 31 27 < 0x1A)
    (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x53#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeOpFp, decodeFFmt] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
  have hrm_eq : BitVec.ofNat 3 (fld w.toNat 14 12) = Sail.BitVec.extractLsb w 14 12 := (extractLsb_eq_ofNat_fld w 14 12 (by omega)).symm
  rcases hfmt_val with hfmt0 | hfmt1 <;> (
    try rw [hfmt0] at hdec
    try rw [hfmt1] at hdec
    simp only [bind, Option.bind] at hdec
    have hfmt' := extractLsb_fld_eq (hi := 26) (lo := 25) (by omega) (by assumption)
    split at hdec
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · -- 0x14: FEQ / FLT / FLE
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      have hf7' : Sail.BitVec.extractLsb w 31 25 = BitVec.cast (by decide) (Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) := by
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
      rw [hf5', hfmt'] at hf7'
      split at hdec <;> (first | (simp at hdec; done) | (
        injection hdec with hui; subst hui
        have hf3' := extractLsb_f3_eq (by assumption)
        rw [hrd, hrs1, hrs2]
        refine ⟨trivial, _, ?_, by
          first | exact .fcmp_feq_s _ _ _ | exact .fcmp_flt_s _ _ _ | exact .fcmp_fle_s _ _ _
                | exact .fcmp_feq_d _ _ _ | exact .fcmp_flt_d _ _ _ | exact .fcmp_fle_d _ _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub hf7' | skip_clause_sub hf3')
        refine ite_true_jp_some (by simp [hopc', hf7', hf3', encdec_freg_backwards_matches_eq, encdec_reg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ))
    · -- 0x18: FCVT.W/WU/L/LU.{S,D}
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      split at hdec
      · rename_i hrs2lt
        injection hdec with hui; subst hui
        have hrs2_cases : fld w.toNat 24 20 = 0 ∨ fld w.toNat 24 20 = 1 ∨ fld w.toNat 24 20 = 2 ∨ fld w.toNat 24 20 = 3 := by omega
        rcases hrs2_cases with h2 | h2 | h2 | h2 <;> (
          have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) h2
          have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
            simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
          rw [hf5', hfmt', hrs2'] at himm12; rw [h2, hrd, hrs1, hrm_eq]
          rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
          · rw [hsrm]; refine ⟨trivial, _, ?_, by
              first | exact .fcvtToInt_s_true_false _ _ srm | exact .fcvtToInt_s_false_false _ _ srm
                    | exact .fcvtToInt_s_true_true _ _ srm | exact .fcvtToInt_s_false_true _ _ srm
                    | exact .fcvtToInt_d_true_false _ _ srm | exact .fcvtToInt_d_false_false _ _ srm
                    | exact .fcvtToInt_d_true_true _ _ srm | exact .fcvtToInt_d_false_true _ _ srm⟩
            unfold ext_decode encdec_backwards
            skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
            skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
            repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5')
            refine ite_true_jp_some (by simp [hopc', himm12, hsrm, encdec_freg_backwards_matches_eq, encdec_reg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
            rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
            finish_decode_body hrel σ
          · exact ⟨trivial, .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fcvtToInt_reserved_rm _ _ _ _ _ _ w hres⟩)
      · simp at hdec
    · omega
    · omega
    · omega
    · simp at hdec)

set_option maxHeartbeats 1200000 in
private theorem decode32_opc_0x53_hi (w : BitVec 32) (ui : Instr)
    (u : State) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x53)
    (hfmt_val : fld w.toNat 26 25 = 0 ∨ fld w.toNat 26 25 = 1)
    (hf5_hi : 0x1A ≤ fld w.toNat 31 27)
    (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x53#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeOpFp, decodeFFmt] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
  have hrm_eq : BitVec.ofNat 3 (fld w.toNat 14 12) = Sail.BitVec.extractLsb w 14 12 := (extractLsb_eq_ofNat_fld w 14 12 (by omega)).symm
  rcases hfmt_val with hfmt0 | hfmt1 <;> (
    try rw [hfmt0] at hdec
    try rw [hfmt1] at hdec
    simp only [bind, Option.bind] at hdec
    have hfmt' := extractLsb_fld_eq (hi := 26) (lo := 25) (by omega) (by assumption)
    split at hdec
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · -- 0x1A: FCVT.{S,D}.W/WU/L/LU
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      split at hdec
      · rename_i hrs2lt
        injection hdec with hui; subst hui
        have hrs2_cases : fld w.toNat 24 20 = 0 ∨ fld w.toNat 24 20 = 1 ∨ fld w.toNat 24 20 = 2 ∨ fld w.toNat 24 20 = 3 := by omega
        rcases hrs2_cases with h2 | h2 | h2 | h2 <;> (
          have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) h2
          have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
            simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
          rw [hf5', hfmt', hrs2'] at himm12; rw [h2, hrd, hrs1, hrm_eq]
          rcases rm_dichotomy (Sail.BitVec.extractLsb w 14 12) with ⟨srm, hsrm⟩ | hres
          · rw [hsrm]; refine ⟨trivial, _, ?_, by
              first | exact .fcvtOfInt_s_true_false _ _ srm | exact .fcvtOfInt_s_false_false _ _ srm
                    | exact .fcvtOfInt_s_true_true _ _ srm | exact .fcvtOfInt_s_false_true _ _ srm
                    | exact .fcvtOfInt_d_true_false _ _ srm | exact .fcvtOfInt_d_false_false _ _ srm
                    | exact .fcvtOfInt_d_true_true _ _ srm | exact .fcvtOfInt_d_false_true _ _ srm⟩
            unfold ext_decode encdec_backwards
            skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
            skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
            repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5')
            refine ite_true_jp_some (by simp [hopc', himm12, hsrm, encdec_freg_backwards_matches_eq, encdec_reg_backwards_matches_eq, encdec_rounding_mode_backwards_matches_eq]) ?_
            rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
            rw [hsrm, sailM_bind_run _ _ _ (encdec_rounding_mode_backwards_eq srm σ)]
            finish_decode_body hrel σ
          · exact ⟨trivial, .ILLEGAL w, ext_decode_0x53_reserved_rm hrel hopc' hres (by rw [hf5']; decide), .fcvtOfInt_reserved_rm _ _ _ _ _ _ w hres⟩)
      · simp at hdec
    · -- 0x1C: FMV.X.{W,D} / FCLASS.{S,D}
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      cases hrs2_v : fld w.toNat 24 20 with
      | zero =>
        rw [hrs2_v] at hdec
        cases hrm_v : fld w.toNat 14 12 with
        | zero =>
          rw [hrm_v] at hdec
          injection hdec with hui; subst hui
          have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) hrs2_v
          have hf3' := extractLsb_f3_eq hrm_v
          have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
            simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
          rw [hf5', hfmt', hrs2'] at himm12; rw [hrd, hrs1]
          refine ⟨trivial, _, ?_, by first | exact .fmvToInt_s _ _ | exact .fmvToInt_d _ _⟩
          unfold ext_decode encdec_backwards
          skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
          skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
          repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5' | skip_clause_sub hf3')
          refine ite_true_jp_some (by simp [hopc', himm12, hf3', encdec_freg_backwards_matches_eq, encdec_reg_backwards_matches_eq]) ?_
          finish_decode_body hrel σ
        | succ n =>
          cases n with
          | zero =>
            rw [hrm_v] at hdec
            injection hdec with hui; subst hui
            have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) hrs2_v
            have hf3' := extractLsb_f3_eq hrm_v
            have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
              simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
            rw [hf5', hfmt', hrs2'] at himm12; rw [hrd, hrs1]
            refine ⟨trivial, _, ?_, by first | exact .fclass_s _ _ | exact .fclass_d _ _⟩
            unfold ext_decode encdec_backwards
            skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
            skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
            repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5' | skip_clause_sub hf3')
            refine ite_true_jp_some (by simp [hopc', himm12, hf3', encdec_freg_backwards_matches_eq, encdec_reg_backwards_matches_eq]) ?_
            finish_decode_body hrel σ
          | succ m => rw [hrm_v] at hdec; simp at hdec
      | succ _ => rw [hrs2_v] at hdec; simp at hdec
    · -- 0x1E: FMV.{W,D}.X
      have hf5' := extractLsb_fld_eq (hi := 31) (lo := 27) (by omega) (by assumption)
      split at hdec
      · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hrs2z, hrmz⟩ := hcond
        injection hdec with hui; subst hui
        have hrs2' := extractLsb_fld_eq (hi := 24) (lo := 20) (by omega) hrs2z
        have hf3' := extractLsb_f3_eq hrmz
        have himm12 : Sail.BitVec.extractLsb w 31 20 = BitVec.cast (by decide) ((Sail.BitVec.extractLsb w 31 27 +++ Sail.BitVec.extractLsb w 26 25) +++ Sail.BitVec.extractLsb w 24 20) := by
          simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide
        rw [hf5', hfmt', hrs2'] at himm12; rw [hrd, hrs1]
        refine ⟨trivial, _, ?_, by first | exact .fmvOfInt_s _ _ | exact .fmvOfInt_d _ _⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'; skip_clause3 hopc' hrel σ; repeat skip_clause hopc'
        skip_clause32 hopc'; skip_clause hopc'; skip_clause33 hopc'
        repeat (first | skip_clause hopc' | skip_clause_sub himm12 | skip_clause_sub hf5' | skip_clause_sub hf3')
        refine ite_true_jp_some (by simp [hopc', himm12, hf3', encdec_freg_backwards_matches_eq, encdec_reg_backwards_matches_eq]) ?_
        finish_decode_body hrel σ
      · simp at hdec
    · simp at hdec)

/-- Opcode `0x53` (Sail: `F_BIN_RM_TYPE_S, F_UN_RM_FF_TYPE_S, F_UN_RM_FX_TYPE_S, F_UN_RM_XF_TYPE_S, F_BIN_TYPE_F_S, F_BIN_TYPE_X_S, F_UN_TYPE_F_S, F_UN_TYPE_X_S, F_BIN_RM_TYPE_D, F_UN_RM_FF_TYPE_D, F_UN_RM_XF_TYPE_D, F_UN_RM_FX_TYPE_D, F_BIN_F_TYPE_D, F_BIN_X_TYPE_D, F_UN_X_TYPE_D, F_UN_F_TYPE_D`). -/
theorem decode32_opc_0x53 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x53) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hfmt : fld w.toNat 26 25 = 0 ∨ fld w.toNat 26 25 = 1 := by
    have h := hdec
    simp only [decode32, hopc, decodeOpFp, decodeFFmt] at h
    split at h
    · exact .inl (by assumption)
    · exact .inr (by assumption)
    · simp at h
  if hf5 : fld w.toNat 31 27 < 0x10 then
    exact decode32_opc_0x53_lo w ui u σ hrel hopc hfmt hf5 hdec
  else if hf5' : fld w.toNat 31 27 < 0x1A then
    exact decode32_opc_0x53_mid w ui u σ hrel hopc hfmt ⟨by omega, hf5'⟩ hdec
  else
    exact decode32_opc_0x53_hi w ui u σ hrel hopc hfmt (by omega) hdec

/-- Opcode `0x63` (Sail: `BTYPE`). -/
theorem decode32_opc_0x63 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x63) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x63#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, decodeBranch] at hdec
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have hrs2 : reg (fld w.toNat 24 20) = Sail.BitVec.extractLsb w 24 20 := reg_fld_eq w 24 20 rfl (by omega)
  split at hdec <;> (first | (simp at hdec; done) | (
    simp only [Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hf3' : Sail.BitVec.extractLsb w 14 12 = _ := extractLsb_f3_eq (by assumption)
    rw [hrs1, hrs2, ← immB_eq w]
    have hbit0 := append_zero1_bit0 (((Sail.BitVec.extractLsb w 31 31 +++ Sail.BitVec.extractLsb w 7 7) +++ Sail.BitVec.extractLsb w 30 25) +++ Sail.BitVec.extractLsb w 11 8)
    refine ⟨hbit0, _, ?_, by first | exact .branch_beq _ _ _ hbit0 | exact .branch_bne _ _ _ hbit0 | exact .branch_blt _ _ _ hbit0 | exact .branch_bge _ _ _ hbit0 | exact .branch_bltu _ _ _ hbit0 | exact .branch_bgeu _ _ _ hbit0⟩
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'
    skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq, encdec_bop_backwards_matches]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [hf3']
    rfl))

/-- Opcode `0x67` (Sail: `JALR`). -/
theorem decode32_opc_0x67 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x67) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x67#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc] at hdec
  split at hdec
  · rename_i hf3
    simp only [beq_iff_eq] at hf3
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 0#3 := extractLsb_f3_eq hf3
    injection hdec with hui; subst hui
    rw [reg_fld_eq w 11 7 rfl (by omega), reg_fld_eq w 19 15 rfl (by omega),
        ← extractLsb_eq_ofNat_fld w 31 20 (by omega)]
    refine ⟨trivial, _, ?_, .jalr _ _ _⟩
    unfold ext_decode encdec_backwards
    skip_clause hopc'; skip_clause hopc'
    skip_clause3 hopc' hrel σ
    repeat skip_clause hopc'
    refine ite_true_jp_some (by simp [hopc', hf3', encdec_reg_backwards_matches_eq]) ?_
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
    rfl
  · simp at hdec

/-- Opcode `0x6f` (Sail: `JAL`). -/
theorem decode32_opc_0x6f (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x6f) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x6f#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc, Option.some.injEq] at hdec
  subst hdec
  rw [reg_fld_eq w 11 7 rfl (by omega), ← immJ_eq w]
  have hbit0 := append_zero1_bit0 (((Sail.BitVec.extractLsb w 31 31 +++ Sail.BitVec.extractLsb w 19 12) +++ Sail.BitVec.extractLsb w 20 20) +++ Sail.BitVec.extractLsb w 30 21)
  refine ⟨hbit0, _, ?_, .jal _ _ hbit0⟩
  unfold ext_decode encdec_backwards
  skip_clause hopc'; skip_clause hopc'
  skip_clause3 hopc' hrel σ
  refine ite_true_jp_some (by simp [hopc', encdec_reg_backwards_matches_eq]) ?_
  rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
  rfl

private theorem ext_decode_csr_reg {w : BitVec 32} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hopc' : Sail.BitVec.extractLsb w 6 0 = 0x73#7)
    (h14 : Sail.BitVec.extractLsb w 14 14 = 0#1)
    {op_bits : BitVec 2} (h13 : Sail.BitVec.extractLsb w 13 12 = op_bits)
    {op : csrop} (hmatch : encdec_csrop_backwards_matches op_bits = true)
    (hback : (encdec_csrop_backwards op_bits).run σ = .ok op σ)
    (hf3_ne0 : Sail.BitVec.extractLsb w 14 12 ≠ 0#3) :
    (ext_decode w).run σ = .ok (.CSRReg (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7), op)) σ := by
  have hne_bv : ∀ c : BitVec 32, c.extractLsb' 12 3 = 0#3 → (w == c) = false := fun c hc => by
    rw [beq_eq_false_iff_ne]; intro heq; subst heq
    apply hf3_ne0
    rw [← hc]; apply BitVec.eq_of_toNat_eq; simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  have hne_14_0 : (Sail.BitVec.extractLsb w 14 0 == 115#15) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; apply hf3_ne0
    have := congrArg (fun x => x.extractLsb' 12 3) heq
    rw [show (Sail.BitVec.extractLsb w 14 0).extractLsb' 12 3 = Sail.BitVec.extractLsb w 14 12 by
      simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide] at this
    exact this
  unfold ext_decode encdec_backwards
  skip_clause hopc'; skip_clause hopc'
  skip_clause3 hopc' hrel σ
  repeat skip_clause hopc'
  skip_clause32 hopc'
  -- Clause 33
  refine (ite_false_run (hne_bv _ rfl)).trans ?_
  refine (bind_jp_none ?_).trans ?_
  · refine (ite_false_run (hne_bv _ rfl)).trans ?_
    refine (ite_false_run (hne_bv _ rfl)).trans ?_
    refine (ite_false_run (hne_bv _ rfl)).trans ?_
    refine (ite_false_run (hne_bv _ rfl)).trans ?_
    refine (ite_false_run (by simp [hne_14_0])).trans rfl
  repeat skip_clause hopc'
  -- Clause 365 (CSRReg)
  refine ite_true_jp_some (by simp [hopc', h14, h13, hmatch, encdec_reg_backwards_matches_eq]) ?_
  rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
  rw [h13, sailM_bind_run _ _ _ hback]
  rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  rfl

private theorem ext_decode_csr_imm {w : BitVec 32} {u : State} {σ : SailState}
    (hrel : StateRel u σ) (hopc' : Sail.BitVec.extractLsb w 6 0 = 0x73#7)
    (h14 : Sail.BitVec.extractLsb w 14 14 = 1#1)
    {op_bits : BitVec 2} (h13 : Sail.BitVec.extractLsb w 13 12 = op_bits)
    {op : csrop} (hmatch : encdec_csrop_backwards_matches op_bits = true)
    (hback : (encdec_csrop_backwards op_bits).run σ = .ok op σ) :
    (ext_decode w).run σ = .ok (.CSRImm (Sail.BitVec.extractLsb w 31 20,
      Sail.BitVec.extractLsb w 19 15, .Regidx (Sail.BitVec.extractLsb w 11 7), op)) σ := by
  unfold ext_decode encdec_backwards
  skip_clause hopc'; skip_clause hopc'
  skip_clause3 hopc' hrel σ
  repeat skip_clause hopc'
  skip_clause32 hopc'
  -- Clause 33 (all have bit 14 = 0, skipped by h14)
  refine (ite_false_run (beq_bv32_sub_false h14 (by decide))).trans ?_
  refine (bind_jp_none ?_).trans ?_
  · repeat (refine (ite_false_run ?_).trans ?_; · simp (config := { decide := true }) only [beq_bv32_sub_false h14, beq_extractLsb_sub_false h14, Bool.and_false])
    rfl
  repeat (first | skip_clause hopc' | skip_clause_sub h14)
  -- Clause 366 (CSRImm)
  refine ite_true_jp_some (by simp [hopc', h14, h13, hmatch, encdec_reg_backwards_matches_eq]) ?_
  rw [h13, sailM_bind_run _ _ _ hback]
  rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  rfl

/-- Opcode `0x73` (Sail: `ECALL, EBREAK, CSRReg, CSRImm`). -/
theorem decode32_opc_0x73 (w : BitVec 32) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hopc : fld w.toNat 6 0 = 0x73) (hdec : decode32 w = some ui) :
    Decode32EquivAt w ui σ := by
  have _ := hplat
  have hopc' : Sail.BitVec.extractLsb w 6 0 = 0x73#7 := extractLsb_opc_eq hopc
  simp only [decode32, hopc] at hdec
  have hrd : reg (fld w.toNat 11 7) = Sail.BitVec.extractLsb w 11 7 := reg_fld_eq w 11 7 rfl (by omega)
  have hrs1 : reg (fld w.toNat 19 15) = Sail.BitVec.extractLsb w 19 15 := reg_fld_eq w 19 15 rfl (by omega)
  have himm : BitVec.ofNat 12 (fld w.toNat 31 20) = Sail.BitVec.extractLsb w 31 20 := (extractLsb_eq_ofNat_fld w 31 20 (by omega)).symm
  split at hdec
  · -- f3 = 0: ECALL or EBREAK
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 0#3 := extractLsb_f3_eq (by assumption)
    split at hdec
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hrd0, hrs10⟩, himm0⟩ := hcond
      injection hdec with hui; subst hui
      have hw : w = 0x00000073#32 := by
        have h1 : Sail.BitVec.extractLsb w 11 7 = 0#5 := by rw [extractLsb_eq_ofNat_fld w 11 7 (by omega), hrd0]
        have h2 : Sail.BitVec.extractLsb w 19 15 = 0#5 := by rw [extractLsb_eq_ofNat_fld w 19 15 (by omega), hrs10]
        have h3 : Sail.BitVec.extractLsb w 31 20 = 0#12 := by rw [extractLsb_eq_ofNat_fld w 31 20 (by omega), himm0]
        simp only [Sail.BitVec.extractLsb, BitVec.extractLsb] at hopc' hf3' h1 h2 h3
        bv_decide
      subst hw
      refine ⟨trivial, .ECALL (), ?_, .ecall⟩
      unfold ext_decode encdec_backwards
      skip_clause hopc'; skip_clause hopc'
      skip_clause3 hopc' hrel σ
      repeat skip_clause hopc'
      rfl
    · split at hdec
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hrd0, hrs10⟩, himm1⟩ := hcond
        injection hdec with hui; subst hui
        have hw : w = 0x00100073#32 := by
          have h1 : Sail.BitVec.extractLsb w 11 7 = 0#5 := by rw [extractLsb_eq_ofNat_fld w 11 7 (by omega), hrd0]
          have h2 : Sail.BitVec.extractLsb w 19 15 = 0#5 := by rw [extractLsb_eq_ofNat_fld w 19 15 (by omega), hrs10]
          have h3 : Sail.BitVec.extractLsb w 31 20 = 1#12 := by rw [extractLsb_eq_ofNat_fld w 31 20 (by omega), himm1]
          simp only [Sail.BitVec.extractLsb, BitVec.extractLsb] at hopc' hf3' h1 h2 h3
          bv_decide
        subst hw
        refine ⟨trivial, .EBREAK (), ?_, .ebreak⟩
        unfold ext_decode encdec_backwards
        skip_clause hopc'; skip_clause hopc'
        skip_clause3 hopc' hrel σ
        repeat skip_clause hopc'
        rfl
      · simp at hdec
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 1#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    exact ⟨trivial, _, ext_decode_csr_reg hrel hopc' (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega))
      (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega)) rfl rfl (by rw [hf3']; decide), .csr_rw_false _ _ _⟩
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 2#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    exact ⟨trivial, _, ext_decode_csr_reg hrel hopc' (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega))
      (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega)) rfl rfl (by rw [hf3']; decide), .csr_rs_false _ _ _⟩
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 3#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    exact ⟨trivial, _, ext_decode_csr_reg hrel hopc' (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega))
      (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega)) rfl rfl (by rw [hf3']; decide), .csr_rc_false _ _ _⟩
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 5#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    exact ⟨trivial, _, ext_decode_csr_imm hrel hopc' (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega))
      (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega)) rfl rfl, .csr_rw_true _ _ _⟩
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 6#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    exact ⟨trivial, _, ext_decode_csr_imm hrel hopc' (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega))
      (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega)) rfl rfl, .csr_rs_true _ _ _⟩
  · injection hdec with hui; subst hui
    have hf3' : Sail.BitVec.extractLsb w 14 12 = 7#3 := extractLsb_f3_eq (by assumption)
    rw [hrd, hrs1, himm]
    exact ⟨trivial, _, ext_decode_csr_imm hrel hopc' (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega))
      (extractLsb_sub_eq hf3' (by omega) (by omega) (by omega)) rfl rfl, .csr_rc_true _ _ _⟩
  · simp at hdec

end RV64.User.SailEquiv
