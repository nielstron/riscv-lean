import RISCV.User.SailEquiv.Generated.InstrRel
import RISCV.User.SailEquiv.Compressed
import RISCV.User.SailEquiv.StateHelpers
import RISCV.User.SailEquiv.ControlHelpers

/-!
# Sail ↔ User 16-Bit RVC Decode Equivalence Proofs (`decode16` ↔ Sail `ext_decode_compressed`)

Per-(quadrant, funct3) 16-bit RV64C decode+expansion equivalence proofs verified against
`Generated/CheckStatements.lean` and routed via `Generated/DecodeRouter.lean`.
-/

namespace RV64.User.SailEquiv

open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-! ## Private helper lemmas for 16-bit RVC decode equivalence -/

private theorem currentlyEnabled_Zihintntl_run (σ : SailState) :
    (currentlyEnabled .Ext_Zihintntl).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_Zicsr_run (σ : SailState) :
    (currentlyEnabled .Ext_Zicsr).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]; rfl

private theorem currentlyEnabled_C_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_C).run σ = .ok true σ := by
  simp only [currentlyEnabled, hartSupports]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rfl

private theorem currentlyEnabled_D_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_D).run σ = .ok true σ := by
  rcases hrel.mstatus_ok with ⟨ms, hms, hfs, _, _⟩
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .misa σ hrel.misa_eq)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .mstatus σ hms)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zicsr_run σ)]
  simp only [hartSupports, userMisa, _get_Misa_D, hfs, LeanRV64D.Functions.flen]
  rfl

private theorem currentlyEnabled_Zcd_run {u : State} {σ : SailState} (hrel : StateRel u σ) :
    (currentlyEnabled .Ext_Zcd).run σ = .ok true σ := by
  rw [currentlyEnabled]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_D_run hrel)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
  rw [sailM_bind_run _ _ _ (currentlyEnabled_C_run hrel)]
  simp only [hartSupports]
  rfl

private theorem encdec_reg_backwards_run (r : BitVec 5) (σ : SailState) :
    (encdec_reg_backwards r).run σ = .ok (.Regidx r) σ := by
  unfold encdec_reg_backwards
  simp only [LeanRV64D.Functions.base_E_enabled, LeanRV64D.Functions.not, Bool.not_false,
    Bool.true_or, ↓reduceIte, LeanRV64D.Functions.regidx_bit_width, sailM_pure_run]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']

private theorem sailM_run_let {α β : Type} (v : α) (f : α → SailM β) (σ : SailState) :
    (have x := v; f x).run σ = (f v).run σ := rfl

private theorem sailM_ite_false {β : Type} {c : Bool} {t e : SailM β} {σ : SailState}
    (hc : c = false) :
    (if c = true then t else e).run σ = e.run σ := by
  simp [hc]

private theorem sailM_ite_true {β : Type} {c : Bool} {t e : SailM β} {σ : SailState}
    (hc : c = true) :
    (if c = true then t else e).run σ = t.run σ := by
  simp [hc]

private theorem ne_extract15_10 {h : BitVec 16} {f3 : BitVec 3} {v : BitVec 6}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = f3) (hne : BitVec.extractLsb 5 3 v ≠ f3) :
    (Sail.BitVec.extractLsb h 15 10 == v) = false := by
  simp only [Sail.BitVec.extractLsb, beq_eq_false_iff_ne] at hf3 ⊢
  intro heq; apply hne; rw [← heq, ← hf3]; bv_decide

private theorem ne_extract15_12 {h : BitVec 16} {f3 : BitVec 3} {v : BitVec 4}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = f3) (hne : BitVec.extractLsb 3 1 v ≠ f3) :
    (Sail.BitVec.extractLsb h 15 12 == v) = false := by
  simp only [Sail.BitVec.extractLsb, beq_eq_false_iff_ne] at hf3 ⊢
  intro heq; apply hne; rw [← heq, ← hf3]; bv_decide

private theorem ne_extract6_0 {h : BitVec 16} {q : BitVec 2} {v : BitVec 7}
    (hq : Sail.BitVec.extractLsb h 1 0 = q) (hne : BitVec.extractLsb 1 0 v ≠ q) :
    (Sail.BitVec.extractLsb h 6 0 == v) = false := by
  simp only [Sail.BitVec.extractLsb, beq_eq_false_iff_ne] at hq ⊢
  intro heq; apply hne; rw [← heq, ← hq]; bv_decide

private theorem ne_extract15_7 {h : BitVec 16} {f3 : BitVec 3} {v : BitVec 9}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = f3) (hne : BitVec.extractLsb 8 6 v ≠ f3) :
    (Sail.BitVec.extractLsb h 15 7 == v) = false := by
  simp only [Sail.BitVec.extractLsb, beq_eq_false_iff_ne] at hf3 ⊢
  intro heq; apply hne; rw [← heq, ← hf3]; bv_decide

private theorem ne_h_of_q {h v : BitVec 16} {q : BitVec 2}
    (hq : Sail.BitVec.extractLsb h 1 0 = q) (hne : Sail.BitVec.extractLsb v 1 0 ≠ q) :
    (h == v) = false := by
  simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact hne hq

private theorem ne_h_of_f3 {h v : BitVec 16} {f3 : BitVec 3}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = f3) (hne : Sail.BitVec.extractLsb v 15 13 ≠ f3) :
    (h == v) = false := by
  simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact hne hf3

/-- Prove a skipped clause's boolean guard is `false` from `h10` and `h1513`. -/
macro "close_guard_false" h10:ident h1513:ident : tactic =>
  `(tactic| (
    first
    | (simp [$h10:ident, $h1513:ident, LeanRV64D.Functions.xlen]; done)
    | ((try (rw [ne_extract15_10 $h1513:ident]; rotate_left 1; focus decide))
       (try (rw [ne_extract15_12 $h1513:ident]; rotate_left 1; focus decide))
       (try (rw [ne_extract15_7 $h1513:ident]; rotate_left 1; focus decide))
       (try (rw [ne_extract6_0 $h10:ident]; rotate_left 1; focus decide))
       (try (rw [ne_h_of_q $h10:ident]; rotate_left 1; focus decide))
       (try (rw [ne_h_of_f3 $h1513:ident]; rotate_left 1; focus decide))
       simp [$h10:ident, $h1513:ident, LeanRV64D.Functions.xlen]; done)))

private theorem sailM_bind_none {α β : Type} {m : SailM (Option α)} {f : Option α → SailM β}
    {σ : SailState} (hm : m.run σ = .ok none σ) :
    (m >>= f).run σ = (f none).run σ :=
  sailM_bind_run m f σ hm

/-- Skip one non-matching block in `encdec_compressed_backwards`. -/
macro "skip_c_block" hrel:ident h10:ident h1513:ident : tactic =>
  `(tactic| (
    first
    | (rw [sailM_run_let, sailM_ite_false]
       rotate_left 1
       focus close_guard_false $h10 $h1513
       rw [sailM_bind_run _ _ _ (sailM_pure_run none _)])
    | (rw [sailM_run_let, sailM_run_let, sailM_ite_false]
       rotate_left 1
       focus close_guard_false $h10 $h1513
       rw [sailM_bind_run _ _ _ (sailM_pure_run none _)])
    | ((try rw [sailM_run_let])
       rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run $hrel:ident)]
       (try rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)])
       (try rw [sailM_run_let])
       rw [sailM_ite_false]
       rotate_left 1
       focus close_guard_false $h10 $h1513
       rw [sailM_bind_none]
       rotate_left 1
       focus (rw [sailM_ite_false] <;> first | rfl | close_guard_false $h10 $h1513))))

private theorem extractLsb_eq_of_fld {n : Nat} {x : BitVec n} {hi lo k : Nat}
    (hle : lo ≤ hi) (h : fld x.toNat hi lo = k) :
    Sail.BitVec.extractLsb x hi lo = BitVec.ofNat (hi - lo + 1) k := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat]
  rw [← h]
  unfold fld
  have heq : hi + 1 - lo = hi - lo + 1 := by omega
  rw [heq, Nat.mod_mod]

private theorem fld_eq_extractLsb_toNat {n : Nat} (x : BitVec n) {hi lo : Nat} (hle : lo ≤ hi) :
    fld x.toNat hi lo = (Sail.BitVec.extractLsb x hi lo).toNat := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, fld]
  have heq : hi + 1 - lo = hi - lo + 1 := by omega
  rw [heq]

private theorem decode16EquivAt_of_expand {h : BitVec 16} {ui : Instr} {σ : SailState}
    {si si' : instruction} {er : ExecutionResult}
    (hwf : WellFormedInstr ui)
    (hdec : (ext_decode_compressed h).run σ = .ok si σ)
    (hexec : execute si = pure er)
    (hts : toSailExpanded ui = some si')
    (hexp : (toSailExpanded ui).map .ExecuteAs = some er)
    (hrel : InstrRel ui si') :
    Decode16EquivAt h ui σ := by
  rw [hts] at hexp
  simp only [Option.map_some, Option.some.injEq] at hexp
  exact ⟨hwf, si, hdec, Or.inl ⟨si', by rw [hexec, ← hexp], hrel⟩⟩

/-- Quadrant `0`, `funct3 = 0` (Sail: `C_ADDI4SPN`). -/
theorem decode16_q0_f0 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 0) (hf3 : fld h.toNat 15 13 = 0)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  simp only [decode16, hq, hf3] at hdec
  split at hdec
  · simp at hdec
  · rename_i hnz
    simp only [Option.some.injEq] at hdec
    subst hdec
    have h10 : Sail.BitVec.extractLsb h 1 0 = 0b00#2 := extractLsb_eq_of_fld (by omega) hq
    have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b000#3 := extractLsb_eq_of_fld (by omega) hf3
    let nzimm : BitVec 8 :=
      (((Sail.BitVec.extractLsb h 10 7 +++ Sail.BitVec.extractLsb h 12 11) +++
        Sail.BitVec.extractLsb h 5 5) +++ Sail.BitVec.extractLsb h 6 6)
    have hnz_eq : (fld h.toNat 12 11 <<< 4 ||| fld h.toNat 10 7 <<< 6 |||
        fld h.toNat 6 6 <<< 2 ||| fld h.toNat 5 5 <<< 3) = nzimm.toNat <<< 2 := by
      have hbv :
          ((Sail.BitVec.extractLsb h 12 11).setWidth 16 <<< 4 |||
           (Sail.BitVec.extractLsb h 10 7).setWidth 16 <<< 6 |||
           (Sail.BitVec.extractLsb h 6 6).setWidth 16 <<< 2 |||
           (Sail.BitVec.extractLsb h 5 5).setWidth 16 <<< 3) =
          nzimm.setWidth 16 <<< 2 := by
        simp only [nzimm, Sail.BitVec.extractLsb]; bv_decide
      have hnat := congrArg BitVec.toNat hbv
      have h12 : (Sail.BitVec.extractLsb h 12 11).toNat < 4 := (Sail.BitVec.extractLsb h 12 11).isLt
      have h10' : (Sail.BitVec.extractLsb h 10 7).toNat < 16 := (Sail.BitVec.extractLsb h 10 7).isLt
      have h6 : (Sail.BitVec.extractLsb h 6 6).toNat < 2 := (Sail.BitVec.extractLsb h 6 6).isLt
      have h5 : (Sail.BitVec.extractLsb h 5 5).toNat < 2 := (Sail.BitVec.extractLsb h 5 5).isLt
      have hnz' : nzimm.toNat < 256 := nzimm.isLt
      simp only [fld_eq_extractLsb_toNat h (by omega : 11 ≤ 12),
        fld_eq_extractLsb_toNat h (by omega : 7 ≤ 10),
        fld_eq_extractLsb_toNat h (by omega : 6 ≤ 6),
        fld_eq_extractLsb_toNat h (by omega : 5 ≤ 5)]
      simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.shiftLeft_eq] at hnat ⊢
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      exact hnat
    have hnz_ne : nzimm ≠ 0b00000000#8 := by
      rw [hnz_eq] at hnz
      simp only [beq_iff_eq] at hnz
      intro heq; apply hnz; rw [heq]; rfl
    have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_ADDI4SPN (.Cregidx (Sail.BitVec.extractLsb h 4 2), nzimm)) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
      rw [sailM_run_let, sailM_ite_false]
      · rw [sailM_bind_run (a := some (.C_ADDI4SPN (.Cregidx (Sail.BitVec.extractLsb h 4 2), nzimm))) (σ₁ := σ)]
        · rfl
        · rw [sailM_ite_true]
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
            rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
            rw [sailM_ite_true]
            · simp [encdec_creg_backwards]; rfl
            · simp [nzimm, hnz_ne]
          · simp [h10, h1513, encdec_creg_backwards_matches]
      · simp [h10]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.opImm_addi _ _ _)
    rw [hnz_eq, fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
    exact expand_C_ADDI4SPN (Sail.BitVec.extractLsb h 4 2) nzimm

private theorem uimm_ld_eq (h : BitVec 16) :
    (fld h.toNat 12 10 <<< 3 ||| fld h.toNat 6 5 <<< 6) =
    (Sail.BitVec.extractLsb h 6 5 +++ Sail.BitVec.extractLsb h 12 10).toNat <<< 3 := by
  let uimm : BitVec 5 := Sail.BitVec.extractLsb h 6 5 +++ Sail.BitVec.extractLsb h 12 10
  have hbv :
      ((Sail.BitVec.extractLsb h 12 10).setWidth 16 <<< 3 |||
       (Sail.BitVec.extractLsb h 6 5).setWidth 16 <<< 6) =
      uimm.setWidth 16 <<< 3 := by
    simp only [uimm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 10).toNat < 8 := (Sail.BitVec.extractLsb h 12 10).isLt
  have h6 : (Sail.BitVec.extractLsb h 6 5).toNat < 4 := (Sail.BitVec.extractLsb h 6 5).isLt
  have hu : uimm.toNat < 32 := uimm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 10 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 5 ≤ 6)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem uimm_lw_eq (h : BitVec 16) :
    (fld h.toNat 12 10 <<< 3 ||| fld h.toNat 6 6 <<< 2 ||| fld h.toNat 5 5 <<< 6) =
    ((Sail.BitVec.extractLsb h 5 5 +++ Sail.BitVec.extractLsb h 12 10) +++
      Sail.BitVec.extractLsb h 6 6).toNat <<< 2 := by
  let uimm : BitVec 5 :=
    (Sail.BitVec.extractLsb h 5 5 +++ Sail.BitVec.extractLsb h 12 10) +++
      Sail.BitVec.extractLsb h 6 6
  have hbv :
      ((Sail.BitVec.extractLsb h 12 10).setWidth 16 <<< 3 |||
       (Sail.BitVec.extractLsb h 6 6).setWidth 16 <<< 2 |||
       (Sail.BitVec.extractLsb h 5 5).setWidth 16 <<< 6) =
      uimm.setWidth 16 <<< 2 := by
    simp only [uimm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 10).toNat < 8 := (Sail.BitVec.extractLsb h 12 10).isLt
  have h6 : (Sail.BitVec.extractLsb h 6 6).toNat < 2 := (Sail.BitVec.extractLsb h 6 6).isLt
  have h5 : (Sail.BitVec.extractLsb h 5 5).toNat < 2 := (Sail.BitVec.extractLsb h 5 5).isLt
  have hu : uimm.toNat < 32 := uimm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 10 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 6 ≤ 6),
    fld_eq_extractLsb_toNat h (by omega : 5 ≤ 5)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

/-- Quadrant `0`, `funct3 = 1` (Sail: `C_FLD`). -/
theorem decode16_q0_f1 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 0) (hf3 : fld h.toNat 15 13 = 1)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b00#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b001#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 5 := Sail.BitVec.extractLsb h 6 5 +++ Sail.BitVec.extractLsb h 12 10
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_FLD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
        .Cfregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_FLD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
            .Cfregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zcd_run hrel)]
        rfl
    · simp [h10, h1513, encdec_creg_backwards_matches, encdec_cfreg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.fload_d _ _ _)
  rw [uimm_ld_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9),
      fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
  exact expand_C_FLD uimm (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)

/-- Quadrant `0`, `funct3 = 2` (Sail: `C_LW`). -/
theorem decode16_q0_f2 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 0) (hf3 : fld h.toNat 15 13 = 2)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b00#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b010#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 5 :=
    (Sail.BitVec.extractLsb h 5 5 +++ Sail.BitVec.extractLsb h 12 10) +++
      Sail.BitVec.extractLsb h 6 6
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_LW (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
        .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_LW (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
            .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rfl
    · simp [h10, h1513, encdec_creg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.load_lw _ _ _)
  rw [uimm_lw_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9),
      fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
  exact expand_C_LW uimm (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)

/-- Quadrant `0`, `funct3 = 3` (Sail: `C_LD`). -/
theorem decode16_q0_f3 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 0) (hf3 : fld h.toNat 15 13 = 3)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b00#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b011#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 5 := Sail.BitVec.extractLsb h 6 5 +++ Sail.BitVec.extractLsb h 12 10
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_LD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
        .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_LD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
            .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
        rfl
    · simp [h10, h1513, encdec_creg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.load_ld _ _ _)
  rw [uimm_ld_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9),
      fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
  exact expand_C_LD uimm (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)

/-- Quadrant `0`, `funct3 = 5` (Sail: `C_FSD`). -/
theorem decode16_q0_f5 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 0) (hf3 : fld h.toNat 15 13 = 5)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b00#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b101#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 5 := Sail.BitVec.extractLsb h 6 5 +++ Sail.BitVec.extractLsb h 12 10
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_FSD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
        .Cfregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_FSD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
            .Cfregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zcd_run hrel)]
        rfl
    · simp [h10, h1513, encdec_creg_backwards_matches, encdec_cfreg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.fstore_d _ _ _)
  rw [uimm_ld_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9),
      fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
  exact expand_C_FSD uimm (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)

/-- Quadrant `0`, `funct3 = 6` (Sail: `C_SW`). -/
theorem decode16_q0_f6 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 0) (hf3 : fld h.toNat 15 13 = 6)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b00#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b110#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 5 :=
    (Sail.BitVec.extractLsb h 5 5 +++ Sail.BitVec.extractLsb h 12 10) +++
      Sail.BitVec.extractLsb h 6 6
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_SW (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
        .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_SW (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
            .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rfl
    · simp [h10, h1513, encdec_creg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.store_sw _ _ _)
  rw [uimm_lw_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9),
      fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
  exact expand_C_SW uimm (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)

/-- Quadrant `0`, `funct3 = 7` (Sail: `C_SD`). -/
theorem decode16_q0_f7 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 0) (hf3 : fld h.toNat 15 13 = 7)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b00#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b111#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 5 := Sail.BitVec.extractLsb h 6 5 +++ Sail.BitVec.extractLsb h 12 10
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_SD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
        .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_SD (uimm, .Cregidx (Sail.BitVec.extractLsb h 9 7),
            .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
        rfl
    · simp [h10, h1513, encdec_creg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.store_sd _ _ _)
  rw [uimm_ld_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9),
      fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
  exact expand_C_SD uimm (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)

private theorem regidx_bne_true {a b : BitVec 5} (h : a ≠ b) :
    (regidx.Regidx a != regidx.Regidx b) = true := by
  change (!(a == b)) = true
  rw [beq_eq_false_iff_ne.mpr h]
  rfl

private theorem reg_extractLsb_eq (h : BitVec 16) {hi lo : Nat} (hle : lo ≤ hi) (hw : hi - lo + 1 = 5) :
    reg (fld h.toNat hi lo) = BitVec.cast hw (Sail.BitVec.extractLsb h hi lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [reg, BitVec.toNat_ofNat, BitVec.toNat_cast, fld_eq_extractLsb_toNat h hle]
  have hlt : (BitVec.cast hw (Sail.BitVec.extractLsb h hi lo)).toNat < 2 ^ 5 :=
    (BitVec.cast hw (Sail.BitVec.extractLsb h hi lo)).isLt
  simpa [BitVec.toNat_cast] using Nat.mod_eq_of_lt hlt

private theorem imm6_eq (h : BitVec 16) :
    (fld h.toNat 12 12 <<< 5 ||| fld h.toNat 6 2) =
    (Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2).toNat := by
  let imm : BitVec 6 := Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2
  have hbv :
      ((Sail.BitVec.extractLsb h 12 12).setWidth 16 <<< 5 |||
       (Sail.BitVec.extractLsb h 6 2).setWidth 16) =
      imm.setWidth 16 := by
    simp only [imm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 12).toNat < 2 := (Sail.BitVec.extractLsb h 12 12).isLt
  have h6 : (Sail.BitVec.extractLsb h 6 2).toNat < 32 := (Sail.BitVec.extractLsb h 6 2).isLt
  have hi : imm.toNat < 64 := imm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 12 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 2 ≤ 6)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem nzimm16sp_eq (h : BitVec 16) :
    (fld h.toNat 12 12 <<< 9 ||| fld h.toNat 6 6 <<< 4 ||| fld h.toNat 5 5 <<< 6 |||
      fld h.toNat 4 3 <<< 7 ||| fld h.toNat 2 2 <<< 5) =
    ((((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 4 3) +++
      Sail.BitVec.extractLsb h 5 5) +++ Sail.BitVec.extractLsb h 2 2) +++
      Sail.BitVec.extractLsb h 6 6).toNat <<< 4 := by
  let nz : BitVec 6 :=
    (((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 4 3) +++
      Sail.BitVec.extractLsb h 5 5) +++ Sail.BitVec.extractLsb h 2 2) +++
      Sail.BitVec.extractLsb h 6 6
  have hbv :
      ((Sail.BitVec.extractLsb h 12 12).setWidth 16 <<< 9 |||
       (Sail.BitVec.extractLsb h 6 6).setWidth 16 <<< 4 |||
       (Sail.BitVec.extractLsb h 5 5).setWidth 16 <<< 6 |||
       (Sail.BitVec.extractLsb h 4 3).setWidth 16 <<< 7 |||
       (Sail.BitVec.extractLsb h 2 2).setWidth 16 <<< 5) =
      nz.setWidth 16 <<< 4 := by
    simp only [nz, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 12).toNat < 2 := (Sail.BitVec.extractLsb h 12 12).isLt
  have h6 : (Sail.BitVec.extractLsb h 6 6).toNat < 2 := (Sail.BitVec.extractLsb h 6 6).isLt
  have h5 : (Sail.BitVec.extractLsb h 5 5).toNat < 2 := (Sail.BitVec.extractLsb h 5 5).isLt
  have h43 : (Sail.BitVec.extractLsb h 4 3).toNat < 4 := (Sail.BitVec.extractLsb h 4 3).isLt
  have h2 : (Sail.BitVec.extractLsb h 2 2).toNat < 2 := (Sail.BitVec.extractLsb h 2 2).isLt
  have hnz : nz.toNat < 64 := nz.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 12 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 6 ≤ 6),
    fld_eq_extractLsb_toNat h (by omega : 5 ≤ 5),
    fld_eq_extractLsb_toNat h (by omega : 3 ≤ 4),
    fld_eq_extractLsb_toNat h (by omega : 2 ≤ 2)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem j_off_eq (h : BitVec 16) :
    (fld h.toNat 12 12 <<< 11 ||| fld h.toNat 11 11 <<< 4 ||| fld h.toNat 10 9 <<< 8 |||
      fld h.toNat 8 8 <<< 10 ||| fld h.toNat 7 7 <<< 6 ||| fld h.toNat 6 6 <<< 7 |||
      fld h.toNat 5 3 <<< 1 ||| fld h.toNat 2 2 <<< 5) =
    (((((((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 8 8) +++
      Sail.BitVec.extractLsb h 10 9) +++ Sail.BitVec.extractLsb h 6 6) +++
      Sail.BitVec.extractLsb h 7 7) +++ Sail.BitVec.extractLsb h 2 2) +++
      Sail.BitVec.extractLsb h 11 11) +++ Sail.BitVec.extractLsb h 5 3).toNat <<< 1 := by
  let imm : BitVec 11 :=
    ((((((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 8 8) +++
      Sail.BitVec.extractLsb h 10 9) +++ Sail.BitVec.extractLsb h 6 6) +++
      Sail.BitVec.extractLsb h 7 7) +++ Sail.BitVec.extractLsb h 2 2) +++
      Sail.BitVec.extractLsb h 11 11) +++ Sail.BitVec.extractLsb h 5 3
  have hbv :
      ((Sail.BitVec.extractLsb h 12 12).setWidth 16 <<< 11 |||
       (Sail.BitVec.extractLsb h 11 11).setWidth 16 <<< 4 |||
       (Sail.BitVec.extractLsb h 10 9).setWidth 16 <<< 8 |||
       (Sail.BitVec.extractLsb h 8 8).setWidth 16 <<< 10 |||
       (Sail.BitVec.extractLsb h 7 7).setWidth 16 <<< 6 |||
       (Sail.BitVec.extractLsb h 6 6).setWidth 16 <<< 7 |||
       (Sail.BitVec.extractLsb h 5 3).setWidth 16 <<< 1 |||
       (Sail.BitVec.extractLsb h 2 2).setWidth 16 <<< 5) =
      imm.setWidth 16 <<< 1 := by
    simp only [imm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 12).toNat < 2 := (Sail.BitVec.extractLsb h 12 12).isLt
  have h11 : (Sail.BitVec.extractLsb h 11 11).toNat < 2 := (Sail.BitVec.extractLsb h 11 11).isLt
  have h109 : (Sail.BitVec.extractLsb h 10 9).toNat < 4 := (Sail.BitVec.extractLsb h 10 9).isLt
  have h8 : (Sail.BitVec.extractLsb h 8 8).toNat < 2 := (Sail.BitVec.extractLsb h 8 8).isLt
  have h7 : (Sail.BitVec.extractLsb h 7 7).toNat < 2 := (Sail.BitVec.extractLsb h 7 7).isLt
  have h6 : (Sail.BitVec.extractLsb h 6 6).toNat < 2 := (Sail.BitVec.extractLsb h 6 6).isLt
  have h53 : (Sail.BitVec.extractLsb h 5 3).toNat < 8 := (Sail.BitVec.extractLsb h 5 3).isLt
  have h2 : (Sail.BitVec.extractLsb h 2 2).toNat < 2 := (Sail.BitVec.extractLsb h 2 2).isLt
  have hi : imm.toNat < 2048 := imm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 12 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 11 ≤ 11),
    fld_eq_extractLsb_toNat h (by omega : 9 ≤ 10),
    fld_eq_extractLsb_toNat h (by omega : 8 ≤ 8),
    fld_eq_extractLsb_toNat h (by omega : 7 ≤ 7),
    fld_eq_extractLsb_toNat h (by omega : 6 ≤ 6),
    fld_eq_extractLsb_toNat h (by omega : 3 ≤ 5),
    fld_eq_extractLsb_toNat h (by omega : 2 ≤ 2)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem b_off_eq (h : BitVec 16) :
    (fld h.toNat 12 12 <<< 8 ||| fld h.toNat 11 10 <<< 3 ||| fld h.toNat 6 5 <<< 6 |||
      fld h.toNat 4 3 <<< 1 ||| fld h.toNat 2 2 <<< 5) =
    ((((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 5) +++
      Sail.BitVec.extractLsb h 2 2) +++ Sail.BitVec.extractLsb h 11 10) +++
      Sail.BitVec.extractLsb h 4 3).toNat <<< 1 := by
  let imm : BitVec 8 :=
    (((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 5) +++
      Sail.BitVec.extractLsb h 2 2) +++ Sail.BitVec.extractLsb h 11 10) +++
      Sail.BitVec.extractLsb h 4 3
  have hbv :
      ((Sail.BitVec.extractLsb h 12 12).setWidth 16 <<< 8 |||
       (Sail.BitVec.extractLsb h 11 10).setWidth 16 <<< 3 |||
       (Sail.BitVec.extractLsb h 6 5).setWidth 16 <<< 6 |||
       (Sail.BitVec.extractLsb h 4 3).setWidth 16 <<< 1 |||
       (Sail.BitVec.extractLsb h 2 2).setWidth 16 <<< 5) =
      imm.setWidth 16 <<< 1 := by
    simp only [imm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 12).toNat < 2 := (Sail.BitVec.extractLsb h 12 12).isLt
  have h1110 : (Sail.BitVec.extractLsb h 11 10).toNat < 4 := (Sail.BitVec.extractLsb h 11 10).isLt
  have h65 : (Sail.BitVec.extractLsb h 6 5).toNat < 4 := (Sail.BitVec.extractLsb h 6 5).isLt
  have h43 : (Sail.BitVec.extractLsb h 4 3).toNat < 4 := (Sail.BitVec.extractLsb h 4 3).isLt
  have h2 : (Sail.BitVec.extractLsb h 2 2).toNat < 2 := (Sail.BitVec.extractLsb h 2 2).isLt
  have hi : imm.toNat < 256 := imm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 12 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 10 ≤ 11),
    fld_eq_extractLsb_toNat h (by omega : 5 ≤ 6),
    fld_eq_extractLsb_toNat h (by omega : 3 ≤ 4),
    fld_eq_extractLsb_toNat h (by omega : 2 ≤ 2)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem sext_shl1_lsb0_21 (imm : BitVec 11) :
    (sext 12 21 (imm.toNat <<< 1)).extractLsb' 0 1 = 0#1 := by
  have h : BitVec.ofNat 12 (imm.toNat <<< 1) = imm.setWidth 12 <<< 1 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  simp only [sext, h]; bv_decide

private theorem sext_shl1_lsb0_13 (imm : BitVec 8) :
    (sext 9 13 (imm.toNat <<< 1)).extractLsb' 0 1 = 0#1 := by
  have h : BitVec.ofNat 9 (imm.toNat <<< 1) = imm.setWidth 9 <<< 1 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  simp only [sext, h]; bv_decide

private theorem extract15_10_of_parts {h : BitVec 16} {f3 : BitVec 3} {b12 : BitVec 1} {op2 : BitVec 2}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = f3)
    (hb12 : Sail.BitVec.extractLsb h 12 12 = b12)
    (hop2 : Sail.BitVec.extractLsb h 11 10 = op2) :
    Sail.BitVec.extractLsb h 15 10 = (f3 +++ b12) +++ op2 := by
  simp only [Sail.BitVec.extractLsb] at hf3 hb12 hop2 ⊢
  rw [← hf3, ← hb12, ← hop2]; bv_decide

/-- Quadrant `1`, `funct3 = 0` (Sail: `C_NOP, C_ADDI`). -/
theorem decode16_q1_f0 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 0)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b000#3 := extractLsb_eq_of_fld (by omega) hf3
  let imm : BitVec 6 := Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2
  by_cases hrd : Sail.BitVec.extractLsb h 11 7 = 0#5
  · have hsail : (ext_decode_compressed h).run σ = .ok (.C_NOP imm) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
      rw [sailM_run_let, sailM_ite_true]
      · rfl
      · simp [h10, h1513, hrd]
    refine ⟨trivial, .C_NOP imm, hsail, Or.inr ?_⟩
    rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, hrd, imm6_eq h]
    simpa [sext, BitVec.cast] using InstrRel.opImm_addi_via_C_NOP imm
  · have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_ADDI (imm, .Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
      rw [sailM_run_let, sailM_ite_false]
      · rw [sailM_bind_none]
        · repeat skip_c_block hrel h10 h1513
          rw [sailM_run_let, sailM_ite_true]
          · rw [sailM_bind_run (a := some (.C_ADDI (imm, .Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
            · rfl
            · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
              rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
              rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
              rw [sailM_ite_true]
              · rfl
              · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrd]
          · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
              LeanRV64D.Functions.not]
        · rw [sailM_ite_false]
          · rfl
          · simp [h10]
      · simp [hrd]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.opImm_addi _ _ _)
    rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, imm6_eq h]
    exact expand_C_ADDI imm (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `1`, `funct3 = 1` (Sail: `C_ADDIW`). -/
theorem decode16_q1_f1 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 1)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3] at hdec
  split at hdec
  · simp at hdec
  · rename_i hrd0
    simp only [Option.some.injEq] at hdec
    subst hdec
    have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
    have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b001#3 := extractLsb_eq_of_fld (by omega) hf3
    let imm : BitVec 6 := Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2
    have hrd : Sail.BitVec.extractLsb h 11 7 ≠ 0#5 := by
      intro heq; apply hrd0
      simp [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 11), heq]
    have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_ADDIW (imm, .Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      repeat skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
      rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
      rw [sailM_run_let, sailM_ite_false]
      · rw [sailM_bind_run (a := some (.C_ADDIW (imm, .Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
        · rfl
        · rw [sailM_ite_true]
          · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
            rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
            rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
            rw [sailM_ite_true]
            · rfl
            · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrd, LeanRV64D.Functions.xlen]
          · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
              LeanRV64D.Functions.not]
      · simp [LeanRV64D.Functions.xlen]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.opImm_addiw _ _ _)
    rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, imm6_eq h]
    exact expand_C_ADDIW imm (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `1`, `funct3 = 2` (Sail: `C_LI`). -/
theorem decode16_q1_f2 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 2)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b010#3 := extractLsb_eq_of_fld (by omega) hf3
  let imm : BitVec 6 := Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_LI (imm, .Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_LI (imm, .Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rfl
    · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
        LeanRV64D.Functions.not]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.opImm_addi _ _ _)
  rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, imm6_eq h]
  exact expand_C_LI imm (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `1`, `funct3 = 3` (Sail: `C_ADDI16SP, C_LUI`). -/
theorem decode16_q1_f3 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 3)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3] at hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b011#3 := extractLsb_eq_of_fld (by omega) hf3
  split at hdec
  · rename_i hrd2
    have hrd : Sail.BitVec.extractLsb h 11 7 = 2#5 :=
      extractLsb_eq_of_fld (by omega) (beq_iff_eq.mp hrd2)
    split at hdec
    · simp at hdec
    · rename_i hnz
      simp only [Option.some.injEq] at hdec
      subst hdec
      let nzimm : BitVec 6 :=
        (((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 4 3) +++
          Sail.BitVec.extractLsb h 5 5) +++ Sail.BitVec.extractLsb h 2 2) +++
          Sail.BitVec.extractLsb h 6 6
      have hnz_ne : nzimm ≠ 0#6 := by
        rw [nzimm16sp_eq h] at hnz
        simp only [beq_iff_eq] at hnz
        intro heq; apply hnz; change nzimm.toNat <<< 4 = 0; rw [heq]; rfl
      have hsail : (ext_decode_compressed h).run σ = .ok (.C_ADDI16SP nzimm) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
        rw [sailM_run_let, sailM_ite_true]
        · rfl
        · simp [h10, h1513, hrd, nzimm, hnz_ne]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.opImm_addi _ _ _)
      rw [nzimm16sp_eq h]
      exact expand_C_ADDI16SP nzimm
  · rename_i hrd2
    have hrd : Sail.BitVec.extractLsb h 11 7 ≠ 2#5 := by
      intro heq; apply hrd2
      simp [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 11), heq]
    split at hdec
    · simp at hdec
    · rename_i himm0
      simp only [Option.some.injEq] at hdec
      subst hdec
      let imm : BitVec 6 := Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2
      have himm_ne : imm ≠ 0#6 := by
        rw [imm6_eq h] at himm0
        simp only [beq_iff_eq] at himm0
        intro heq; apply himm0; change imm.toNat = 0; rw [heq]; rfl
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_LUI (imm, .Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
        rw [sailM_run_let, sailM_ite_false]
        · rw [sailM_bind_run (a := some (.C_LUI (imm, .Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_ite_true]
            · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
              rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
              rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
              rw [sailM_ite_true]
              · rfl
              · simp [sp, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrd, imm, himm_ne]
            · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
                LeanRV64D.Functions.not]
        · simp [hrd]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.lui _ _)
      rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, imm6_eq h]
      exact expand_C_LUI imm (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `1`, `funct3 = 4` (Sail: `C_SRLI, C_SRAI, C_ANDI, C_SUB, C_XOR, C_OR, C_AND, C_SUBW, C_ADDW`). -/
theorem decode16_q1_f4 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 4)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3] at hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b100#3 := extractLsb_eq_of_fld (by omega) hf3
  let imm : BitVec 6 := Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2
  have hofNat6 : BitVec.ofNat 6 (fld h.toNat 12 12 <<< 5 ||| fld h.toNat 6 2) = imm := by
    apply BitVec.eq_of_toNat_eq; simp [imm6_eq h]; rfl
  split at hdec
  · rename_i hop
    have h1110 : Sail.BitVec.extractLsb h 11 10 = 0#2 := extractLsb_eq_of_fld (by omega) hop
    simp only [Option.some.injEq] at hdec; subst hdec
    have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_SRLI (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7))) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      repeat skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_ite_true]
      · rw [sailM_bind_run (a := some (.C_SRLI (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7)))) (σ₁ := σ)]
        · rfl
        · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
          rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
          rfl
      · simp [h10, h1513, h1110, encdec_creg_backwards_matches]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.shiftImm_srli _ _ _)
    rw [hofNat6, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9)]
    exact expand_C_SRLI imm (Sail.BitVec.extractLsb h 9 7)
  · rename_i hop
    have h1110 : Sail.BitVec.extractLsb h 11 10 = 1#2 := extractLsb_eq_of_fld (by omega) hop
    simp only [Option.some.injEq] at hdec; subst hdec
    have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_SRAI (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7))) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      repeat skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_ite_false]
      · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
        rw [sailM_run_let, sailM_ite_true]
        · rw [sailM_bind_run (a := some (.C_SRAI (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
            rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
            rfl
        · simp [h10, h1513, h1110, encdec_creg_backwards_matches]
      · simp [h1110]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.shiftImm_srai _ _ _)
    rw [hofNat6, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9)]
    exact expand_C_SRAI imm (Sail.BitVec.extractLsb h 9 7)
  · rename_i hop
    have h1110 : Sail.BitVec.extractLsb h 11 10 = 2#2 := extractLsb_eq_of_fld (by omega) hop
    simp only [Option.some.injEq] at hdec; subst hdec
    have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_ANDI (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7))) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      repeat skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_ite_false]
      · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
        rw [sailM_run_let, sailM_ite_false]
        · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
          rw [sailM_run_let, sailM_ite_true]
          · rw [sailM_bind_run (a := some (.C_ANDI (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7)))) (σ₁ := σ)]
            · rfl
            · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
              rfl
          · simp [h10, h1513, h1110, encdec_creg_backwards_matches]
        · simp [h1110]
      · simp [h1110]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.opImm_andi _ _ _)
    rw [imm6_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9)]
    exact expand_C_ANDI imm (Sail.BitVec.extractLsb h 9 7)
  · rename_i hne0 hne1 hne2
    have hop3 : fld h.toNat 11 10 = 3 := by
      have hlt : fld h.toNat 11 10 < 4 := by
        rw [fld_eq_extractLsb_toNat h (by omega : 10 ≤ 11)]; exact (Sail.BitVec.extractLsb h 11 10).isLt
      have h0 : fld h.toNat 11 10 ≠ 0 := hne0
      have h1 : fld h.toNat 11 10 ≠ 1 := hne1
      have h2 : fld h.toNat 11 10 ≠ 2 := hne2
      omega
    have h1110 : Sail.BitVec.extractLsb h 11 10 = 3#2 := extractLsb_eq_of_fld (by omega) hop3
    split at hdec
    · rename_i hb12 hf65
      have hb : Sail.BitVec.extractLsb h 12 12 = 0#1 := extractLsb_eq_of_fld (by omega) hb12
      have h65 : Sail.BitVec.extractLsb h 6 5 = 0#2 := extractLsb_eq_of_fld (by omega) hf65
      have h1510 : Sail.BitVec.extractLsb h 15 10 = 0b100011#6 := extract15_10_of_parts h1513 hb h1110
      simp only [Option.some.injEq] at hdec; subst hdec
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_SUB (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        repeat (rw [sailM_run_let, sailM_ite_false]; rotate_left 1; (focus (simp [h1110]; done)); rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)])
        rw [sailM_run_let, sailM_ite_true]
        · rw [sailM_bind_run (a := some (.C_SUB (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
        · simp [h10, h1510, h65, encdec_creg_backwards_matches]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_sub _ _ _)
      rw [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9), fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
      exact expand_C_SUB (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)
    · rename_i hb12 hf65
      have hb : Sail.BitVec.extractLsb h 12 12 = 0#1 := extractLsb_eq_of_fld (by omega) hb12
      have h65 : Sail.BitVec.extractLsb h 6 5 = 1#2 := extractLsb_eq_of_fld (by omega) hf65
      have h1510 : Sail.BitVec.extractLsb h 15 10 = 0b100011#6 := extract15_10_of_parts h1513 hb h1110
      simp only [Option.some.injEq] at hdec; subst hdec
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_XOR (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        repeat (rw [sailM_run_let, sailM_ite_false]; rotate_left 1; (focus (simp [h1110, h65]; done)); rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)])
        rw [sailM_run_let, sailM_ite_true]
        · rw [sailM_bind_run (a := some (.C_XOR (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
        · simp [h10, h1510, h65, encdec_creg_backwards_matches]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_xor _ _ _)
      rw [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9), fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
      exact expand_C_XOR (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)
    · rename_i hb12 hf65
      have hb : Sail.BitVec.extractLsb h 12 12 = 0#1 := extractLsb_eq_of_fld (by omega) hb12
      have h65 : Sail.BitVec.extractLsb h 6 5 = 2#2 := extractLsb_eq_of_fld (by omega) hf65
      have h1510 : Sail.BitVec.extractLsb h 15 10 = 0b100011#6 := extract15_10_of_parts h1513 hb h1110
      simp only [Option.some.injEq] at hdec; subst hdec
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_OR (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        repeat (rw [sailM_run_let, sailM_ite_false]; rotate_left 1; (focus (simp [h1110, h65]; done)); rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)])
        rw [sailM_run_let, sailM_ite_true]
        · rw [sailM_bind_run (a := some (.C_OR (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
        · simp [h10, h1510, h65, encdec_creg_backwards_matches]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_or _ _ _)
      rw [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9), fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
      exact expand_C_OR (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)
    · rename_i hb12 hf65
      have hb : Sail.BitVec.extractLsb h 12 12 = 0#1 := extractLsb_eq_of_fld (by omega) hb12
      have h65 : Sail.BitVec.extractLsb h 6 5 = 3#2 := extractLsb_eq_of_fld (by omega) hf65
      have h1510 : Sail.BitVec.extractLsb h 15 10 = 0b100011#6 := extract15_10_of_parts h1513 hb h1110
      simp only [Option.some.injEq] at hdec; subst hdec
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_AND (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        repeat (rw [sailM_run_let, sailM_ite_false]; rotate_left 1; (focus (simp [h1110, h65]; done)); rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)])
        rw [sailM_run_let, sailM_ite_true]
        · rw [sailM_bind_run (a := some (.C_AND (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
        · simp [h10, h1510, h65, encdec_creg_backwards_matches]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_and _ _ _)
      rw [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9), fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
      exact expand_C_AND (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)
    · rename_i hb12 hf65
      have hb : Sail.BitVec.extractLsb h 12 12 = 1#1 := extractLsb_eq_of_fld (by omega) hb12
      have h65 : Sail.BitVec.extractLsb h 6 5 = 0#2 := extractLsb_eq_of_fld (by omega) hf65
      have h1510 : Sail.BitVec.extractLsb h 15 10 = 0b100111#6 := extract15_10_of_parts h1513 hb h1110
      simp only [Option.some.injEq] at hdec; subst hdec
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_SUBW (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        repeat (rw [sailM_run_let, sailM_ite_false]; rotate_left 1; (focus (simp [h1110, h1510]; done)); rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)])
        rw [sailM_run_let, sailM_ite_true]
        · rw [sailM_bind_run (a := some (.C_SUBW (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
        · simp [h10, h1510, h65, encdec_creg_backwards_matches]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_subw _ _ _)
      rw [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9), fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
      exact expand_C_SUBW (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)
    · rename_i hb12 hf65
      have hb : Sail.BitVec.extractLsb h 12 12 = 1#1 := extractLsb_eq_of_fld (by omega) hb12
      have h65 : Sail.BitVec.extractLsb h 6 5 = 1#2 := extractLsb_eq_of_fld (by omega) hf65
      have h1510 : Sail.BitVec.extractLsb h 15 10 = 0b100111#6 := extract15_10_of_parts h1513 hb h1110
      simp only [Option.some.injEq] at hdec; subst hdec
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_ADDW (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        repeat skip_c_block hrel h10 h1513
        repeat (rw [sailM_run_let, sailM_ite_false]; rotate_left 1; (focus (simp [h1110, h1510, h65]; done)); rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)])
        rw [sailM_run_let, sailM_ite_true]
        · rw [sailM_bind_run (a := some (.C_ADDW (.Cregidx (Sail.BitVec.extractLsb h 9 7), .Cregidx (Sail.BitVec.extractLsb h 4 2)))) (σ₁ := σ)]
          · rfl
          · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
        · simp [h10, h1510, h65, encdec_creg_backwards_matches]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_addw _ _ _)
      rw [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9), fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
      exact expand_C_ADDW (Sail.BitVec.extractLsb h 9 7) (Sail.BitVec.extractLsb h 4 2)
    · simp at hdec

/-- Quadrant `1`, `funct3 = 5` (Sail: `C_J`). -/
theorem decode16_q1_f5 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 5)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b101#3 := extractLsb_eq_of_fld (by omega) hf3
  let imm : BitVec 11 :=
    ((((((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 8 8) +++
      Sail.BitVec.extractLsb h 10 9) +++ Sail.BitVec.extractLsb h 6 6) +++
      Sail.BitVec.extractLsb h 7 7) +++ Sail.BitVec.extractLsb h 2 2) +++
      Sail.BitVec.extractLsb h 11 11) +++ Sail.BitVec.extractLsb h 5 3
  have hsail : (ext_decode_compressed h).run σ = .ok (.C_J imm) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
    rw [sailM_run_let, sailM_ite_true]
    · rfl
    · simp [h10, h1513]
  have hwf : WellFormedInstr (Instr.jal (reg 0) (sext 12 21 (fld h.toNat 12 12 <<< 11 |||
      fld h.toNat 11 11 <<< 4 ||| fld h.toNat 10 9 <<< 8 ||| fld h.toNat 8 8 <<< 10 |||
      fld h.toNat 7 7 <<< 6 ||| fld h.toNat 6 6 <<< 7 ||| fld h.toNat 5 3 <<< 1 |||
      fld h.toNat 2 2 <<< 5))) := by
    simp only [WellFormedInstr, j_off_eq h]; exact sext_shl1_lsb0_21 imm
  refine decode16EquivAt_of_expand hwf hsail rfl rfl ?_ (InstrRel.jal _ _ hwf)
  rw [j_off_eq h]
  exact expand_C_J imm

/-- Quadrant `1`, `funct3 = 6` (Sail: `C_BEQZ`). -/
theorem decode16_q1_f6 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 6)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b110#3 := extractLsb_eq_of_fld (by omega) hf3
  let imm : BitVec 8 :=
    (((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 5) +++
      Sail.BitVec.extractLsb h 2 2) +++ Sail.BitVec.extractLsb h 11 10) +++
      Sail.BitVec.extractLsb h 4 3
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_BEQZ (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
    rw [sailM_run_let, sailM_ite_false]
    · rw [sailM_bind_run (a := some (.C_BEQZ (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_ite_true]
        · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
        · simp [h10, h1513, encdec_creg_backwards_matches]
    · simp [h1513]
  have hwf : WellFormedInstr (Instr.branch BrOp.beq (reg (fld h.toNat 9 7 + 8)) (reg 0)
      (sext 9 13 (fld h.toNat 12 12 <<< 8 ||| fld h.toNat 11 10 <<< 3 ||| fld h.toNat 6 5 <<< 6 |||
        fld h.toNat 4 3 <<< 1 ||| fld h.toNat 2 2 <<< 5))) := by
    simp only [WellFormedInstr, b_off_eq h]; exact sext_shl1_lsb0_13 imm
  refine decode16EquivAt_of_expand hwf hsail rfl rfl ?_ (InstrRel.branch_beq _ _ _ hwf)
  rw [b_off_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9)]
  exact expand_C_BEQZ imm (Sail.BitVec.extractLsb h 9 7)

/-- Quadrant `1`, `funct3 = 7` (Sail: `C_BNEZ`). -/
theorem decode16_q1_f7 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 1) (hf3 : fld h.toNat 15 13 = 7)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, show (7 == 6) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b01#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b111#3 := extractLsb_eq_of_fld (by omega) hf3
  let imm : BitVec 8 :=
    (((Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 5) +++
      Sail.BitVec.extractLsb h 2 2) +++ Sail.BitVec.extractLsb h 11 10) +++
      Sail.BitVec.extractLsb h 4 3
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_BNEZ (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_BNEZ (imm, .Cregidx (Sail.BitVec.extractLsb h 9 7)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]; rfl
    · simp [h10, h1513, encdec_creg_backwards_matches]
  have hwf : WellFormedInstr (Instr.branch BrOp.bne (reg (fld h.toNat 9 7 + 8)) (reg 0)
      (sext 9 13 (fld h.toNat 12 12 <<< 8 ||| fld h.toNat 11 10 <<< 3 ||| fld h.toNat 6 5 <<< 6 |||
        fld h.toNat 4 3 <<< 1 ||| fld h.toNat 2 2 <<< 5))) := by
    simp only [WellFormedInstr, b_off_eq h]; exact sext_shl1_lsb0_13 imm
  refine decode16EquivAt_of_expand hwf hsail rfl rfl ?_ (InstrRel.branch_bne _ _ _ hwf)
  rw [b_off_eq h, fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9)]
  exact expand_C_BNEZ imm (Sail.BitVec.extractLsb h 9 7)

private theorem uimm_lwsp_eq (h : BitVec 16) :
    (fld h.toNat 12 12 <<< 5 ||| fld h.toNat 6 4 <<< 2 ||| fld h.toNat 3 2 <<< 6) =
    ((Sail.BitVec.extractLsb h 3 2 +++ Sail.BitVec.extractLsb h 12 12) +++
      Sail.BitVec.extractLsb h 6 4).toNat <<< 2 := by
  let uimm : BitVec 6 :=
    (Sail.BitVec.extractLsb h 3 2 +++ Sail.BitVec.extractLsb h 12 12) +++
      Sail.BitVec.extractLsb h 6 4
  have hbv :
      ((Sail.BitVec.extractLsb h 12 12).setWidth 16 <<< 5 |||
       (Sail.BitVec.extractLsb h 6 4).setWidth 16 <<< 2 |||
       (Sail.BitVec.extractLsb h 3 2).setWidth 16 <<< 6) =
      uimm.setWidth 16 <<< 2 := by
    simp only [uimm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 12).toNat < 2 := (Sail.BitVec.extractLsb h 12 12).isLt
  have h64 : (Sail.BitVec.extractLsb h 6 4).toNat < 8 := (Sail.BitVec.extractLsb h 6 4).isLt
  have h32 : (Sail.BitVec.extractLsb h 3 2).toNat < 4 := (Sail.BitVec.extractLsb h 3 2).isLt
  have hu : uimm.toNat < 64 := uimm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 12 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 4 ≤ 6),
    fld_eq_extractLsb_toNat h (by omega : 2 ≤ 3)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem uimm_ldsp_eq (h : BitVec 16) :
    (fld h.toNat 12 12 <<< 5 ||| fld h.toNat 6 5 <<< 3 ||| fld h.toNat 4 2 <<< 6) =
    ((Sail.BitVec.extractLsb h 4 2 +++ Sail.BitVec.extractLsb h 12 12) +++
      Sail.BitVec.extractLsb h 6 5).toNat <<< 3 := by
  let uimm : BitVec 6 :=
    (Sail.BitVec.extractLsb h 4 2 +++ Sail.BitVec.extractLsb h 12 12) +++
      Sail.BitVec.extractLsb h 6 5
  have hbv :
      ((Sail.BitVec.extractLsb h 12 12).setWidth 16 <<< 5 |||
       (Sail.BitVec.extractLsb h 6 5).setWidth 16 <<< 3 |||
       (Sail.BitVec.extractLsb h 4 2).setWidth 16 <<< 6) =
      uimm.setWidth 16 <<< 3 := by
    simp only [uimm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h12 : (Sail.BitVec.extractLsb h 12 12).toNat < 2 := (Sail.BitVec.extractLsb h 12 12).isLt
  have h65 : (Sail.BitVec.extractLsb h 6 5).toNat < 4 := (Sail.BitVec.extractLsb h 6 5).isLt
  have h42 : (Sail.BitVec.extractLsb h 4 2).toNat < 8 := (Sail.BitVec.extractLsb h 4 2).isLt
  have hu : uimm.toNat < 64 := uimm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 12 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 5 ≤ 6),
    fld_eq_extractLsb_toNat h (by omega : 2 ≤ 4)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem uimm_swsp_eq (h : BitVec 16) :
    (fld h.toNat 12 9 <<< 2 ||| fld h.toNat 8 7 <<< 6) =
    (Sail.BitVec.extractLsb h 8 7 +++ Sail.BitVec.extractLsb h 12 9).toNat <<< 2 := by
  let uimm : BitVec 6 := Sail.BitVec.extractLsb h 8 7 +++ Sail.BitVec.extractLsb h 12 9
  have hbv :
      ((Sail.BitVec.extractLsb h 12 9).setWidth 16 <<< 2 |||
       (Sail.BitVec.extractLsb h 8 7).setWidth 16 <<< 6) =
      uimm.setWidth 16 <<< 2 := by
    simp only [uimm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h129 : (Sail.BitVec.extractLsb h 12 9).toNat < 16 := (Sail.BitVec.extractLsb h 12 9).isLt
  have h87 : (Sail.BitVec.extractLsb h 8 7).toNat < 4 := (Sail.BitVec.extractLsb h 8 7).isLt
  have hu : uimm.toNat < 64 := uimm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 9 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 7 ≤ 8)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem uimm_sdsp_eq (h : BitVec 16) :
    (fld h.toNat 12 10 <<< 3 ||| fld h.toNat 9 7 <<< 6) =
    (Sail.BitVec.extractLsb h 9 7 +++ Sail.BitVec.extractLsb h 12 10).toNat <<< 3 := by
  let uimm : BitVec 6 := Sail.BitVec.extractLsb h 9 7 +++ Sail.BitVec.extractLsb h 12 10
  have hbv :
      ((Sail.BitVec.extractLsb h 12 10).setWidth 16 <<< 3 |||
       (Sail.BitVec.extractLsb h 9 7).setWidth 16 <<< 6) =
      uimm.setWidth 16 <<< 3 := by
    simp only [uimm, Sail.BitVec.extractLsb]; bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have h1210 : (Sail.BitVec.extractLsb h 12 10).toNat < 8 := (Sail.BitVec.extractLsb h 12 10).isLt
  have h97 : (Sail.BitVec.extractLsb h 9 7).toNat < 8 := (Sail.BitVec.extractLsb h 9 7).isLt
  have hu : uimm.toNat < 64 := uimm.isLt
  simp only [fld_eq_extractLsb_toNat h (by omega : 10 ≤ 12),
    fld_eq_extractLsb_toNat h (by omega : 7 ≤ 9)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq] at hnat ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private theorem extract15_12_of_parts {h : BitVec 16} {f3 : BitVec 3} {b12 : BitVec 1}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = f3) (hb12 : Sail.BitVec.extractLsb h 12 12 = b12) :
    Sail.BitVec.extractLsb h 15 12 = f3 +++ b12 := by
  simp only [Sail.BitVec.extractLsb] at hf3 hb12 ⊢
  rw [← hf3, ← hb12]; bv_decide

private theorem extract15_7_of_parts {h : BitVec 16} {f3 : BitVec 3} {b12 : BitVec 1} {rd : BitVec 5}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = f3) (hb12 : Sail.BitVec.extractLsb h 12 12 = b12)
    (hrd : Sail.BitVec.extractLsb h 11 7 = rd) :
    Sail.BitVec.extractLsb h 15 7 = (f3 +++ b12) +++ rd := by
  simp only [Sail.BitVec.extractLsb] at hf3 hb12 hrd ⊢
  rw [← hf3, ← hb12, ← hrd]; bv_decide

private theorem extract6_0_of_parts {h : BitVec 16} {rs2 : BitVec 5} {q : BitVec 2}
    (hrs2 : Sail.BitVec.extractLsb h 6 2 = rs2) (hq : Sail.BitVec.extractLsb h 1 0 = q) :
    Sail.BitVec.extractLsb h 6 0 = rs2 +++ q := by
  simp only [Sail.BitVec.extractLsb] at hrs2 hq ⊢
  rw [← hrs2, ← hq]; bv_decide

private theorem extract6_0_ne_2 {h : BitVec 16} (hrs2 : Sail.BitVec.extractLsb h 6 2 ≠ 0#5) :
    (Sail.BitVec.extractLsb h 6 0 == 2#7) = false := by
  simp only [Sail.BitVec.extractLsb, beq_eq_false_iff_ne] at hrs2 ⊢
  intro heq; apply hrs2
  have : BitVec.extractLsb 6 2 h = BitVec.extractLsb 6 2 (BitVec.extractLsb 6 0 h) := by bv_decide
  rw [this, heq]; rfl

private theorem extract15_7_ne_288_of_b12 {h : BitVec 16} (hb : Sail.BitVec.extractLsb h 12 12 = 0#1) :
    (Sail.BitVec.extractLsb h 15 7 == 0b100100000#9) = false := by
  simp only [Sail.BitVec.extractLsb, beq_eq_false_iff_ne] at hb ⊢
  intro heq
  have : BitVec.extractLsb 12 12 h = BitVec.extractLsb 5 5 (BitVec.extractLsb 15 7 h) := by bv_decide
  rw [heq] at this; rw [hb] at this; exact absurd this (by decide)

private theorem extract15_7_ne_288_of_rd {h : BitVec 16} (hrd : Sail.BitVec.extractLsb h 11 7 ≠ 0#5) :
    (Sail.BitVec.extractLsb h 15 7 == 0b100100000#9) = false := by
  simp only [Sail.BitVec.extractLsb, beq_eq_false_iff_ne] at hrd ⊢
  intro heq; apply hrd
  have : BitVec.extractLsb 11 7 h = BitVec.extractLsb 4 0 (BitVec.extractLsb 15 7 h) := by bv_decide
  rw [this, heq]; rfl

private theorem h_eq_9002 {h : BitVec 16}
    (hf3 : Sail.BitVec.extractLsb h 15 13 = 0b100#3)
    (hb : Sail.BitVec.extractLsb h 12 12 = 1#1)
    (hrd : Sail.BitVec.extractLsb h 11 7 = 0#5)
    (hrs2 : Sail.BitVec.extractLsb h 6 2 = 0#5)
    (hq : Sail.BitVec.extractLsb h 1 0 = 0b10#2) :
    h = 0x9002#16 := by
  simp only [Sail.BitVec.extractLsb] at hf3 hb hrd hrs2 hq
  bv_decide

private theorem h_ne_9002_of_rs2 {h : BitVec 16} (hrs2 : Sail.BitVec.extractLsb h 6 2 ≠ 0#5) :
    (h == 0x9002#16) = false := by
  simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact hrs2 rfl

/-- Quadrant `2`, `funct3 = 0` (Sail: `C_SLLI`). -/
theorem decode16_q2_f0 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 0)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b000#3 := extractLsb_eq_of_fld (by omega) hf3
  let shamt : BitVec 6 := Sail.BitVec.extractLsb h 12 12 +++ Sail.BitVec.extractLsb h 6 2
  have hofNat6 : BitVec.ofNat 6 (fld h.toNat 12 12 <<< 5 ||| fld h.toNat 6 2) = shamt := by
    apply BitVec.eq_of_toNat_eq; simp [imm6_eq h]; rfl
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_SLLI (shamt, .Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_SLLI (shamt, .Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
        rfl
    · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
        LeanRV64D.Functions.not]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.shiftImm_slli _ _ _)
  rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, hofNat6]
  exact expand_C_SLLI shamt (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `2`, `funct3 = 1` (Sail: `C_FLDSP`). -/
theorem decode16_q2_f1 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 1)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b001#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 6 :=
    (Sail.BitVec.extractLsb h 4 2 +++ Sail.BitVec.extractLsb h 12 12) +++
      Sail.BitVec.extractLsb h 6 5
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_FLDSP (uimm, .Fregidx (Sail.BitVec.extractLsb h 11 7))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_FLDSP (uimm, .Fregidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zcd_run hrel)]
        rfl
    · simp [h10, h1513, encdec_freg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.fload_d _ _ _)
  rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, uimm_ldsp_eq h]
  exact expand_C_FLDSP uimm (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `2`, `funct3 = 2` (Sail: `C_LWSP`). -/
theorem decode16_q2_f2 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 2)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3] at hdec
  split at hdec
  · simp at hdec
  · rename_i hrd0
    simp only [Option.some.injEq] at hdec; subst hdec
    have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
    have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b010#3 := extractLsb_eq_of_fld (by omega) hf3
    have hrd : Sail.BitVec.extractLsb h 11 7 ≠ 0#5 := by
      intro heq; apply hrd0
      simp [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 11), heq]
    let uimm : BitVec 6 :=
      (Sail.BitVec.extractLsb h 3 2 +++ Sail.BitVec.extractLsb h 12 12) +++
        Sail.BitVec.extractLsb h 6 4
    have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_LWSP (uimm, .Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      repeat skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_ite_true]
      · rw [sailM_bind_run (a := some (.C_LWSP (uimm, .Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
        · rfl
        · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
          rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
          rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
          rw [sailM_ite_true]
          · rfl
          · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrd]
      · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
          LeanRV64D.Functions.not]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.load_lw _ _ _)
    rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, uimm_lwsp_eq h]
    exact expand_C_LWSP uimm (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `2`, `funct3 = 3` (Sail: `C_LDSP`). -/
theorem decode16_q2_f3 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 3)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3] at hdec
  split at hdec
  · simp at hdec
  · rename_i hrd0
    simp only [Option.some.injEq] at hdec; subst hdec
    have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
    have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b011#3 := extractLsb_eq_of_fld (by omega) hf3
    have hrd : Sail.BitVec.extractLsb h 11 7 ≠ 0#5 := by
      intro heq; apply hrd0
      simp [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 11), heq]
    let uimm : BitVec 6 :=
      (Sail.BitVec.extractLsb h 4 2 +++ Sail.BitVec.extractLsb h 12 12) +++
        Sail.BitVec.extractLsb h 6 5
    have hsail : (ext_decode_compressed h).run σ =
        .ok (.C_LDSP (uimm, .Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
      unfold ext_decode_compressed encdec_compressed_backwards
      repeat skip_c_block hrel h10 h1513
      rw [sailM_run_let, sailM_ite_true]
      · rw [sailM_bind_run (a := some (.C_LDSP (uimm, .Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
        · rfl
        · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
          rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
          rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
          rw [sailM_ite_true]
          · rfl
          · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrd,
              LeanRV64D.Functions.xlen]
      · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
          LeanRV64D.Functions.not]
    refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.load_ld _ _ _)
    rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, uimm_ldsp_eq h]
    exact expand_C_LDSP uimm (Sail.BitVec.extractLsb h 11 7)

/-- Quadrant `2`, `funct3 = 4` (Sail: `C_NTL, C_JR, C_JALR, C_MV, C_EBREAK, C_ADD`). -/
theorem decode16_q2_f4 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 4)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3] at hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b100#3 := extractLsb_eq_of_fld (by omega) hf3
  split at hdec
  · rename_i hb12
    have hb : Sail.BitVec.extractLsb h 12 12 = 0#1 := extractLsb_eq_of_fld (by omega) (beq_iff_eq.mp hb12)
    have h1512 : Sail.BitVec.extractLsb h 15 12 = 0b1000#4 := extract15_12_of_parts h1513 hb
    split at hdec
    · rename_i hrs2_0
      have hrs2 : Sail.BitVec.extractLsb h 6 2 = 0#5 :=
        extractLsb_eq_of_fld (by omega) (beq_iff_eq.mp hrs2_0)
      have h60 : Sail.BitVec.extractLsb h 6 0 = 2#7 := extract6_0_of_parts hrs2 h10
      split at hdec
      · simp at hdec
      · rename_i hrd0
        have hrd : Sail.BitVec.extractLsb h 11 7 ≠ 0#5 := by
          intro heq; apply hrd0; simp [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 11), heq]
        simp only [Option.some.injEq] at hdec; subst hdec
        have hsail : (ext_decode_compressed h).run σ =
            .ok (.C_JR (.Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
          unfold ext_decode_compressed encdec_compressed_backwards
          rw [sailM_run_let, sailM_run_let, sailM_ite_false]
          · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
            repeat skip_c_block hrel h10 h1513
            rw [sailM_run_let, sailM_ite_true]
            · rw [sailM_bind_run (a := some (.C_JR (.Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
              · rfl
              · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                rw [sailM_ite_true]
                · rfl
                · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrd]
            · simp [h1512, h60, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
                LeanRV64D.Functions.not]
          · simp [extract15_7_ne_288_of_b12 hb]
        refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.jalr _ _ _)
        rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl]
        exact expand_C_JR (Sail.BitVec.extractLsb h 11 7)
    · rename_i hrs2_0
      have hrs2 : Sail.BitVec.extractLsb h 6 2 ≠ 0#5 := by
        intro heq; apply hrs2_0; simp [fld_eq_extractLsb_toNat h (by omega : 2 ≤ 6), heq]
      simp only [Option.some.injEq] at hdec; subst hdec
      have hsail : (ext_decode_compressed h).run σ =
          .ok (.C_MV (.Regidx (Sail.BitVec.extractLsb h 11 7), .Regidx (Sail.BitVec.extractLsb h 6 2))) σ := by
        unfold ext_decode_compressed encdec_compressed_backwards
        rw [sailM_run_let, sailM_run_let, sailM_ite_false]
        · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
          repeat skip_c_block hrel h10 h1513
          -- skip C_JR (h[6:0] != 2) and C_JALR (h[15:12] = 8 != 9)
          rw [sailM_run_let, sailM_ite_false]
          · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
            rw [sailM_run_let, sailM_ite_false]
            · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
              rw [sailM_run_let, sailM_ite_true]
              · rw [sailM_bind_run (a := some (.C_MV (.Regidx (Sail.BitVec.extractLsb h 11 7),
                      .Regidx (Sail.BitVec.extractLsb h 6 2)))) (σ₁ := σ)]
                · rfl
                · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
                  rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
                  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                  rw [sailM_ite_true]
                  · rfl
                  · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrs2]
              · simp [h10, h1512, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
                  LeanRV64D.Functions.not]
            · simp [h1512]
          · simp [extract6_0_ne_2 hrs2]
        · simp [extract15_7_ne_288_of_b12 hb]
      refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_add _ _ _)
      rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl]
      exact expand_C_MV (Sail.BitVec.extractLsb h 11 7) (Sail.BitVec.extractLsb h 6 2)
  · rename_i hb12
    have hb1 : fld h.toNat 12 12 = 1 := by
      have hlt : fld h.toNat 12 12 < 2 := by
        rw [fld_eq_extractLsb_toNat h (by omega : 12 ≤ 12)]; exact (Sail.BitVec.extractLsb h 12 12).isLt
      have hne : fld h.toNat 12 12 ≠ 0 := by simpa [beq_iff_eq] using hb12
      omega
    have hb : Sail.BitVec.extractLsb h 12 12 = 1#1 := extractLsb_eq_of_fld (by omega) hb1
    have h1512 : Sail.BitVec.extractLsb h 15 12 = 0b1001#4 := extract15_12_of_parts h1513 hb
    split at hdec
    · rename_i hrs2_0
      have hrs2 : Sail.BitVec.extractLsb h 6 2 = 0#5 :=
        extractLsb_eq_of_fld (by omega) (beq_iff_eq.mp hrs2_0)
      have h60 : Sail.BitVec.extractLsb h 6 0 = 2#7 := extract6_0_of_parts hrs2 h10
      split at hdec
      · rename_i hrd0
        have hrd : Sail.BitVec.extractLsb h 11 7 = 0#5 :=
          extractLsb_eq_of_fld (by omega) (beq_iff_eq.mp hrd0)
        simp only [Option.some.injEq] at hdec; subst hdec
        have h9002 : h = 0x9002#16 := h_eq_9002 h1513 hb hrd hrs2 h10
        have hsail : (ext_decode_compressed h).run σ = .ok (.C_EBREAK ()) σ := by
          unfold ext_decode_compressed encdec_compressed_backwards
          rw [sailM_run_let, sailM_run_let, sailM_ite_false]
          · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
            repeat skip_c_block hrel h10 h1513
            -- skip C_JR (h[15:12] = 9 != 8)
            rw [sailM_run_let, sailM_ite_false]
            · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
              -- C_JALR matches outer guard, returns none because rs1 == zreg
              rw [sailM_run_let, sailM_ite_true]
              · rw [sailM_bind_none]
                · -- skip C_MV (h[15:12] = 9 != 8)
                  rw [sailM_run_let, sailM_ite_false]
                  · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
                    -- C_EBREAK matches!
                    rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                    rw [sailM_run_let, sailM_ite_true]
                    · rfl
                    · simp [h9002]
                  · simp [h1512]
                · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
                  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                  rw [sailM_ite_false]
                  · rfl
                  · simp [hrd, zreg, zero_extend, Sail.BitVec.zeroExtend]; rfl
              · simp [h1512, h60, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
                  LeanRV64D.Functions.not]
            · simp [h1512]
          · simp [hrs2, encdec_ntl_backwards_matches]
        exact decode16EquivAt_of_expand trivial hsail rfl rfl expand_C_EBREAK InstrRel.ebreak
      · rename_i hrd0
        have hrd : Sail.BitVec.extractLsb h 11 7 ≠ 0#5 := by
          intro heq; apply hrd0; simp [fld_eq_extractLsb_toNat h (by omega : 7 ≤ 11), heq]
        simp only [Option.some.injEq] at hdec; subst hdec
        have hsail : (ext_decode_compressed h).run σ =
            .ok (.C_JALR (.Regidx (Sail.BitVec.extractLsb h 11 7))) σ := by
          unfold ext_decode_compressed encdec_compressed_backwards
          rw [sailM_run_let, sailM_run_let, sailM_ite_false]
          · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
            repeat skip_c_block hrel h10 h1513
            -- skip C_JR (h[15:12] = 9 != 8)
            rw [sailM_run_let, sailM_ite_false]
            · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
              rw [sailM_run_let, sailM_ite_true]
              · rw [sailM_bind_run (a := some (.C_JALR (.Regidx (Sail.BitVec.extractLsb h 11 7)))) (σ₁ := σ)]
                · rfl
                · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
                  rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                  rw [sailM_ite_true]
                  · rfl
                  · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrd]
              · simp [h1512, h60, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
                  LeanRV64D.Functions.not]
            · simp [h1512]
          · simp [hrs2, encdec_ntl_backwards_matches]
        refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.jalr _ _ _)
        rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl]
        exact expand_C_JALR (Sail.BitVec.extractLsb h 11 7)
    · rename_i hrs2_0
      have hrs2 : Sail.BitVec.extractLsb h 6 2 ≠ 0#5 := by
        intro heq; apply hrs2_0; simp [fld_eq_extractLsb_toNat h (by omega : 2 ≤ 6), heq]
      simp only [Option.some.injEq] at hdec; subst hdec
      by_cases hntl : Sail.BitVec.extractLsb h 11 7 = 0#5 ∧
          encdec_ntl_backwards_matches (Sail.BitVec.extractLsb h 6 2) = true
      · rcases hntl with ⟨hrd, hm⟩
        have h157 : Sail.BitVec.extractLsb h 15 7 = 0b100100000#9 :=
          extract15_7_of_parts h1513 hb hrd
        have hrs2_cases : Sail.BitVec.extractLsb h 6 2 = 2#5 ∨ Sail.BitVec.extractLsb h 6 2 = 3#5 ∨
            Sail.BitVec.extractLsb h 6 2 = 4#5 ∨ Sail.BitVec.extractLsb h 6 2 = 5#5 := by
          unfold encdec_ntl_backwards_matches at hm
          split at hm <;> simp_all
        rcases hrs2_cases with h2 | h3 | h4 | h5
        · have hsail : (ext_decode_compressed h).run σ = .ok (.C_NTL .NTL_P1) σ := by
            unfold ext_decode_compressed encdec_compressed_backwards
            rw [sailM_run_let, sailM_run_let, sailM_ite_true]
            · rw [sailM_bind_run (a := some (.C_NTL .NTL_P1)) (σ₁ := σ)]
              · rfl
              · rw [sailM_run_let, h2]
                rw [sailM_bind_run _ _ _ (by simp [encdec_ntl_backwards] : (encdec_ntl_backwards 2#5).run σ = .ok .NTL_P1 σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintntl_run σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                rfl
            · simp [h10, h157, h2, encdec_ntl_backwards_matches]
          refine ⟨trivial, .C_NTL .NTL_P1, hsail, Or.inr ?_⟩
          rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl, hrd, h2]
          exact InstrRel.op_add_via_C_NTL_NTL_P1
        · have hsail : (ext_decode_compressed h).run σ = .ok (.C_NTL .NTL_PALL) σ := by
            unfold ext_decode_compressed encdec_compressed_backwards
            rw [sailM_run_let, sailM_run_let, sailM_ite_true]
            · rw [sailM_bind_run (a := some (.C_NTL .NTL_PALL)) (σ₁ := σ)]
              · rfl
              · rw [sailM_run_let, h3]
                rw [sailM_bind_run _ _ _ (by simp [encdec_ntl_backwards] : (encdec_ntl_backwards 3#5).run σ = .ok .NTL_PALL σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintntl_run σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                rfl
            · simp [h10, h157, h3, encdec_ntl_backwards_matches]
          refine ⟨trivial, .C_NTL .NTL_PALL, hsail, Or.inr ?_⟩
          rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl, hrd, h3]
          exact InstrRel.op_add_via_C_NTL_NTL_PALL
        · have hsail : (ext_decode_compressed h).run σ = .ok (.C_NTL .NTL_S1) σ := by
            unfold ext_decode_compressed encdec_compressed_backwards
            rw [sailM_run_let, sailM_run_let, sailM_ite_true]
            · rw [sailM_bind_run (a := some (.C_NTL .NTL_S1)) (σ₁ := σ)]
              · rfl
              · rw [sailM_run_let, h4]
                rw [sailM_bind_run _ _ _ (by simp [encdec_ntl_backwards] : (encdec_ntl_backwards 4#5).run σ = .ok .NTL_S1 σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintntl_run σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                rfl
            · simp [h10, h157, h4, encdec_ntl_backwards_matches]
          refine ⟨trivial, .C_NTL .NTL_S1, hsail, Or.inr ?_⟩
          rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl, hrd, h4]
          exact InstrRel.op_add_via_C_NTL_NTL_S1
        · have hsail : (ext_decode_compressed h).run σ = .ok (.C_NTL .NTL_ALL) σ := by
            unfold ext_decode_compressed encdec_compressed_backwards
            rw [sailM_run_let, sailM_run_let, sailM_ite_true]
            · rw [sailM_bind_run (a := some (.C_NTL .NTL_ALL)) (σ₁ := σ)]
              · rfl
              · rw [sailM_run_let, h5]
                rw [sailM_bind_run _ _ _ (by simp [encdec_ntl_backwards] : (encdec_ntl_backwards 5#5).run σ = .ok .NTL_ALL σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zihintntl_run σ)]
                rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                rfl
            · simp [h10, h157, h5, encdec_ntl_backwards_matches]
          refine ⟨trivial, .C_NTL .NTL_ALL, hsail, Or.inr ?_⟩
          rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl, hrd, h5]
          exact InstrRel.op_add_via_C_NTL_NTL_ALL
      · have hntl_guard :
            ((encdec_ntl_backwards_matches (Sail.BitVec.extractLsb h 6 2)) &&
              ((Sail.BitVec.extractLsb h 15 7 == 0b100100000#9) &&
                (Sail.BitVec.extractLsb h 1 0 == 0b10#2))) = false := by
          by_cases hrd : Sail.BitVec.extractLsb h 11 7 = 0#5
          · have hm : encdec_ntl_backwards_matches (Sail.BitVec.extractLsb h 6 2) = false := by
              cases hbv : encdec_ntl_backwards_matches (Sail.BitVec.extractLsb h 6 2)
              · rfl
              · exact absurd ⟨hrd, hbv⟩ hntl
            simp [hm]
          · simp [extract15_7_ne_288_of_rd hrd]
        have hsail : (ext_decode_compressed h).run σ =
            .ok (.C_ADD (.Regidx (Sail.BitVec.extractLsb h 11 7), .Regidx (Sail.BitVec.extractLsb h 6 2))) σ := by
          unfold ext_decode_compressed encdec_compressed_backwards
          rw [sailM_run_let, sailM_run_let, sailM_ite_false]
          · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
            repeat skip_c_block hrel h10 h1513
            -- skip C_JR, C_JALR, C_MV
            rw [sailM_run_let, sailM_ite_false]
            · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
              rw [sailM_run_let, sailM_ite_false]
              · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
                rw [sailM_run_let, sailM_ite_false]
                · rw [sailM_bind_run _ _ _ (sailM_pure_run none σ)]
                  -- Block 30: C_EBREAK fails (h != 0x9002), else is C_ADD!
                  rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                  rw [sailM_run_let, sailM_ite_false]
                  · rw [sailM_bind_run (a := some (.C_ADD (.Regidx (Sail.BitVec.extractLsb h 11 7),
                          .Regidx (Sail.BitVec.extractLsb h 6 2)))) (σ₁ := σ)]
                    · rfl
                    · rw [sailM_ite_true]
                      · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
                        rw [sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
                        rw [sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
                        rw [sailM_ite_true]
                        · rfl
                        · simp [zreg, zero_extend, Sail.BitVec.zeroExtend, regidx_bne_true hrs2]
                      · simp [h10, h1512, encdec_reg_backwards_matches,
                          LeanRV64D.Functions.base_E_enabled, LeanRV64D.Functions.not]
                  · simp [h_ne_9002_of_rs2 hrs2]
                · simp [h1512]
              · simp [extract6_0_ne_2 hrs2]
            · simp [h1512]
          · exact hntl_guard
        refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.op_add _ _ _)
        rw [reg_extractLsb_eq h (by omega : 7 ≤ 11) rfl, reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl]
        exact expand_C_ADD (Sail.BitVec.extractLsb h 11 7) (Sail.BitVec.extractLsb h 6 2)

/-- Quadrant `2`, `funct3 = 5` (Sail: `C_FSDSP`). -/
theorem decode16_q2_f5 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 5)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b101#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 6 := Sail.BitVec.extractLsb h 9 7 +++ Sail.BitVec.extractLsb h 12 10
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_FSDSP (uimm, .Fregidx (Sail.BitVec.extractLsb h 6 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_FSDSP (uimm, .Fregidx (Sail.BitVec.extractLsb h 6 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zcd_run hrel)]
        rfl
    · simp [h10, h1513, encdec_freg_backwards_matches]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.fstore_d _ _ _)
  rw [reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl, uimm_sdsp_eq h]
  exact expand_C_FSDSP uimm (Sail.BitVec.extractLsb h 6 2)

/-- Quadrant `2`, `funct3 = 6` (Sail: `C_SWSP`). -/
theorem decode16_q2_f6 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 6)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b110#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 6 := Sail.BitVec.extractLsb h 8 7 +++ Sail.BitVec.extractLsb h 12 9
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_SWSP (uimm, .Regidx (Sail.BitVec.extractLsb h 6 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_SWSP (uimm, .Regidx (Sail.BitVec.extractLsb h 6 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rfl
    · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
        LeanRV64D.Functions.not]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.store_sw _ _ _)
  rw [reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl, uimm_swsp_eq h]
  exact expand_C_SWSP uimm (Sail.BitVec.extractLsb h 6 2)

/-- Quadrant `2`, `funct3 = 7` (Sail: `C_SDSP`). -/
theorem decode16_q2_f7 (h : BitVec 16) (ui : Instr)
    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)
    (hq : fld h.toNat 1 0 = 2) (hf3 : fld h.toNat 15 13 = 7)
    (hdec : decode16 h = some ui) :
    Decode16EquivAt h ui σ := by
  let _ := hplat
  simp only [decode16, hq, hf3, Option.some.injEq] at hdec
  subst hdec
  have h10 : Sail.BitVec.extractLsb h 1 0 = 0b10#2 := extractLsb_eq_of_fld (by omega) hq
  have h1513 : Sail.BitVec.extractLsb h 15 13 = 0b111#3 := extractLsb_eq_of_fld (by omega) hf3
  let uimm : BitVec 6 := Sail.BitVec.extractLsb h 9 7 +++ Sail.BitVec.extractLsb h 12 10
  have hsail : (ext_decode_compressed h).run σ =
      .ok (.C_SDSP (uimm, .Regidx (Sail.BitVec.extractLsb h 6 2))) σ := by
    unfold ext_decode_compressed encdec_compressed_backwards
    repeat skip_c_block hrel h10 h1513
    rw [sailM_run_let, sailM_ite_true]
    · rw [sailM_bind_run (a := some (.C_SDSP (uimm, .Regidx (Sail.BitVec.extractLsb h 6 2)))) (σ₁ := σ)]
      · rfl
      · rw [sailM_run_let, sailM_bind_run _ _ _ (encdec_reg_backwards_run _ σ)]
        rw [sailM_run_let, sailM_bind_run _ _ _ (currentlyEnabled_Zca_run hrel)]
        rw [sailM_bind_run _ _ _ (sailM_pure_run _ _)]
        rfl
    · simp [h10, h1513, encdec_reg_backwards_matches, LeanRV64D.Functions.base_E_enabled,
        LeanRV64D.Functions.not]
  refine decode16EquivAt_of_expand trivial hsail rfl rfl ?_ (InstrRel.store_sd _ _ _)
  rw [reg_extractLsb_eq h (by omega : 2 ≤ 6) rfl, uimm_sdsp_eq h]
  exact expand_C_SDSP uimm (Sail.BitVec.extractLsb h 6 2)

end RV64.User.SailEquiv
