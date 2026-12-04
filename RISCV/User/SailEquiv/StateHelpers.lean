import RISCV.User.SailEquiv.Spec
import RISCV.User.SailEquiv.Base
import RISCV.Skeleton

/-!
# `StateRel` preservation and `ExecEquiv` lifting helpers

Provides reusable lemmas for stepping Sail's `SailM` state under `StateRel`, preserving `StateRel`
across `writeReg .nextPC`, `tick_pc`, and `wX_bits`, general `ExecEquiv` introduction rules
(`execEquiv_of_retire`, `execEquiv_of_executeAs`, `execEquiv_of_illegal`, etc.), and lifting
monadic skeletons (`skeleton_unary`, `skeleton_binary`, `skeleton_utype_lui`,
`skeleton_utype_auipc`) directly into `ExecEquiv`.
-/

noncomputable section

namespace RV64.User.SailEquiv

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D.Defs
open LeanRV64D.Functions
open RV64.User

/-! ## Low-level `SailM` execution lemmas -/

/-- Pre-generate `LeanRV64D.Defs.Register.enumToBitVec` in a shared ancestor module so
downstream `bv_decide` calls in independent modules do not collide on import. -/
private theorem _register_enumToBitVec (r : Register) : r = r := by bv_decide

theorem sailM_pure_run {α : Type} (a : α) (σ : SailState) :
    (pure a : SailM α).run σ = .ok a σ := rfl

theorem sailM_bind_run {α β : Type} (m : SailM α) (f : α → SailM β) (σ : SailState)
    {a : α} {σ₁ : SailState} (hm : m.run σ = .ok a σ₁) :
    (m >>= f).run σ = (f a).run σ₁ := by
  simp only [EStateM.run, bind, EStateM.bind] at hm ⊢
  rw [hm]

theorem sailM_readReg_run (r : Register) (σ : SailState)
    {v : RegisterType r} (hv : σ.regs.get? r = some v) :
    (LeanRV64D.readReg r).run σ = .ok v σ := by
  simp [LeanRV64D.readReg, PreSail.readReg, EStateM.run, get, getThe, MonadStateOf.get,
    EStateM.get, bind, EStateM.bind, hv, pure, EStateM.pure]

/-- State after writing `v` to register `r` in `σ`. -/
def setSailReg (σ : SailState) (r : Register) (v : RegisterType r) : SailState :=
  { σ with regs := σ.regs.insert r v }

theorem sailM_writeReg_run (r : Register) (v : RegisterType r) (σ : SailState) :
    (LeanRV64D.writeReg r v).run σ = .ok () (setSailReg σ r v) := rfl

theorem setSailReg_get?_self (σ : SailState) (r : Register) (v : RegisterType r) :
    (setSailReg σ r v).regs.get? r = some v := by
  simp [setSailReg]

theorem setSailReg_get?_ne (σ : SailState) (r r' : Register) (v : RegisterType r)
    (hne : r ≠ r') :
    (setSailReg σ r v).regs.get? r' = σ.regs.get? r' := by
  simp [setSailReg, Std.ExtDHashMap.get?_insert, beq_eq_false_iff_ne.mpr hne]

theorem setSailReg_isSome (σ : SailState) (r r' : Register) (v : RegisterType r)
    (h : (σ.regs.get? r').isSome = true) :
    ((setSailReg σ r v).regs.get? r').isSome = true := by
  by_cases heq : r = r'
  · subst heq; simp [setSailReg]
  · rw [setSailReg_get?_ne σ r r' v heq]; exact h

/-! ## `Register` indexing helpers for `x1..x31` and `f0..f31` -/

/-- Map a non-zero `Nat` register index to its Sail integer `Register` (`x1..x31`). -/
def xRegOfNat : Nat → Register
  | 1  => .x1  | 2  => .x2  | 3  => .x3  | 4  => .x4
  | 5  => .x5  | 6  => .x6  | 7  => .x7  | 8  => .x8
  | 9  => .x9  | 10 => .x10 | 11 => .x11 | 12 => .x12
  | 13 => .x13 | 14 => .x14 | 15 => .x15 | 16 => .x16
  | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20
  | 21 => .x21 | 22 => .x22 | 23 => .x23 | 24 => .x24
  | 25 => .x25 | 26 => .x26 | 27 => .x27 | 28 => .x28
  | 29 => .x29 | 30 => .x30 | 31 => .x31
  | _  => .x1

/-- Map a non-zero 5-bit register index to its Sail integer `Register` (`x1..x31`). -/
def xRegOf (i : BitVec 5) : Register := xRegOfNat i.toNat

/-- Map a `Nat` register index to its Sail floating-point `Register` (`f0..f31`). -/
def fRegOfNat : Nat → Register
  | 0  => .f0  | 1  => .f1  | 2  => .f2  | 3  => .f3
  | 4  => .f4  | 5  => .f5  | 6  => .f6  | 7  => .f7
  | 8  => .f8  | 9  => .f9  | 10 => .f10 | 11 => .f11
  | 12 => .f12 | 13 => .f13 | 14 => .f14 | 15 => .f15
  | 16 => .f16 | 17 => .f17 | 18 => .f18 | 19 => .f19
  | 20 => .f20 | 21 => .f21 | 22 => .f22 | 23 => .f23
  | 24 => .f24 | 25 => .f25 | 26 => .f26 | 27 => .f27
  | 28 => .f28 | 29 => .f29 | 30 => .f30 | 31 => .f31
  | _  => .f0

/-- Map a 5-bit register index to its Sail floating-point `Register` (`f0..f31`). -/
def fRegOf (i : BitVec 5) : Register := fRegOfNat i.toNat

/-- Is `r` one of the 31 architectural integer registers `x1..x31`? -/
def isXReg : Register → Bool
  | .x1 | .x2 | .x3 | .x4 | .x5 | .x6 | .x7 | .x8 | .x9 | .x10
  | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x18 | .x19 | .x20
  | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 | .x28 | .x29 | .x30
  | .x31 => true
  | _ => false

/-- Is `r` one of the 32 architectural floating-point registers `f0..f31`? -/
def isFReg : Register → Bool
  | .f0 | .f1 | .f2 | .f3 | .f4 | .f5 | .f6 | .f7 | .f8 | .f9 | .f10
  | .f11 | .f12 | .f13 | .f14 | .f15 | .f16 | .f17 | .f18 | .f19 | .f20
  | .f21 | .f22 | .f23 | .f24 | .f25 | .f26 | .f27 | .f28 | .f29 | .f30
  | .f31 => true
  | _ => false

private theorem bv5_cases (i : BitVec 5) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 6#5 ∨ i = 7#5 ∨
    i = 8#5 ∨ i = 9#5 ∨ i = 10#5 ∨ i = 11#5 ∨ i = 12#5 ∨ i = 13#5 ∨ i = 14#5 ∨ i = 15#5 ∨
    i = 16#5 ∨ i = 17#5 ∨ i = 18#5 ∨ i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨
    i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by
  bv_decide

theorem isXReg_xRegOf (i : BitVec 5) : isXReg (xRegOf i) = true := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem isFReg_xRegOf (i : BitVec 5) : isFReg (xRegOf i) = false := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem isFReg_fRegOf (i : BitVec 5) : isFReg (fRegOf i) = true := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem xRegOf_ne_of_ne {i j : BitVec 5} (hi : i ≠ 0#5) (hj : j ≠ 0#5) (hne : i ≠ j) :
    xRegOf i ≠ xRegOf j := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  all_goals (
    rcases bv5_cases j with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hj | exact absurd rfl hne | decide)

theorem xRegOf_type (i : BitVec 5) : RegisterType (xRegOf i) = BitVec 64 := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fRegOf_type (i : BitVec 5) : RegisterType (fRegOf i) = BitVec (if (true : Bool) then 8 else 4 * 8) := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem rX_bits_zero (σ : SailState) :
    (rX_bits (.Regidx 0#5)).run σ = .ok 0#64 σ := rfl

private theorem readReg_run_match (r : Register) (σ : SailState) :
    (LeanRV64D.readReg r).run σ =
      match σ.regs.get? r with
      | some v => EStateM.Result.ok v σ
      | none   => EStateM.Result.error Sail.Error.Unreachable σ := by
  cases h : σ.regs.get? r with
  | some v => exact sailM_readReg_run r σ h
  | none =>
    simp [LeanRV64D.readReg, PreSail.readReg, EStateM.run, get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, h, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

set_option maxHeartbeats 400000 in
theorem rX_bits_ne_zero (i : BitVec 5) (hi : i ≠ 0#5) (σ : SailState) :
    (rX_bits (.Regidx i)).run σ =
      match σ.regs.get? (xRegOf i) with
      | some v => EStateM.Result.ok (cast (xRegOf_type i) v) σ
      | none   => EStateM.Result.error Sail.Error.Unreachable σ := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  all_goals (
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, xRegOf, xRegOfNat]
    rw [readReg_run_match]
    cases σ.regs.get? _ <;> rfl)

set_option maxHeartbeats 400000 in
theorem rF_bits_eq (i : BitVec 5) (σ : SailState) :
    (rF_bits (.Fregidx i)).run σ =
      match σ.regs.get? (fRegOf i) with
      | some v => EStateM.Result.ok (cast (fRegOf_type i) v) σ
      | none   => EStateM.Result.error Sail.Error.Unreachable σ := by
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    simp [rF_bits, rF, Sail.BitVec.toNatInt, hartSupports, LeanRV64D.assert, PreSail.assert,
      fregval_from_freg, fRegOf, fRegOfNat]
    rw [readReg_run_match]
    cases σ.regs.get? _ <;> rfl)

theorem rX_bits_setSailReg_of_ne (σ : SailState) (r : Register) (v : RegisterType r)
    (i : BitVec 5) (hne : i ≠ 0#5 → r ≠ xRegOf i) {val : BitVec 64}
    (hr : (rX_bits (.Regidx i)).run σ = .ok val σ) :
    (rX_bits (.Regidx i)).run (setSailReg σ r v) = .ok val (setSailReg σ r v) := by
  by_cases hi : i = 0#5
  · subst hi; rw [rX_bits_zero] at hr ⊢; cases hr; rfl
  · rw [rX_bits_ne_zero i hi] at hr ⊢
    rw [setSailReg_get?_ne σ r (xRegOf i) v (hne hi)]
    cases hget : σ.regs.get? (xRegOf i) <;> simp_all

theorem rX_bits_setSailReg_of_not_isXReg (σ : SailState) (r : Register) (v : RegisterType r)
    (hnot : isXReg r = false) (i : BitVec 5) {val : BitVec 64}
    (hr : (rX_bits (.Regidx i)).run σ = .ok val σ) :
    (rX_bits (.Regidx i)).run (setSailReg σ r v) = .ok val (setSailReg σ r v) :=
  rX_bits_setSailReg_of_ne σ r v i (fun _ h => by
    have := isXReg_xRegOf i; rw [← h, hnot] at this; exact Bool.noConfusion this) hr

theorem rF_bits_setSailReg_of_not_isFReg (σ : SailState) (r : Register) (v : RegisterType r)
    (hnot : isFReg r = false) (i : BitVec 5) {val : BitVec (if (true : Bool) then 8 else 4 * 8)}
    (hr : (rF_bits (.Fregidx i)).run σ = .ok val σ) :
    (rF_bits (.Fregidx i)).run (setSailReg σ r v) = .ok val (setSailReg σ r v) := by
  rw [rF_bits_eq i] at hr ⊢
  have hne : r ≠ fRegOf i := fun h => by
    have := isFReg_fRegOf i; rw [← h, hnot] at this; exact Bool.noConfusion this
  rw [setSailReg_get?_ne σ r (fRegOf i) v hne]
  cases hget : σ.regs.get? (fRegOf i) <;> simp_all

/-! ## `StateRel` preservation under `nextPC`, `PC` (`tick_pc`), and `wX_bits` -/

theorem StateRel.setSailReg_nextPC {u : State} {σ : SailState} (h : StateRel u σ) (npc : BitVec 64) :
    StateRel u (setSailReg σ .nextPC npc) where
  regs_populated r := setSailReg_isSome σ .nextPC r npc (h.regs_populated r)
  pc_eq          := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.pc_eq
  pc_aligned     := h.pc_aligned
  xreg_eq i      := rX_bits_setSailReg_of_not_isXReg σ .nextPC npc rfl i (h.xreg_eq i)
  freg_eq i      := rF_bits_setSailReg_of_not_isFReg σ .nextPC npc rfl i (h.freg_eq i)
  fcsr_eq        := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.fcsr_eq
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

theorem StateRel.setSailReg_PC {u : State} {σ : SailState} (h : StateRel u σ) (pc' : BitVec 64)
    (halign : pc'.extractLsb' 0 1 = 0#1) :
    StateRel { u with pc := pc' } (setSailReg σ .PC pc') where
  regs_populated r := setSailReg_isSome σ .PC r pc' (h.regs_populated r)
  pc_eq          := setSailReg_get?_self σ .PC pc'
  pc_aligned     := halign
  xreg_eq i      := rX_bits_setSailReg_of_not_isXReg σ .PC pc' rfl i (h.xreg_eq i)
  freg_eq i      := rF_bits_setSailReg_of_not_isFReg σ .PC pc' rfl i (h.freg_eq i)
  fcsr_eq        := by rw [setSailReg_get?_ne _ _ _ _ (by decide)]; exact h.fcsr_eq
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

theorem tick_pc_run {σ : SailState} {npc : BitVec 64} (hnpc : σ.regs.get? .nextPC = some npc) :
    (tick_pc ()).run σ = .ok () (setSailReg σ .PC npc) := by
  unfold tick_pc
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .nextPC σ hnpc)]
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .PC npc σ)]
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC _ (setSailReg_get?_self σ .PC npc))]
  rfl

theorem next_pc_aligned {pc len : BitVec 64}
    (hpc : pc.extractLsb' 0 1 = 0#1) (hlen : ValidInstrLen len) :
    (pc + len).extractLsb' 0 1 = 0#1 := by
  rcases hlen with rfl | rfl <;> bv_decide

private theorem reg_name_forwards_ok (r : regidx) (σ : SailState) :
    ∃ s, (reg_name_forwards r).run σ = .ok s σ := by
  rcases r with ⟨i⟩
  change ∃ s, (reg_name_forwards (.Regidx (i : BitVec 5))).run σ = .ok s σ
  rcases bv5_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

private theorem xreg_write_callback_run (r : regidx) (v : BitVec 64) (σ : SailState) :
    (xreg_write_callback r v).run σ = .ok () σ := by
  unfold xreg_write_callback
  obtain ⟨s, hs⟩ := reg_name_forwards_ok r σ
  rw [sailM_bind_run _ _ _ hs]
  rfl

private theorem xRegOf_ne_nonXReg (i : BitVec 5) (r : Register) (h : isXReg r = false) :
    xRegOf i ≠ r := fun heq => by
  have hx := isXReg_xRegOf i; rw [heq, h] at hx; exact Bool.noConfusion hx

private theorem setX_pc (u : State) (rd : BitVec 5) (v : BitVec 64) :
    (u.setX rd v).pc = u.pc := by
  simp [State.setX]; split <;> rfl

private theorem setX_getF (u : State) (rd : BitVec 5) (v : BitVec 64) (i : BitVec 5) :
    (u.setX rd v).getF i = u.getF i := by
  simp [State.setX, State.getF]; split <;> rfl

private theorem setX_fflags (u : State) (rd : BitVec 5) (v : BitVec 64) :
    (u.setX rd v).fflags = u.fflags := by
  simp [State.setX]; split <;> rfl

private theorem setX_frm (u : State) (rd : BitVec 5) (v : BitVec 64) :
    (u.setX rd v).frm = u.frm := by
  simp [State.setX]; split <;> rfl

private theorem setX_mem (u : State) (rd : BitVec 5) (v : BitVec 64) :
    (u.setX rd v).mem = u.mem := by
  simp [State.setX]; split <;> rfl

theorem wX_bits_zero (v : BitVec 64) (σ : SailState) :
    (wX_bits (.Regidx 0#5) v).run σ = .ok () σ := rfl

theorem wX_bits_ne_zero (rd : BitVec 5) (hrd : rd ≠ 0#5) (v : BitVec 64) (σ : SailState) :
    (wX_bits (.Regidx rd) v).run σ =
      .ok () (setSailReg σ (xRegOf rd) (cast (xRegOf_type rd).symm v)) := by
  rcases bv5_cases rd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hrd
  all_goals (
    simp [wX_bits, wX, Sail.BitVec.toNatInt, regval_into_reg, xRegOf, xRegOfNat, sailM_writeReg_run]
    exact xreg_write_callback_run _ _ _)

theorem StateRel.wX_bits_run {u : State} {σ : SailState} (h : StateRel u σ)
    (rd : BitVec 5) (v : BitVec 64) :
    ∃ σ', (wX_bits (.Regidx rd) v).run σ = .ok () σ' ∧
      StateRel (u.setX rd v) σ' ∧
      σ'.regs.get? .nextPC = σ.regs.get? .nextPC := by
  by_cases hrd : rd = 0#5
  · subst hrd
    refine ⟨σ, wX_bits_zero v σ, ?_, rfl⟩
    simpa [State.setX] using h
  · let r := xRegOf rd
    let vr : RegisterType r := cast (xRegOf_type rd).symm v
    refine ⟨setSailReg σ r vr, wX_bits_ne_zero rd hrd v σ, ?_,
      setSailReg_get?_ne σ r .nextPC vr (xRegOf_ne_nonXReg rd .nextPC rfl)⟩
    refine
      { regs_populated := fun r' => setSailReg_isSome σ r r' vr (h.regs_populated r')
        pc_eq          := by
          rw [setX_pc, setSailReg_get?_ne σ r .PC vr (xRegOf_ne_nonXReg rd .PC rfl)]
          exact h.pc_eq
        pc_aligned     := by rw [setX_pc]; exact h.pc_aligned
        xreg_eq        := fun i => by
          by_cases hi : i = rd
          · subst hi
            rw [rX_bits_ne_zero i hrd, setSailReg_get?_self]
            have hget : (u.setX i v).getX i = v := by
              simp [State.setX, State.getX, hrd]
            rw [hget]
            dsimp only
            have hcast : cast (xRegOf_type i) vr = v := by simp [vr]
            rw [hcast]
          · have hget : (u.setX rd v).getX i = u.getX i := by
              unfold State.setX State.getX
              by_cases h0 : i = 0#5
              · simp [h0]
              · simp only [show rd ≠ (0 : Reg) from hrd, show i ≠ (0 : Reg) from h0, ↓reduceIte]
                exact Vector.getElem_set_ne _ _ (fun heq => hi (BitVec.eq_of_toNat_eq heq.symm))
            rw [hget]
            exact rX_bits_setSailReg_of_ne σ r vr i
              (fun hi0 => xRegOf_ne_of_ne hrd hi0 (Ne.symm hi)) (h.xreg_eq i)
        freg_eq        := fun i => by
          rw [setX_getF]
          exact rF_bits_setSailReg_of_not_isFReg σ r vr (isFReg_xRegOf rd) i (h.freg_eq i)
        fcsr_eq        := by
          rw [setX_fflags, setX_frm, setSailReg_get?_ne σ r .fcsr vr (xRegOf_ne_nonXReg rd .fcsr rfl)]
          exact h.fcsr_eq
        mem_eq         := fun a => by rw [setX_mem]; exact h.mem_eq a
        hart_active    := by rw [setSailReg_get?_ne σ r .hart_state vr (xRegOf_ne_nonXReg rd .hart_state rfl)]; exact h.hart_active
        priv_user      := by rw [setSailReg_get?_ne σ r .cur_privilege vr (xRegOf_ne_nonXReg rd .cur_privilege rfl)]; exact h.priv_user
        misa_eq        := by rw [setSailReg_get?_ne σ r .misa vr (xRegOf_ne_nonXReg rd .misa rfl)]; exact h.misa_eq
        mstatus_ok     := by rw [setSailReg_get?_ne σ r .mstatus vr (xRegOf_ne_nonXReg rd .mstatus rfl)]; exact h.mstatus_ok
        satp_eq        := by rw [setSailReg_get?_ne σ r .satp vr (xRegOf_ne_nonXReg rd .satp rfl)]; exact h.satp_eq
        menvcfg_eq     := by rw [setSailReg_get?_ne σ r .menvcfg vr (xRegOf_ne_nonXReg rd .menvcfg rfl)]; exact h.menvcfg_eq
        senvcfg_eq     := by rw [setSailReg_get?_ne σ r .senvcfg vr (xRegOf_ne_nonXReg rd .senvcfg rfl)]; exact h.senvcfg_eq
        mseccfg_eq     := by rw [setSailReg_get?_ne σ r .mseccfg vr (xRegOf_ne_nonXReg rd .mseccfg rfl)]; exact h.mseccfg_eq
        mcounteren_eq  := by rw [setSailReg_get?_ne σ r .mcounteren vr (xRegOf_ne_nonXReg rd .mcounteren rfl)]; exact h.mcounteren_eq
        mstateen0_eq   := by rw [setSailReg_get?_ne σ r .mstateen0 vr (xRegOf_ne_nonXReg rd .mstateen0 rfl)]; exact h.mstateen0_eq
        elp_eq         := by rw [setSailReg_get?_ne σ r .elp vr (xRegOf_ne_nonXReg rd .elp rfl)]; exact h.elp_eq
        mie_eq         := by rw [setSailReg_get?_ne σ r .mie vr (xRegOf_ne_nonXReg rd .mie rfl)]; exact h.mie_eq
        htif_off       := by rw [setSailReg_get?_ne σ r .htif_tohost_base vr (xRegOf_ne_nonXReg rd .htif_tohost_base rfl)]; exact h.htif_off
        pma_eq         := by rw [setSailReg_get?_ne σ r .pma_regions vr (xRegOf_ne_nonXReg rd .pma_regions rfl)]; exact h.pma_eq
        pmpcfg_eq      := by rw [setSailReg_get?_ne σ r .pmpcfg_n vr (xRegOf_ne_nonXReg rd .pmpcfg_n rfl)]; exact h.pmpcfg_eq
        pmpaddr_eq     := by rw [setSailReg_get?_ne σ r .pmpaddr_n vr (xRegOf_ne_nonXReg rd .pmpaddr_n rfl)]; exact h.pmpaddr_eq }

/-! ## General `ExecEquiv` introduction lemmas -/

theorem execEquiv_of_retire {act : SailM ExecutionResult} {u u' : State} {σ σ₁ : SailState}
    {len npc : BitVec 64}
    (hrel : StateRel u σ)
    (hact : act.run (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ₁)
    (hnpc : σ₁.regs.get? .nextPC = some npc)
    (halign : npc.extractLsb' 0 1 = 0#1)
    (hrel1 : StateRel u' σ₁) :
    ExecEquiv act (.ok { u' with pc := npc }) len u σ := by
  unfold ExecEquiv ExecOutcomeRel sailExec
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .nextPC (u.pc + len) σ)]
  rw [sailM_bind_run _ _ _ hact]
  dsimp only [RETIRE_SUCCESS]
  rw [sailM_bind_run _ _ _ (tick_pc_run hnpc)]
  exact ⟨setSailReg σ₁ .PC npc, rfl, hrel1.setSailReg_PC npc halign⟩

theorem execEquiv_of_illegal {act : SailM ExecutionResult} {u : State} {σ σ₁ : SailState}
    {len : BitVec 64}
    (hrel : StateRel u σ)
    (hact : act.run (setSailReg σ .nextPC (u.pc + len)) = .ok (.Illegal_Instruction ()) σ₁)
    (hrel1 : StateRel u σ₁) :
    ExecEquiv act (.error .illegal) len u σ := by
  unfold ExecEquiv ExecOutcomeRel sailExec
  rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC σ hrel.pc_eq)]
  rw [sailM_bind_run _ _ _ (sailM_writeReg_run .nextPC (u.pc + len) σ)]
  rw [sailM_bind_run _ _ _ hact]
  dsimp only
  exact ⟨σ₁, rfl, hrel1⟩

/-! ## `ExecEquiv` lifting theorems for standard skeletons -/

theorem execEquiv_of_skeleton_unary {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64) :
    ExecEquiv (skeleton_unary (.Regidx rs1) (.Regidx rd) f)
      (.ok ((u.setX rd (f (u.getX rs1))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (f (u.getX rs1))
  have hact : (skeleton_unary (.Regidx rs1) (.Regidx rd) f).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_unary
    rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simpa [State.next, setX_pc] using hres

theorem execEquiv_of_skeleton_binary {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (rs2 rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ExecEquiv (skeleton_binary (.Regidx rs2) (.Regidx rs1) (.Regidx rd) f)
      (.ok ((u.setX rd (f (u.getX rs1) (u.getX rs2))).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (f (u.getX rs1) (u.getX rs2))
  have hact : (skeleton_binary (.Regidx rs2) (.Regidx rs1) (.Regidx rd) f).run
      (setSailReg σ .nextPC (u.pc + len)) = .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_binary
    rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs1)]
    rw [sailM_bind_run _ _ _ (hrel1.xreg_eq rs2)]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simpa [State.next, setX_pc] using hres

theorem execEquiv_of_skeleton_utype_lui {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (imm : BitVec 20) (rd : BitVec 5) (f : BitVec 20 → BitVec 64 → BitVec 64) :
    ExecEquiv (skeleton_utype_lui imm (.Regidx rd) f)
      (.ok ((u.setX rd (f imm 0#64)).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (f imm 0#64)
  have hact : (skeleton_utype_lui imm (.Regidx rd) f).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_utype_lui
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simpa [State.next, setX_pc] using hres

theorem execEquiv_of_skeleton_utype_auipc {u : State} {σ : SailState} {len : BitVec 64}
    (hrel : StateRel u σ) (hlen : ValidInstrLen len)
    (imm : BitVec 20) (rd : BitVec 5) (f : BitVec 20 → BitVec 64 → BitVec 64) :
    ExecEquiv (skeleton_utype_auipc imm (.Regidx rd) f)
      (.ok ((u.setX rd (f imm u.pc)).next len)) len u σ := by
  have hrel1 := hrel.setSailReg_nextPC (u.pc + len)
  obtain ⟨σ2, hw, hrel2, hnpc2⟩ := hrel1.wX_bits_run rd (f imm u.pc)
  have hact : (skeleton_utype_auipc imm (.Regidx rd) f).run (setSailReg σ .nextPC (u.pc + len)) =
      .ok RETIRE_SUCCESS σ2 := by
    unfold skeleton_utype_auipc get_arch_pc
    rw [sailM_bind_run _ _ _ (sailM_readReg_run .PC _ hrel1.pc_eq)]
    rw [sailM_bind_run _ _ _ hw]
    rfl
  have hnpc2' : σ2.regs.get? .nextPC = some (u.pc + len) := by
    rw [hnpc2]; exact setSailReg_get?_self σ .nextPC (u.pc + len)
  have hres := execEquiv_of_retire hrel hact hnpc2' (next_pc_aligned hrel.pc_aligned hlen) hrel2
  simpa [State.next, setX_pc] using hres

end RV64.User.SailEquiv
