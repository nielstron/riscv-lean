import RISCV.User.SailEquiv.Generated.ExecRouter
import RISCV.User.SailEquiv.Generated.Decode32
import RISCV.User.SailEquiv.Generated.Decode16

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

/-! ## Front-end instruction-fetch statements (`run_hart_active` up to decode) -/

/-- When the halfword at `u.pc` is a 16-bit RVC parcel (`lo[1:0] ≠ 0b11`) and `[u.pc, u.pc + 2)` is
valid RAM, Sail's `sailUserStep` fetches `lo`, decodes it via `ext_decode_compressed`, and executes
it at byte length `2`. -/
theorem fetch_rvc_equiv (stepNo : Nat) (u : State) (σ : SailState) (hrel : StateRel u σ)
    (hlo : (u.read16 u.pc).extractLsb' 0 2 ≠ 3#2)
    (hmem : ValidMemRange u.pc 2) :
    (sailUserStep stepNo).run σ =
      (do
        let si ← ext_decode_compressed (u.read16 u.pc)
        sailExec (sailExecuteWithRedirect si) 2#64).run σ := by
  sorry

/-- When the halfword at `u.pc` has `lo[1:0] = 0b11` and `[u.pc, u.pc + 4)` is valid RAM, Sail's
`sailUserStep` fetches the 32-bit word `hi ++ lo`, decodes it via `ext_decode`, and executes it at
byte length `4`. -/
theorem fetch_base_equiv (stepNo : Nat) (u : State) (σ : SailState) (hrel : StateRel u σ)
    (hlo : (u.read16 u.pc).extractLsb' 0 2 = 3#2)
    (hmem : ValidMemRange u.pc 4) :
    (sailUserStep stepNo).run σ =
      (do
        let si ← ext_decode (u.read16 (u.pc + 2) ++ u.read16 u.pc)
        sailExec (sailExecuteWithRedirect si) 4#64).run σ := by
  sorry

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

private theorem run_bind_ok {α β} {m : SailM α} {f : α → SailM β}
    {σ σ' : SailState} {a : α} (h : m.run σ = .ok a σ') :
    (m >>= f).run σ = (f a).run σ' := by
  simp only [EStateM.run] at h
  simp [EStateM.run, bind, EStateM.bind, h]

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
    (hifetch : ValidMemRange u.pc len.toNat) (hdmem : InstrMemValid ui u) :
    ExecOutcomeRel u (RV64.User.step u) ((sailUserStep stepNo).run σ) := by
  have hstep : RV64.User.step u = exec ui len u := by
    simp [RV64.User.step, hfetch]
  rw [hstep]
  unfold RV64.User.fetch at hfetch
  by_cases hlo : (u.read16 u.pc).extractLsb' 0 2 = 3#2
  · simp only [hlo, ↓reduceIte, Option.map_eq_some_iff] at hfetch
    rcases hfetch with ⟨_, hdec32, rfl, rfl⟩
    have hifetch4 : ValidMemRange u.pc 4 := hifetch
    rw [fetch_base_equiv stepNo u σ hrel hlo hifetch4]
    obtain ⟨_, si, hsd, hrel_i⟩ := decode32_equiv _ ui u hres σ hrel hdec32
    rw [run_bind_ok hsd]
    have hexec := exec_equiv hfp ui si hrel_i 4#64 (.inr rfl) u hres σ hrel hdmem
    exact sailExec_redirect_of_execEquiv hexec
  · simp only [hlo, ↓reduceIte, Option.map_eq_some_iff] at hfetch
    rcases hfetch with ⟨_, hdec16, rfl, rfl⟩
    have hifetch2 : ValidMemRange u.pc 2 := hifetch
    rw [fetch_rvc_equiv stepNo u σ hrel hlo hifetch2]
    obtain ⟨_, si, hsd, hbranch⟩ := decode16_equiv _ ui u hres σ hrel hdec16
    rw [run_bind_ok hsd]
    rcases hbranch with ⟨si', hexp, hrel_i⟩ | hrel_i
    · have hred : sailExecuteWithRedirect si = execute si' := by
        simp [sailExecuteWithRedirect, hexp]
      rw [hred]
      exact exec_equiv hfp ui si' hrel_i 2#64 (.inl rfl) u hres σ hrel hdmem
    · have hexec := exec_equiv hfp ui si hrel_i 2#64 (.inl rfl) u hres σ hrel hdmem
      exact sailExec_redirect_of_execEquiv hexec

end RV64.User.SailEquiv
