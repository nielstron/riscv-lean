import Lean

/-!
# Transitive Kernel Axiom & `sorry`-Freedom Verification (`#assert_proved`)

Provides `#assert_proved <thm₁> <thm₂> ...`, a compile-time command used by
`RISCV/User/SailEquiv/Generated/CheckStatements.lean` during `lake build`.

For every listed theorem, `#assert_proved` resolves the constant in Lean's kernel environment and
calls `Lean.collectAxioms` to verify its **entire transitive dependency cone** (across all imported
helper modules) contains:
- **Zero `sorryAx`** (catches any `sorry`, `admit`, or incomplete proof anywhere in the tree), and
- **Zero unauthorized `axiom` declarations** (only standard Lean kernel/compiler axioms,
  `bv_decide` reflection certificates, and Sail's external FFI value primitives in
  `LeanRV64D.RiscvExtras` are permitted).
-/

namespace RV64.User.SailEquiv

open Lean Elab Command

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Check whether an axiom `ax` in the transitive dependency cone of an equivalence theorem is
permitted (rejecting `sorryAx` and any user-declared `axiom` outside `LeanRV64D.RiscvExtras`). -/
def isAllowedEquivAxiom (env : Environment) (ax : Name) : Bool :=
  if ax == ``sorryAx then
    false
  else if ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
          ax == ``Lean.ofReduceBool || ax == ``Lean.trustCompiler then
    true
  else
    let s := ax.toString
    if hasSubstr s "._native.bv_decide." || hasSubstr s "._native.decide." then
      true
    else
      let modName? : Option Name := do
        let idx ← env.getModuleIdxFor? ax
        env.header.moduleNames[idx.toNat]?
      modName? == some `LeanRV64D.RiscvExtras

/-- `#assert_proved thm₁ thm₂ ...` fails `lake build` if any `thmᵢ` is missing, is not a theorem/def,
or transitively depends on `sorryAx` or any unauthorized `axiom`. -/
elab "#assert_proved " ids:ident+ : command => do
  let env ← getEnv
  let mut failures : Array String := #[]
  for idStx in ids do
    let declName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo idStx)
    let axs ← collectAxioms declName
    let bad := axs.filter fun ax => !isAllowedEquivAxiom env ax
    if !bad.isEmpty then
      let badStr := String.intercalate ", " (bad.toList.map (·.toString))
      failures := failures.push s!"  • `{declName}` depends on disallowed axiom(s): [{badStr}]"
  if !failures.isEmpty then
    let report := String.intercalate "\n" failures.toList
    throwError "Transitive axiom / sorry-freedom check failed:\n{report}"

end RV64.User.SailEquiv
