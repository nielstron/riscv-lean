import RISCV.User.Env.Steps
import RISCV.User.Symbolic

/-!
# Symbolic execution of `runIO`

`env_step code` advances a goal `runIO (n + 1) s w c pos M = r` by one instruction, for a state `s`
whose program counter is concrete and whose memory holds `code` (a `def`, as a `loadCode` layer of
the memory, so that `fetch` reduces to a closed instruction; see `RV64.User.computeStep`):

* an ordinary instruction: the goal becomes `runIO n s' w c pos M = r`, with the register values
  of `s'` evaluated as far as they are known, and the invariant `s'.mem = M.read` replaces
  `s.mem = M.read` (which must be in context);
* `ecall`: the goal is left alone and `hecall : step s = .error .ecall` and
  `hguard : wild w.regions s = none` are added, for `runIO_ecall` or `runIO_ecall_done` with the
  lemma of the system call.

The guard side condition `wild w.regions s = none` is discharged from a hypothesis
`w.regions = <concrete list>` in context; it is checked for four bytes at the program counter,
even for a compressed instruction. Instructions that access data memory are not handled (the
memory table would change).
-/

namespace RV64.User.Env

open Lean Meta Elab Tactic RV64.User

@[simp] theorem State.init_pc (pc : BitVec 64) (m : BitVec 64 → BitVec 8) :
    (State.init pc m).pc = pc := rfl
@[simp] theorem State.init_mem (pc : BitVec 64) (m : BitVec 64 → BitVec 8) :
    (State.init pc m).mem = m := rfl
@[simp] theorem State.init_getX (pc : BitVec 64) (m : BitVec 64 → BitVec 8) (r : BitVec 5) :
    (State.init pc m).getX r = 0 := by
  unfold State.init State.getX; split <;> simp

theorem wild_none {rs : List Region} {s : State} {i : Instr} {len : BitVec 64}
    (hf : fetch s = some (i, len)) (hacc : dataAccesses s i = [])
    (h2 : SysM.inRegions rs (·.x) s.pc.toNat 2 = true)
    (h4 : SysM.inRegions rs (·.x) s.pc.toNat 4 = true) : wild rs s = none := by
  have hl : SysM.inRegions rs (·.x) s.pc.toNat
      (if (s.read16 s.pc).extractLsb' 0 2 = 3#2 then 4 else 2) = true := by split <;> assumption
  unfold wild
  simp only [h2, hl, Bool.not_true, hf, hacc]
  rfl

/-- `fetch s = some (i, len)` with a closed right-hand side. -/
def fetchEq (s : Expr) (codeN : Name) : MetaM Expr := do
  let (fctx, fsp) ← fetchSimpContext codeN
  let fetchE ← mkAppM ``fetch #[s]
  let (rf, _) ← Meta.simp fetchE fctx fsp
  let hfRaw := rf.proof?.getD (← mkEqRefl fetchE)
  let red ← withTransparency .all <| reduce rf.expr
  mkExpectedTypeHint hfRaw (← mkEq fetchE red)

/-- Prove `wild rs s = none` (the goal `g`), given `hf : fetch s = some (i, len)`. -/
def proveGuard (g : MVarId) (hf : Expr) : TacticM Unit := g.withContext do
  let goals ← g.apply (mkConst ``wild_none)
  let hfT ← inferType hf
  let (fs, rest) ← goals.partitionM fun m => do isDefEq (← m.getType) hfT
  for m in fs do m.assign hf
  for m in rest do
    if ← m.isAssigned then continue
    let rem ← Lean.Elab.Tactic.run m (do
      evalTactic (← `(tactic| first
        | rfl
        | (simp (config := { decide := true }) only [*, RV64.User.State.next_pc,
            RV64.User.State.setX_pc, RV64.User.State.pc_set_pc, RV64.User.State.getX_pc,
            RV64.User.Env.State.init_pc]
           <;> decide))))
    unless rem.isEmpty do throwError "env_step: could not discharge {← m.getType}"

theorem step_norm {s s' s'' : State} (h : step s = pure s') (e : s' = s'') :
    step s = .ok s'' := e ▸ h

/-- Simp context that evaluates the register values of a state (instruction results become
literals), keeping its `setX`/`next` structure. -/
def normSimpContext : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let mut thms ← Meta.getSimpTheorems
  for n in [``State.getX_setX, ``RV64.User.Env.State.init_getX, ``evalOpImm, ``evalOp,
            ``RV64.addi, ``RV64.auipc, ``RV64.lui] do
    thms ← thms.addConst n <|> thms.addDeclToUnfold n
  let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
    (congrTheorems := (← Meta.getSimpCongrTheorems))
  return (ctx, #[← Simp.getSimprocs])

elab "env_step" codeName:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some ru := tgt.find? (·.isAppOf ``runIO) | throwError "env_step: no runIO in the goal"
  let args := ru.getAppArgs
  let fuel := args[0]!; let s := args[1]!; let w := args[2]!; let c := args[3]!
  let pos := args[4]!; let M := args[5]!
  let some fv ← getNatValue? (← whnf fuel) | throwError "env_step: fuel is not a literal"
  if fv == 0 then throwError "env_step: out of fuel"
  let codeN := codeName.getId
  let hf ← fetchEq s codeN
  let hsf ← mkAppM ``step_of_fetch #[hf]
  let execE := (← inferType hsf).appArg!
  let thms ← ({} : SimpTheorems).addDeclToUnfold ``exec
  let ectx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := (← Meta.getSimpCongrTheorems))
  let (re, _) ← Meta.simp execE ectx #[]
  let hstep ← mkEqTrans hsf (re.proof?.getD (← mkEqRefl execE))
  let regions ← mkAppM ``World.regions #[w]
  let guardG ← mkFreshExprSyntheticOpaqueMVar
    (← mkEq (← mkAppM ``wild #[regions, s]) (← mkAppOptM ``Option.none #[mkConst ``String]))
  proveGuard guardG.mvarId! hf
  let hw ← instantiateMVars guardG
  if re.expr.isAppOf ``Pure.pure || re.expr.isAppOf ``Except.ok then
    -- the next state, with its register values evaluated
    let s' := re.expr.appArg!
    let (nctx, nsp) ← normSimpContext
    let (rn, _) ← Meta.simp s' nctx nsp
    let hstep ← mkAppM ``step_norm #[hstep, rn.proof?.getD (← mkEqRefl s')]
    let hMT ← mkEq (← mkAppM ``State.mem #[s]) (← mkAppM ``Mem.read #[M])
    let hM ← mkFreshExprSyntheticOpaqueMVar hMT
    let rem ← Lean.Elab.Tactic.run hM.mvarId! (evalTactic (← `(tactic| first
      | with_reducible assumption
      | (simp only [RV64.User.State.pc_set_mem, RV64.User.Env.State.setX_mem,
            RV64.User.Env.State.next_mem, RV64.User.Env.State.init_mem] at *
         with_reducible assumption))))
    unless rem.isEmpty do throwError "env_step: no hypothesis {hMT}"
    let some (_, _, fr) := (← inferType hf).eq? | throwError "env_step: bad fetch equation"
    let i := fr.appArg!.appFn!.appArg!
    let haccT ← mkEq (← mkAppM ``dataAccesses #[s, i]) (← mkAppOptM ``List.nil #[mkConst ``Access])
    let hacc ← mkFreshExprSyntheticOpaqueMVar haccT
    let rem ← Lean.Elab.Tactic.run hacc.mvarId! (evalTactic (← `(tactic| rfl)))
    unless rem.isEmpty do throwError "env_step: instructions that access memory are not supported"
    let nLit := mkNatLit (fv - 1)
    let both ← mkAppOptM ``runIO_ok_noAccess #[some nLit, some s, none, some w, some c, some pos,
      some M, none, none, some hw, some hstep, some hM, some hf, some hacc]
    let eq ← mkAppM ``And.left #[both]
    let hM' ← mkAppM ``And.right #[both]
    let r ← g.rewrite tgt eq
    let g2 ← g.replaceTargetEq r.eNew r.eqProof
    -- the invariant for the new state replaces the old one
    let olds ← g2.withContext do
      (← getLCtx).foldlM (init := []) fun acc d => do
        if d.isImplementationDetail then return acc
        if ← withReducible (isDefEq d.type hMT) then return d.fvarId :: acc else return acc
    let g2 ← g2.tryClearMany olds.toArray
    let (_, g3) ← g2.note `hM hM'
    replaceMainGoal [g3]
  else
    let (_, g2) ← g.note `hecall hstep
    let (_, g3) ← g2.note `hguard hw
    replaceMainGoal [g3]

end RV64.User.Env
