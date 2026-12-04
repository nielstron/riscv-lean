import RISCV.User.Env.Steps
import RISCV.User.Symbolic

/-!
# Symbolic execution of `runIO`

`env_step` advances a goal `runIO (n + 1) s w c pos M = r` by one instruction. It needs in context:

* `hM : s.mem = M.read` (the memory table describes the state's memory; `env_step` keeps it up to
  date, and `runImage_eq`-style entry lemmas provide it);
* `CodeAt M.read base code` with `base` and `code` closed (`code` a `def`): the program's bytes
  are in memory. The instruction at the program counter is then fetched from `code`
  (`fetch_eq`), whatever else memory holds, so steps can start from an abstract state;
* the program counter: `s.pc` must simplify to a literal, using hypotheses `t.pc = _` in context
  (register values likewise use hypotheses `t.getX r = _`);
* `w.regions = <concrete list>`, for the guard: the fetch must lie in an executable region (it is
  checked for four bytes, even for a compressed instruction).

Then:

* an ordinary instruction: the goal becomes `runIO n s' w c pos M = r`, with the register values of
  `s'` evaluated as far as they are known, and `s'.mem = M.read` replaces `s.mem = M.read`;
* a branch: if its condition does not evaluate to a literal, the goal splits in two, with the
  condition (`hbr`) or its negation;
* `ecall`: the goal is left alone and `hecall : step s = .error .ecall` and
  `hguard : wild w.regions s = none` are added, for `runIO_ecall` or `runIO_ecall_done` with the
  lemma of the system call.

Instructions that access data memory are not handled (the memory table would change).
-/

namespace RV64.User.Env

open Lean Meta Elab Tactic RV64.User

/-- `s` with its program counter set to `p`; `env_step` folds state literals of this shape (a jump)
into it, which keeps the states small. -/
def _root_.RV64.User.State.withPc (s : State) (p : BitVec 64) : State := { s with pc := p }

theorem State.mk_withPc (s : State) (p : BitVec 64) :
    State.mk p s.x s.f s.fflags s.frm s.mem s.reservation = s.withPc p := rfl
@[simp] theorem State.withPc_pc (s : State) (p : BitVec 64) : (s.withPc p).pc = p := rfl
@[simp] theorem State.withPc_mem (s : State) (p : BitVec 64) : (s.withPc p).mem = s.mem := rfl
@[simp] theorem State.getX_withPc (s : State) (p : BitVec 64) (r : BitVec 5) :
    (s.withPc p).getX r = s.getX r := rfl

/-- writing `x0` changes nothing (a jump that does not link) -/
@[simp] theorem State.setX_zero (s : State) (v : BitVec 64) : s.setX 0#5 v = s := by
  unfold State.setX; simp

@[simp] theorem State.init_pc (pc : BitVec 64) (m : BitVec 64 → BitVec 8) :
    (State.init pc m).pc = pc := rfl
@[simp] theorem State.init_mem (pc : BitVec 64) (m : BitVec 64 → BitVec 8) :
    (State.init pc m).mem = m := rfl
@[simp] theorem State.init_getX (pc : BitVec 64) (m : BitVec 64 → BitVec 8) (r : BitVec 5) :
    (State.init pc m).getX r = 0 := by
  unfold State.init State.getX; split <;> simp

/-- `code` is in memory at `base` -/
def CodeAt (mem : BitVec 64 → BitVec 8) (base : BitVec 64) (code : List (BitVec 8)) : Prop :=
  ∀ k (h : k < code.length), mem (base + BitVec.ofNat 64 k) = code[k]

theorem loadCode_at {base : BitVec 64} {code : List (BitVec 8)} {m : BitVec 64 → BitVec 8} {k : Nat}
    (hk : k < code.length) (hl : code.length < 2 ^ 64) :
    loadCode base code m (base + BitVec.ofNat 64 k) = code[k] := by
  unfold loadCode
  have e : (base + BitVec.ofNat 64 k - base).toNat = k := by
    have : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [this]; simp; omega
  simp only [e, hk, dite_true]

theorem codeAt_loadCode {base : BitVec 64} {code : List (BitVec 8)} {m : BitVec 64 → BitVec 8}
    (hl : code.length < 2 ^ 64) : CodeAt (loadCode base code m) base code :=
  fun _ hk => loadCode_at hk hl

/-- The instruction at `base + off` is the one of `code`, whatever else memory holds. -/
theorem fetch_eq {s : State} {M : Mem} {base : BitVec 64} {code : List (BitVec 8)} {off : Nat}
    (hM : s.mem = M.read) (hc : CodeAt M.read base code) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ code.length) (hl : code.length < 2 ^ 64) :
    fetch s = fetch (State.init (base + BitVec.ofNat 64 off) (loadCode base code (fun _ => 0))) := by
  have at_ : ∀ j, j < 4 → s.mem (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
      loadCode base code (fun _ => 0) (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro j hj
    have e : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e, hM, hc _ (by omega), loadCode_at (by omega) hl]
  have a1 : s.mem (base + BitVec.ofNat 64 off + 1) = loadCode base code (fun _ => 0)
      (base + BitVec.ofNat 64 off + 1) := at_ 1 (by omega)
  have a2 : s.mem (base + BitVec.ofNat 64 off + 2) = loadCode base code (fun _ => 0)
      (base + BitVec.ofNat 64 off + 2) := at_ 2 (by omega)
  have a3 := at_ 3 (by omega)
  have a0 := at_ 0 (by omega)
  simp only [BitVec.add_zero] at a0
  have e3 : base + BitVec.ofNat 64 off + 2 + 1 = base + BitVec.ofNat 64 off + BitVec.ofNat 64 3 := by
    rw [BitVec.add_assoc]; rfl
  unfold fetch State.read16 State.read8
  simp only [State.init_pc, State.init_mem, hpc]
  rw [e3, a0, a1, a2, a3]

theorem wild_none {rs : List Region} {s : State} {i : Instr} {len p : BitVec 64}
    (hf : fetch s = some (i, len)) (hacc : dataAccesses s i = []) (hpc : s.pc = p)
    (h2 : SysM.inRegions rs (·.x) p.toNat 2 = true)
    (h4 : SysM.inRegions rs (·.x) p.toNat 4 = true) : wild rs s = none := by
  subst hpc
  have hl : SysM.inRegions rs (·.x) s.pc.toNat
      (if (s.read16 s.pc).extractLsb' 0 2 = 3#2 then 4 else 2) = true := by split <;> assumption
  unfold wild
  simp only [h2, hl, Bool.not_true, hf, hacc]
  rfl

theorem step_norm {s s' s'' : State} (h : step s = pure s') (e : s' = s'') :
    step s = .ok s'' := e ▸ h

theorem step_ite_pos {s a b : State} {c : Prop} [Decidable c]
    (h : step s = if c then pure a else pure b) (hc : c) : step s = pure a := by
  rw [h, if_pos hc]

theorem step_ite_neg {s a b : State} {c : Prop} [Decidable c]
    (h : step s = if c then pure a else pure b) (hc : ¬c) : step s = pure b := by
  rw [h, if_neg hc]

/-- `fetch s = some (i, len)` with a closed right-hand side, for a closed state. -/
def fetchEq (s : Expr) (codeN : Name) : MetaM Expr := do
  let (fctx, fsp) ← fetchSimpContext codeN
  let fetchE ← mkAppM ``fetch #[s]
  let (rf, _) ← Meta.simp fetchE fctx fsp
  let hfRaw := rf.proof?.getD (← mkEqRefl fetchE)
  let red ← withTransparency .all <| reduce rf.expr
  mkExpectedTypeHint hfRaw (← mkEq fetchE red)

/-- The local hypotheses whose type is `f t .. = _` with `f` the constant `fn` (`arity` arguments). -/
def appHyps (fn : Name) (arity : Nat) : MetaM (Array Expr) := do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    match (← instantiateMVars d.type).eq? with
    | some (_, l, _) => if l.isAppOfArity fn arity then return acc.push d.toExpr else return acc
    | none => return acc

/-- Simp context that evaluates the register values of a state (instruction results become
literals), keeping its `setX`/`next` structure. Hypotheses `t.getX r = v` in context are used, so
registers of an abstract state can be known. -/
def normSimpContext : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let mut thms ← Meta.getSimpTheorems
  for h in ← appHyps ``State.getX 2 do thms ← thms.add (.fvar h.fvarId!) #[] h
  for n in [``State.getX_setX, ``RV64.User.Env.State.init_getX, ``RV64.User.Env.State.setX_zero,
            ``RV64.User.Env.State.getX_withPc, ``evalOpImm, ``evalOp,
            ``RV64.addi, ``RV64.auipc, ``RV64.lui, ``evalBranch] do
    thms ← thms.addConst n <|> thms.addDeclToUnfold n
  -- before the fields are simplified, while they still read `s.x`, `s.mem`, ...
  thms ← thms.addConst ``RV64.User.Env.State.mk_withPc (post := false)
  let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
    (congrTheorems := (← Meta.getSimpCongrTheorems))
  return (ctx, #[← Simp.getSimprocs])

/-- Run a tactic on a new goal of type `t`; the proof. -/
def proveBy (t : Expr) (tac : TacticM Unit) (what : String) : TacticM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar t
  let rem ← Lean.Elab.Tactic.run m.mvarId! tac
  unless rem.isEmpty do throwError "env_step: could not prove {what}: {t}"
  instantiateMVars m

/-- The local hypotheses whose type is `t.pc = _`. -/
def pcHyps : MetaM (Array Expr) := appHyps ``State.pc 1

/-- `s.pc = p` with `p` a literal. -/
def pcEq (s : Expr) : MetaM (Expr × Expr) := do
  let mut thms ← Meta.getSimpTheorems
  for h in ← pcHyps do thms ← thms.add (.fvar h.fvarId!) #[] h
  for n in [``RV64.User.State.next_pc, ``RV64.User.State.setX_pc, ``RV64.User.State.pc_set_pc,
            ``RV64.User.Env.State.init_pc, ``RV64.User.Env.State.withPc_pc] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
    (congrTheorems := (← Meta.getSimpCongrTheorems))
  let pcE ← mkAppM ``State.pc #[s]
  let (r, _) ← Meta.simp pcE ctx #[← Simp.getSimprocs]
  return (r.expr, r.proof?.getD (← mkEqRefl pcE))

/-- The hypothesis `CodeAt M.read base code`. -/
def findCodeAt (M : Expr) : MetaM (Expr × Expr × Expr) := do
  let readM ← mkAppM ``Mem.read #[M]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``CodeAt 3 then
      if ← withReducible (isDefEq t.appFn!.appFn!.appArg! readM) then
        return (d.toExpr, t.appFn!.appArg!, t.appArg!)
  throwError "env_step: no hypothesis CodeAt {readM} _ _"

/-- The value of a closed natural-number expression. -/
def natValue (e : Expr) : MetaM Nat := do
  let some v ← getNatValue? (← withTransparency .all <| reduce e)
    | throwError "env_step: {e} is not a closed number"
  return v

/-- `fetch s = some (i, len)` with a closed right-hand side; also `s.pc = p`. -/
def fetchVia (s M : Expr) (hM : Expr) : TacticM (Expr × Expr × Expr) := do
  let (hc, base, code) ← findCodeAt M
  let some codeN := code.getAppFn.constName? | throwError "env_step: the code must be a def"
  let (p, hpcS) ← pcEq s
  let pv ← natValue (← mkAppM ``BitVec.toNat #[p])
  let bv ← natValue (← mkAppM ``BitVec.toNat #[base])
  if pv < bv then throwError "env_step: pc {pv} below the code"
  let off := mkNatLit (pv - bv)
  let target ← mkAppM ``HAdd.hAdd #[base, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, off]]
  let hlit ← proveBy (← mkEq p target) (evalTactic (← `(tactic| decide))) "the pc"
  let hpc ← mkEqTrans hpcS hlit
  let lenE ← mkAppM ``List.length #[code]
  let hoff ← proveBy (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, mkNatLit 4], lenE])
    (evalTactic (← `(tactic| decide))) "the instruction lies in the code"
  let hl ← proveBy (← mkAppM ``LT.lt #[lenE, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
    (evalTactic (← `(tactic| decide))) "the code length"
  let hf1 ← mkAppM ``fetch_eq #[hM, hc, hpc, hoff, hl]
  let closed := (← inferType hf1).appArg!.appArg!
  let hf2 ← fetchEq closed codeN
  -- `s.pc` as a literal, for the guard
  let lit ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit pv]
  let hp ← proveBy (← mkEq p lit) (evalTactic (← `(tactic| decide))) "the pc literal"
  return (← mkEqTrans hf1 hf2, lit, ← mkEqTrans hpcS hp)

/-- Prove `wild rs s = none` (the goal `g`). -/
def proveGuard (g : MVarId) (hf hpc : Expr) : TacticM Unit := g.withContext do
  let goals ← g.apply (mkConst ``wild_none)
  for m in goals do
    if ← m.isAssigned then continue
    let t ← m.getType
    if ← isDefEq t (← inferType hf) then m.assign hf; continue
    if ← isDefEq t (← inferType hpc) then m.assign hpc; continue
  for m in goals do
    if ← m.isAssigned then continue
    let rem ← Lean.Elab.Tactic.run m (do
      evalTactic (← `(tactic| first
        | rfl
        | (simp (config := { decide := true }) only [*] <;> decide))))
    unless rem.isEmpty do throwError "env_step: could not discharge {← m.getType}"

/-- `n` with `n + 1 = fuel`, for a fuel `v` or `a + k` (`v`, `k` positive literals). -/
def predFuel (fuel : Expr) : MetaM Expr := do
  if let some v ← getNatValue? fuel then
    if v == 0 then throwError "env_step: out of fuel"
    return mkNatLit (v - 1)
  if fuel.isAppOfArity ``HAdd.hAdd 6 then
    let a := fuel.appFn!.appArg!
    if let some k ← getNatValue? fuel.appArg! then
      if k == 1 then return a
      if k > 1 then return ← mkAppM ``HAdd.hAdd #[a, mkNatLit (k - 1)]
  if let some v ← getNatValue? (← whnf fuel) then
    if v == 0 then throwError "env_step: out of fuel"
    return mkNatLit (v - 1)
  throwError "env_step: the fuel must be a literal or `_ + literal`: {fuel}"

/-- Advance `g` over `hstep : step s = pure s'` (an instruction without data access). -/
def advance (g : MVarId) (tgt s w c pos M hw hM hf hstep : Expr) (nE : Expr) : TacticM MVarId :=
  g.withContext do
  let some (_, _, rhs) := (← inferType hstep).eq? | throwError "env_step: bad step equation"
  let s' := rhs.appArg!
  let (nctx, nsp) ← normSimpContext
  let (rn, _) ← Meta.simp s' nctx nsp
  let e ← match rn.proof? with
    | some pr => pure pr
    | none => mkExpectedTypeHint (← mkEqRefl s') (← mkEq s' rn.expr)
  let hstep ← mkAppM ``step_norm #[hstep, e]
  let some (_, _, fr) := (← inferType hf).eq? | throwError "env_step: bad fetch equation"
  let i := fr.appArg!.appFn!.appArg!
  let haccT ← mkEq (← mkAppM ``dataAccesses #[s, i]) (← mkAppOptM ``List.nil #[mkConst ``Access])
  let hacc ← proveBy haccT (evalTactic (← `(tactic| rfl)))
    "no data access (instructions that access memory are not supported)"
  let both ← mkAppOptM ``runIO_ok_noAccess #[some nE, some s, none, some w, some c,
    some pos, some M, none, none, some hw, some hstep, some hM, some hf, some hacc]
  let eq ← mkAppM ``And.left #[both]
  let hM' ← mkAppM ``And.right #[both]
  let r ← g.rewrite tgt eq
  let g2 ← g.replaceTargetEq r.eNew r.eqProof
  -- the invariant for the new state replaces the old one
  let hMT ← inferType hM
  let olds ← g2.withContext do
    (← getLCtx).foldlM (init := []) fun acc d => do
      if d.isImplementationDetail then return acc
      if ← withReducible (isDefEq d.type hMT) then return d.fvarId :: acc else return acc
  let g2 ← g2.tryClearMany olds.toArray
  let (_, g3) ← g2.note `hM hM'
  return g3

elab "env_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some ru := tgt.find? (·.isAppOf ``runIO) | throwError "env_step: no runIO in the goal"
  let args := ru.getAppArgs
  let fuel := args[0]!; let s := args[1]!; let w := args[2]!; let c := args[3]!
  let pos := args[4]!; let M := args[5]!
  let fv ← predFuel fuel
  let hMT ← mkEq (← mkAppM ``State.mem #[s]) (← mkAppM ``Mem.read #[M])
  let hM ← proveBy hMT (evalTactic (← `(tactic| first
      | with_reducible assumption
      | (simp only [RV64.User.State.pc_set_mem, RV64.User.Env.State.setX_mem,
            RV64.User.Env.State.next_mem, RV64.User.Env.State.init_mem,
            RV64.User.Env.State.withPc_mem]; done)
      | (simp only [RV64.User.State.pc_set_mem, RV64.User.Env.State.setX_mem,
            RV64.User.Env.State.next_mem, RV64.User.Env.State.init_mem,
            RV64.User.Env.State.withPc_mem] at *
         with_reducible assumption)))) "the memory invariant"
  let (hf, _, hpc) ← fetchVia s M hM
  let hsf ← mkAppM ``step_of_fetch #[hf]
  let execE := (← inferType hsf).appArg!
  let thms ← ({} : SimpTheorems).addDeclToUnfold ``exec
  let ectx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := (← Meta.getSimpCongrTheorems))
  let (re, _) ← Meta.simp execE ectx #[]
  let he ← match re.proof? with
    | some pr => pure pr
    | none => mkExpectedTypeHint (← mkEqRefl execE) (← mkEq execE re.expr)
  let hstep ← mkEqTrans hsf he
  let regions ← mkAppM ``World.regions #[w]
  let guardG ← mkFreshExprSyntheticOpaqueMVar
    (← mkEq (← mkAppM ``wild #[regions, s]) (← mkAppOptM ``Option.none #[mkConst ``String]))
  proveGuard guardG.mvarId! hf hpc
  let hw ← instantiateMVars guardG
  if re.expr.isAppOf ``Pure.pure || re.expr.isAppOf ``Except.ok then
    replaceMainGoal [← advance g tgt s w c pos M hw hM hf hstep fv]
  else if re.expr.isAppOfArity ``ite 5 then
    -- a branch: evaluate the condition, or split on it
    let cond := re.expr.getAppArgs[1]!
    let (nctx, nsp) ← normSimpContext
    let (rc, _) ← Meta.simp cond nctx nsp
    let hc := rc.proof?.getD (← mkEqRefl cond)
    if rc.expr.isConstOf ``True then
      let h ← mkAppM ``of_eq_true #[hc]
      replaceMainGoal [← advance g tgt s w c pos M hw hM hf (← mkAppM ``step_ite_pos #[hstep, h]) fv]
    else if rc.expr.isConstOf ``False then
      let h ← mkAppM ``of_eq_false #[hc]
      replaceMainGoal [← advance g tgt s w c pos M hw hM hf (← mkAppM ``step_ite_neg #[hstep, h]) fv]
    else
      let (gp, gn) ← g.byCases rc.expr `hbr
      let gp' ← gp.mvarId.withContext do
        let h ← mkAppM ``Eq.mpr #[hc, mkFVar gp.fvarId]
        advance gp.mvarId tgt s w c pos M hw hM hf (← mkAppM ``step_ite_pos #[hstep, h]) fv
      let gn' ← gn.mvarId.withContext do
        let h ← mkAppM ``mt #[← mkAppM ``Eq.mp #[hc], mkFVar gn.fvarId]
        advance gn.mvarId tgt s w c pos M hw hM hf (← mkAppM ``step_ite_neg #[hstep, h]) fv
      replaceMainGoal [gp', gn']
  else
    let (_, g2) ← g.note `hecall hstep
    let (_, g3) ← g2.note `hguard hw
    replaceMainGoal [g3]

end RV64.User.Env
