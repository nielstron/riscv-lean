import RISCV.User.Env.Memory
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

/-- A bit-vector literal in the form `simp` leaves it in (`10#5`). Not proved by `rfl`, so that
`simp` records the step: the system call lemmas write registers as `10`, and left implicit the
kernel would have to match `10` against `10#5` deep inside a state, unfolding the state. -/
theorem bv_ofNat_lit (n k : Nat) : (OfNat.ofNat k : BitVec n) = BitVec.ofNat n k := by
  cases n <;> rfl

/-- Not proved by `rfl`: `simp` must record this step, or the kernel has to unfold the record
again, field by field, on every state built from it. -/
theorem State.mk_withPc (s : State) (p : BitVec 64) :
    State.mk p s.x s.f s.fflags s.frm s.mem s.reservation = s.withPc p := by
  cases s; rfl
@[simp] theorem State.withPc_pc (s : State) (p : BitVec 64) : (s.withPc p).pc = p := rfl
@[simp] theorem State.withPc_mem (s : State) (p : BitVec 64) : (s.withPc p).mem = s.mem := rfl
@[simp] theorem State.getX_withPc (s : State) (p : BitVec 64) (r : BitVec 5) :
    (s.withPc p).getX r = s.getX r := rfl

/-! The update lemmas again, for `env_step`'s `simp`, but not proved by `rfl`. `simp` records no
step for an `rfl` lemma, and the kernel then has to find, say, `(t.next 4).getX 12 = t.getX 12` by
itself: it first tries `t.next 4 = t` and unfolds the whole state to fail at it. -/

namespace Recorded

theorem getX_next (s : State) (len : BitVec 64) (r : BitVec 5) : (s.next len).getX r = s.getX r := by
  cases s; rfl
theorem next_pc (s : State) (len : BitVec 64) : (s.next len).pc = s.pc + len := by cases s; rfl
theorem next_mem (s : State) (len : BitVec 64) : (s.next len).mem = s.mem := by cases s; rfl
theorem withPc_pc (s : State) (p : BitVec 64) : (s.withPc p).pc = p := by cases s; rfl
theorem withPc_mem (s : State) (p : BitVec 64) : (s.withPc p).mem = s.mem := by cases s; rfl
theorem getX_withPc (s : State) (p : BitVec 64) (r : BitVec 5) : (s.withPc p).getX r = s.getX r := by
  cases s; rfl
theorem init_pc (pc : BitVec 64) (m : BitVec 64 → BitVec 8) : (State.init pc m).pc = pc := by
  cases pc; rfl
theorem init_mem (pc : BitVec 64) (m : BitVec 64 → BitVec 8) : (State.init pc m).mem = m := by
  cases pc; rfl

end Recorded

/-- the `rfl` lemmas `Recorded` replaces -/
def rflLemmas : List Name :=
  [``RV64.User.State.getX_next, ``RV64.User.State.next_pc, ``RV64.User.State.next_mem,
   ``RV64.User.Env.State.next_mem, ``RV64.User.Env.State.withPc_pc, ``RV64.User.Env.State.withPc_mem,
   ``RV64.User.Env.State.getX_withPc, ``RV64.User.Env.State.init_pc, ``RV64.User.Env.State.init_mem]

def recordedLemmas : List Name :=
  [``Recorded.getX_next, ``Recorded.next_pc, ``Recorded.next_mem, ``Recorded.withPc_pc,
   ``Recorded.withPc_mem, ``Recorded.getX_withPc, ``Recorded.init_pc, ``Recorded.init_mem]

/-- writing `x0` changes nothing (a jump that does not link) -/
@[simp] theorem State.setX_zero (s : State) (v : BitVec 64) : s.setX 0#5 v = s := by
  unfold State.setX; simp

theorem wild_none {rs : List Region} {s : State} {i : Instr} {len p : BitVec 64}
    (hf : fetch s = some (i, len)) (hpc : s.pc = p)
    (h2 : SysM.inRegions rs (·.x) p.toNat 2 = true)
    (h4 : SysM.inRegions rs (·.x) p.toNat 4 = true)
    (hok : ∀ acc ∈ dataAccesses s i, SysM.inRegions rs acc.perm acc.addr acc.size = true) :
    wild rs s = none := by
  subst hpc
  have hl : SysM.inRegions rs (·.x) s.pc.toNat
      (if (s.read16 s.pc).extractLsb' 0 2 = 3#2 then 4 else 2) = true := by split <;> assumption
  unfold wild
  simp only [h2, hl, Bool.not_true, hf, Bool.false_eq_true, ↓reduceIte]
  rw [List.findSome?_eq_none_iff]
  intro acc hacc
  simp [hok acc hacc]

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
  -- the instruction's fields as plain literals: `reduce` leaves `BitVec.ofFin ⟨n, h⟩` with `h` a
  -- proof about the decoding, which would be copied into every later term
  let clean ← Meta.transform red (post := fun e => do
    if e.isAppOfArity ``BitVec.ofFin 2 then
      let w := e.appFn!.appArg!
      let f := e.appArg!
      if f.isAppOfArity ``Fin.mk 3 then
        if let some n ← getNatValue? f.appFn!.appArg! then
          return .done (← mkAppM ``BitVec.ofNat #[w, mkNatLit n])
    return .continue)
  mkExpectedTypeHint hfRaw (← mkEq fetchE clean)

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
  -- `(a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64` holds by `rfl`, so `simp` would record no proof
  -- step, and the kernel would have to unfold `%` on a symbolic address (well-founded recursion)
  for n in [``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul] do
    thms := thms.eraseCore (.decl n)
  for n in rflLemmas do thms := thms.eraseCore (.decl n)
  for n in recordedLemmas do thms ← thms.addConst n
  for h in ← appHyps ``State.getX 2 do thms ← thms.add (.fvar h.fvarId!) #[] h
  for n in [``State.getX_setX, ``RV64.User.Env.State.init_getX, ``RV64.User.Env.State.setX_zero,
            ``evalOpImm, ``evalOp,
            ``RV64.addi, ``RV64.auipc, ``RV64.lui, ``evalBranch] do
    thms ← thms.addConst n <|> thms.addDeclToUnfold n
  -- before the fields are simplified, while they still read `s.x`, `s.mem`, ...
  thms ← thms.addConst ``RV64.User.Env.State.mk_withPc (post := false)
  thms ← thms.addConst ``RV64.User.Env.bv_ofNat_lit (post := false)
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

/-- Equations of the access sizes, of loads and of the bytes of stores (`Memory.lean`). -/
def sizeLemmas : List Name :=
  [``ldSize_lb, ``ldSize_lh, ``ldSize_lw, ``ldSize_ld, ``ldSize_lbu, ``ldSize_lhu, ``ldSize_lwu,
   ``stSize_sb, ``stSize_sh, ``stSize_sw, ``stSize_sd, ``widthSize_w, ``widthSize_d]
def loadLemmas : List Name :=
  [``loadValue_lb, ``loadValue_lh, ``loadValue_lw, ``loadValue_ld, ``loadValue_lbu,
   ``loadValue_lhu, ``loadValue_lwu, ``read8_eq, ``read16_eq, ``read32_eq, ``read64_eq]
def storeLemmas : List Name :=
  [``storeBytes_sb, ``storeBytes_sh, ``storeBytes_sw, ``storeBytes_sd]

/-- Prove `wild rs s = none` (the goal `g`). The fetch is checked here; the check of a data
access is returned as a goal if it cannot be decided. -/
def proveGuard (g : MVarId) (hf hpc : Expr) : TacticM (List MVarId) := g.withContext do
  let goals ← g.apply (mkConst ``wild_none)
  for m in goals do
    if ← m.isAssigned then continue
    let t ← m.getType
    if ← isDefEq t (← inferType hf) then m.assign hf; continue
    if ← isDefEq t (← inferType hpc) then m.assign hpc; continue
  let mut side := []
  for m in goals do
    if ← m.isAssigned then continue
    let t ← instantiateMVars (← m.getType)
    if t.isForall then
      -- the data accesses: none, or one, whose region check may stay open
      let rem ← Lean.Elab.Tactic.run m (do
        evalTactic (← `(tactic|
          (intro acc hacc
           simp only [dataAccesses, List.mem_cons, List.not_mem_nil, or_false] at hacc
           all_goals
             subst hacc
             dsimp only))))
      let mut rem2 := []
      for r in rem do
        -- evaluate the address with the known registers and regions, then decide
        let (nctx, nsp) ← normSimpContext
        let mut t0 := nctx.simpTheorems[0]!
        for h in ← r.withContext (appHyps ``World.regions 1) do
          t0 ← t0.add (.fvar h.fvarId!) #[] h
        for n in sizeLemmas do t0 ← t0.addConst n
        let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[t0])
          (congrTheorems := (← Meta.getSimpCongrTheorems))
        match ← r.withContext (simpTarget r ctx nsp) with
        | (none, _) => pure ()
        | (some r', _) =>
          -- `decide` only on a closed check: on an open one it may not terminate in time
          let closed := !(← instantiateMVars (← r'.getType)).hasFVar
          let rem' ← if closed then Lean.Elab.Tactic.run r' (do evalTactic (← `(tactic| try decide)))
            else pure [r']
          for x in rem' do x.setTag `access
          rem2 := rem2 ++ rem'
      side := side ++ rem2
    else
      let rem ← Lean.Elab.Tactic.run m (do
        evalTactic (← `(tactic| first
          | rfl
          | (simp (config := { decide := true }) only [*] <;> decide))))
      unless rem.isEmpty do throwError "env_step: could not discharge {← m.getType}"
  return side

/-- `M.read x = v`, `v` a literal, for each closed address `x` in `e` that lies in the code. -/
def codeReads (e M hc base code : Expr) : MetaM (Array Expr) := do
  let readM ← mkAppM ``Mem.read #[M]
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let ref ← IO.mkRef (#[] : Array Expr)
  forEachExpr e fun t => do
    if t.isApp && t.appFn! == readM && !t.appArg!.hasFVar && !t.appArg!.hasMVar then
      ref.modify (·.push t.appArg!)
  let cands ← ref.get
  let bv ← natValue (← mkAppM ``BitVec.toNat #[base])
  let len ← natValue (← mkAppM ``List.length #[code])
  for x in cands do
    if seen.contains x then continue
    seen := seen.insert x
    let some v ← (do return some (← natValue (← mkAppM ``BitVec.toNat #[x]))) <|> pure none
      | continue
    if v < bv || v - bv ≥ len then continue
    let k := mkNatLit (v - bv)
    let target ← mkAppM ``HAdd.hAdd #[base, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, k]]
    let hx ← mkDecideProof (← mkEq x target)
    let hk ← mkDecideProof (← mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[code]])
    let ct ← whnfD (← inferType hc)
    let e1 := mkApp2 hc k hk
    let e1T ← instantiateForall ct #[k, hk]
    let e1 ← mkExpectedTypeHint e1 e1T
    let some (_, _, ck) := e1T.eq? | continue
    let byte ← natValue (← mkAppM ``BitVec.toNat #[ck])
    let lit ← mkAppM ``BitVec.ofNat #[mkNatLit 8, mkNatLit byte]
    let hb ← mkDecideProof (← mkEq ck lit)
    let hxr ← mkCongrArg readM hx
    out := out.push (← mkEqTrans hxr (← mkEqTrans e1 hb))
  return out

/-- Normalize the state after a step: register values, and loaded values from the memory table
(bytes of the code become literals). -/
def normState (s' s M hM : Expr) : MetaM (Expr × Expr) := do
  let (nctx, nsp) ← normSimpContext
  let mut thms := nctx.simpTheorems
  let mut t0 := thms[0]!
  for n in loadLemmas do t0 ← t0.addConst n
  -- before the state inside is simplified: its memory is the table
  t0 ← t0.add (.fvar (← mkFreshFVarId)) #[] hM (post := false)
  if let some (hc, base, code) ← (some <$> findCodeAt M) <|> pure none then
    -- first pass: loads become reads of the table; then the code's bytes
    let ctx1 ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[t0])
      (congrTheorems := (← Meta.getSimpCongrTheorems))
    let (r1, _) ← Meta.simp s' ctx1 nsp
    let eqs ← codeReads r1.expr M hc base code
    if eqs.isEmpty then return (r1.expr, ← r1.getProof)
    let mut t1 := t0
    for e in eqs do t1 ← t1.add (.fvar (← mkFreshFVarId)) #[] e
    let ctx2 ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[t1])
      (congrTheorems := (← Meta.getSimpCongrTheorems))
    let (r2, _) ← Meta.simp r1.expr ctx2 nsp
    return (r2.expr, ← mkEqTrans (← r1.getProof) (← r2.getProof))
  let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[t0])
    (congrTheorems := (← Meta.getSimpCongrTheorems))
  let (r, _) ← Meta.simp s' ctx nsp
  return (r.expr, ← r.getProof)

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

/-- Advance `g` over `hstep : step s = pure s'`. Returns the new goal and side goals: after a
store, that the code is still in memory if it cannot be decided. -/
def advance (g : MVarId) (tgt s w c pos M hw hM hf hstep : Expr) (nE : Expr) :
    TacticM (MVarId × List MVarId) := g.withContext do
  let some (_, _, rhs) := (← inferType hstep).eq? | throwError "env_step: bad step equation"
  let s' := rhs.appArg!
  let (sn, e) ← normState s' s M hM
  let hstep ← mkAppM ``step_norm #[hstep, ← mkExpectedTypeHint e (← mkEq s' sn)]
  let some (_, _, fr) := (← inferType hf).eq? | throwError "env_step: bad fetch equation"
  let i := fr.appArg!.appFn!.appArg!
  let mut side := []
  let mut eq := default
  let mut hM' := default
  let mut newCode : Option Expr := none
  if i.isAppOf ``Instr.store then
    let both ← mkAppOptM ``runIO_ok_store #[some nE, some s, none, some w, some c, some pos, some M,
      none, none, none, none, none, some hw, some hstep, some hM, some hf]
    let bt ← inferType both
    let some (_, _, r) := bt.appFn!.appArg!.eq? | throwError "env_step: bad store equation"
    let M' := r.getAppArgs[5]!
    -- the bytes stored, as a list of values
    let (nctx, nsp) ← normSimpContext
    let mut t0 := nctx.simpTheorems[0]!
    for n in storeLemmas do t0 ← t0.addConst n
    let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[t0])
      (congrTheorems := (← Meta.getSimpCongrTheorems))
    let (rM, _) ← Meta.simp M' ctx nsp
    let pM ← rM.getProof
    let readC ← mkConstWithFreshMVarLevels ``Mem.read
    eq ← mkEqTrans (← mkAppM ``And.left #[both])
      (← mkCongrArg (← mkAppM' (← mkConstWithFreshMVarLevels ``runIO) #[nE, sn, w, c, pos]) pM)
    hM' ← mkEqTrans (← mkAppM ``And.right #[both]) (← mkCongrArg readC pM)
    -- the code is still in memory
    let (hc, base, code) ← findCodeAt M
    let codeT ← mkAppM ``CodeAt #[← mkAppM ``Mem.read #[rM.expr], base, code]
    let m ← mkFreshExprSyntheticOpaqueMVar codeT `code
    let rem ← Lean.Elab.Tactic.run m.mvarId! (do
      evalTactic (← `(tactic| first
        | skip)))
    side := side ++ rem
    newCode := some (← instantiateMVars m)
  else
    let hnwT ← mkForallFVars #[] (← do
      withLocalDeclD `acc (mkConst ``Access) fun acc => do
        let mem ← mkAppM ``Membership.mem #[← mkAppM ``dataAccesses #[s, i], acc]
        let body ← mkEq (← mkAppM ``Access.write #[acc]) (mkConst ``Bool.false)
        mkForallFVars #[acc] (← mkArrow mem body))
    let hnw ← proveBy hnwT (evalTactic (← `(tactic|
        (intro acc hacc
         simp only [dataAccesses, List.mem_cons, List.not_mem_nil, or_false] at hacc
         first | done | (subst hacc; rfl)))))
      "that the instruction does not write memory (only loads and stores are supported)"
    let both ← mkAppOptM ``runIO_ok_noWrite #[some nE, some s, none, some w, some c, some pos,
      some M, none, none, some hw, some hstep, some hM, some hf, some hnw]
    eq ← mkAppM ``And.left #[both]
    hM' ← mkAppM ``And.right #[both]
  -- the goal is `runIO .. = r` (or contains it): replace the run by the new one
  let some (_, lhs, rhs) := (← inferType eq).eq? | throwError "env_step: bad run equation"
  -- the goal's fuel may be a literal (`22`) where the equation has `21 + 1`: prove that apart, so
  -- the kernel never has to compare the two runs for it
  let mut lhs := lhs
  if let some (_, l, _) := tgt.eq? then
    if l.isAppOfArity ``runIO 6 && lhs.isAppOfArity ``runIO 6 && l != lhs &&
        l.getAppArgs.extract 1 6 == lhs.getAppArgs.extract 1 6 then
      let lf := l.getAppArgs[0]!
      let rf := lhs.getAppArgs[0]!
      let hfuel ← mkExpectedTypeHint (← mkEqRefl lf) (← mkEq lf rf)
      let f ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        mkLambdaFVars #[n] (mkAppN l.getAppFn (#[n] ++ l.getAppArgs.extract 1 6))
      let hrun ← mkExpectedTypeHint (← mkCongrArg f hfuel) (← mkEq l lhs)
      eq ← mkEqTrans hrun eq
      lhs := l
  let g2 ← match tgt.eq? with
    | some (_, l, r) =>
      if l == lhs then do
        let ng ← mkFreshExprSyntheticOpaqueMVar (← mkEq rhs r) (← g.getTag)
        g.assign (← mkEqTrans eq ng)
        pure ng.mvarId!
      else do
        let r ← g.rewrite tgt eq
        g.replaceTargetEq r.eNew r.eqProof
    | none => do
      let r ← g.rewrite tgt eq
      g.replaceTargetEq r.eNew r.eqProof
  -- the invariant for the new state replaces the old one
  let hMT ← inferType hM
  let olds ← g2.withContext do
    (← getLCtx).foldlM (init := []) fun acc d => do
      if d.isImplementationDetail then return acc
      if ← withReducible (isDefEq d.type hMT) then return d.fvarId :: acc else return acc
  let g2 ← g2.tryClearMany olds.toArray
  let (_, g3) ← g2.note `hM hM'
  let g4 ← match newCode with
    | some hc' => do let (_, g4) ← g3.note `hcode hc'; pure g4
    | none => pure g3
  return (g4, side)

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
  let gside ← proveGuard guardG.mvarId! hf hpc
  let hw ← instantiateMVars guardG
  if re.expr.isAppOf ``Pure.pure || re.expr.isAppOf ``Except.ok then
    let (g', side) ← advance g tgt s w c pos M hw hM hf hstep fv
    replaceMainGoal (g' :: gside ++ side)
  else if re.expr.isAppOfArity ``ite 5 then
    -- a branch: evaluate the condition, or split on it
    let cond := re.expr.getAppArgs[1]!
    let (nctx, nsp) ← normSimpContext
    let (rc, _) ← Meta.simp cond nctx nsp
    let hc := rc.proof?.getD (← mkEqRefl cond)
    if rc.expr.isConstOf ``True then
      let h ← mkAppM ``of_eq_true #[hc]
      let (g', side) ← advance g tgt s w c pos M hw hM hf (← mkAppM ``step_ite_pos #[hstep, h]) fv
      replaceMainGoal (g' :: gside ++ side)
    else if rc.expr.isConstOf ``False then
      let h ← mkAppM ``of_eq_false #[hc]
      let (g', side) ← advance g tgt s w c pos M hw hM hf (← mkAppM ``step_ite_neg #[hstep, h]) fv
      replaceMainGoal (g' :: gside ++ side)
    else
      let (gp, gn) ← g.byCases rc.expr `hbr
      let gp' ← gp.mvarId.withContext do
        let h ← mkAppM ``Eq.mpr #[hc, mkFVar gp.fvarId]
        advance gp.mvarId tgt s w c pos M hw hM hf (← mkAppM ``step_ite_pos #[hstep, h]) fv
      let gn' ← gn.mvarId.withContext do
        let h ← mkAppM ``mt #[← mkAppM ``Eq.mp #[hc], mkFVar gn.fvarId]
        advance gn.mvarId tgt s w c pos M hw hM hf (← mkAppM ``step_ite_neg #[hstep, h]) fv
      replaceMainGoal (gp'.1 :: gn'.1 :: gside ++ gp'.2 ++ gn'.2)
  else
    let (_, g2) ← g.note `hecall hstep
    let (_, g3) ← g2.note `hguard hw
    replaceMainGoal (g3 :: gside)

/-- A register read of a long straight-line state (`(t.setX 10 v).next 4 ...).getX 17`): rewrite
through the updates one at a time. `simp` can take very long on such states. -/
macro "reg_read" : tactic => `(tactic| (
  try rw [show (10 : BitVec 5) = 10#5 from rfl]
  try rw [show (11 : BitVec 5) = 11#5 from rfl]
  try rw [show (12 : BitVec 5) = 12#5 from rfl]
  try rw [show (17 : BitVec 5) = 17#5 from rfl]
  repeat (first | rw [RV64.User.Env.State.getX_withPc] | rw [RV64.User.State.getX_next] | rw [RV64.User.Env.storeValue_getX] | rw [RV64.User.State.getX_setX_self _ _ _ (by decide)] | rw [RV64.User.State.getX_setX_ne _ _ _ _ (by decide)])))

end RV64.User.Env
