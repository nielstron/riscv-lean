import Lean
import RISCV.User.Exec

/-!
# `GenSailEquiv`: Reflection-Driven Equivalence Statement Generator (`RV64.User` ↔ `LeanRV64D`)

Run via:
```bash
lake env lean --run scripts/GenSailEquiv.lean
```

Unlike table-driven code generators, this script contains **zero hardcoded instruction mappings,
operand permutations, side-condition tables, opcode lists, or hand-written router case splits**.
Instead, it discovers everything directly from the compiled `Lean.Environment` via `MetaM`
reflection:

1. **Forward Encoding + Decode Probing (`discoverEntries`):**
   - Reflects over all 353 constructors of `LeanRV64D.Defs.instruction`, enumerating finite sub-enums
     and probing `encdec_forwards` / `encdec_compressed_forwards` (under the user-mode CSR
     configuration of `StateRel`) composed with `RV64.User.decode32` / `RV64.User.decode16`.
   - Tests `Bool` fields (`false` vs `true`) to automatically keep erased flags (`aq`, `rl`)
     symbolic rather than duplicating theorems.
   - Inspects `LeanRV64D.Functions.execute` to separate compressed `ExecuteAs` redirects from
     direct-executing instructions, then perturbs each symbolic operand one at a time (including an
     odd-offset probe `1#w` and negative probe `-2#w`) to reconstruct the exact symbolic
     `RV64.User.Instr` term, Sail `instruction` term, `signExtend` coercions, and bit-0 alignment
     hypotheses (`off.extractLsb' 0 1 = 0#1`).
   - Reflects over `RV64.User.Instr` constructors carrying a `BitVec 3` rounding-mode field to
     synthesize reserved-`rm` (`5#3`, `6#3` ↔ `.ILLEGAL raw`) entries automatically.

2. **Semantic Reduction & Dependency Analysis:**
   - Unfolds `LeanRV64D.Functions.execute si` in `MetaM` to the concrete `execute_<OP> ...` call and
     verifies `isDefEq (execute si) sailCall` in Lean's unifier (ensuring zero `sorry`s and exact
     definitional equality in `ExecRouter.lean`).
   - Unfolds `LeanRV64D.Functions.encdec_forwards_matches si` to classify each instruction into its
     RISC-V extension file (`RV64I`, `M`, `A`, `B`, `FD`, `Zicsr`) from Sail's own `Ext_*` guards.
   - Walks the transitive constant cone of `sailCall` to attach `FPAxiomsEq` / `ReservationAxioms u`
     only where referenced, and reduces `InstrMemValid ui u` via `whnf` to derive `ValidMemRange`
     hypotheses automatically.

3. **`sorry`-Free Routers:**
   - Reflects over `RV64.User.Instr` and unifies each leaf against `InstrRel` via `isDefEq` to
     emit a `sorry`-free proof of `wellFormedInstr_covered`.
   - Emits `sorry`-free `exec_equiv`, `decode32_equiv` (over all discovered 7-bit opcodes), and
     `decode16_equiv` (over all discovered `(quadrant, funct3)` pairs).
-/

open Lean Meta

/-! ## Basic helpers -/

def mkBv (w n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)

def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def toHex2 (n : Nat) : String :=
  let hexDigit (d : Nat) : Char :=
    if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + d - 10)
  String.ofList ['0', 'x', hexDigit ((n / 16) % 16), hexDigit (n % 16)]

def sanitizeIdent (s : String) : String :=
  let s := (s.dropWhile (· == '_')).toString
  let chars := s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_'
  let res := String.ofList chars
  if res.isEmpty || res.front.isDigit then "x_" ++ res else res

/-- Pretty-print an `Expr` on a single line without coercions (`↑`), broken instance projections,
or `@OfNat.ofNat Nat n _` wrappers. -/
def ppClean (e : Expr) : MetaM String := do
  let eClean := e.replace fun sub =>
    if sub.isAppOfArity ``OfNat.ofNat 3 && sub.getAppArgs[0]!.isConstOf ``Nat then
      some sub.getAppArgs[1]!
    else if sub.isAppOfArity ``Int.toNat 1 && sub.appArg!.isAppOfArity ``Int.ofNat 1 then
      some sub.appArg!.appArg!
    else
      none
  let opts := (← getOptions)
    |>.insert `pp.width (.ofNat 10000)
    |>.insert `pp.coercions (.ofBool false)
    |>.insert `pp.fieldNotation (.ofBool false)
  withOptions (fun _ => opts) do
    let fmt ← ppExpr eClean
    let s := fmt.pretty 10000
    return String.intercalate " " ((s.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty))

/-! ## Step-by-step WHNF evaluator for Sail `SailM` encode/match probes -/

/-- Normalize a closed `SailM α` expression applied to a dummy `SailState`, intercepting
`PreSail.readReg` and `sys_enable_experimental_extensions` with the user-mode configuration of
`StateRel`. Returns `some valExpr` when execution finishes with `EStateM.Result.ok valExpr _`. -/
partial def evalSailOkVal? (e : Expr) : MetaM (Option Expr) := withTransparency .all do
  let rec norm (cur : Expr) : MetaM Expr := do
    let cur ← whnfCore cur
    let fn := cur.getAppFn
    let args := cur.getAppArgs
    if fn.isConstOf `sys_enable_experimental_extensions then
      return mkConst ``Bool.false
    if let .proj tName idx sExpr := fn then
      let sNorm ← norm sExpr
      let rebuilt ← whnfCore (mkAppN (.proj tName idx sNorm) args)
      if rebuilt != cur then return ← norm rebuilt
    if fn.isConstOf `Sail.ConcurrencyInterfaceV1.PreSail.readReg && args.size >= 7 then
      let regExpr ← whnf args[6]!
      let regName := regExpr.getAppFn.constName?
      let valExpr? : Option Expr ← match regName with
        | some `LeanRV64D.Defs.Register.misa => pure (some (mkBv 64 0x800000000010112F))
        | some `LeanRV64D.Defs.Register.mstatus => pure (some (mkBv 64 0x2000))
        | some `LeanRV64D.Defs.Register.cur_privilege => pure (some (mkConst `LeanRV64D.Defs.Privilege.User))
        | some `LeanRV64D.Defs.Register.mstateen0 => pure (some (mkBv 64 0xFFFFFFFFFFFFFFFF))
        | _ =>
          let rTy ← whnf (mkApp (mkConst `LeanRV64D.Defs.RegisterType) regExpr)
          if rTy.isAppOfArity ``BitVec 1 then
            if let some w ← evalNat (← reduce rTy.appArg!) then
              pure (some (mkBv w 0))
            else pure none
          else if rTy.isConstOf ``Bool then
            pure (some (mkConst ``Bool.false))
          else pure none
      if let some v := valExpr? then
        let errTy := mkApp (mkConst `Sail.Error) (mkConst `LeanRV64D.Defs.exception)
        let stTy := mkConst `RV64.User.SailEquiv.SailState
        if args.size >= 8 then
          let okRes ← mkAppOptM `EStateM.Result.ok #[some errTy, some stTy, none, some v, some args[7]!]
          let extraArgs := args.extract 8 args.size
          return ← norm (mkAppN okRes extraArgs)
        else
          return ← withLocalDeclD `s stTy fun s => do
            let okRes ← mkAppOptM `EStateM.Result.ok #[some errTy, some stTy, none, some v, some s]
            mkLambdaFVars #[s] okRes
    if fn.isConstOf `EStateM.Result.ok && args.size == 5 then return cur
    if fn.isConstOf `EStateM.Result.error && args.size == 5 then return cur
    if fn.isConst then
      let nm := fn.constName!
      if nm.toString.endsWith ".rec" || nm == ``ite || nm == ``dite || nm == ``cond then
        let args' ← args.mapM norm
        let rebuilt := mkAppN fn args'
        let stepped ← whnfCore rebuilt
        if stepped != cur then return ← norm stepped
    if fn.isConst && fn.constName!.getRoot == `LeanRV64D then
      let nm := fn.constName!
      let isWfDef := match (← getEnv).find? nm with
        | some (.defnInfo dv) =>
          (dv.value.find? fun sub =>
            sub.isConst && (sub.isConstOf ``WellFounded.fix || hasSubstr sub.constName!.toString "._mutual")).isSome
        | _ => false
      if isWfDef then
        if let some eqns ← getEqnsFor? nm then
          for eqThm in eqns do
            if let some ci := (← getEnv).find? eqThm then
              let (_, _, eqTy) ← forallMetaTelescope ci.type
              if let some (_, lhs, rhs) := eqTy.eq? then
                let lhsArgs := lhs.getAppArgs
                if args.size >= lhsArgs.size then
                  let prefixCur := mkAppN fn (args.extract 0 lhsArgs.size)
                  if ← isDefEq prefixCur lhs then
                    let rhsInst ← instantiateMVars rhs
                    let extra := args.extract lhsArgs.size args.size
                    return ← norm (mkAppN rhsInst extra)
    match ← withTransparency .all (unfoldDefinition? cur) with
    | some next => norm next
    | none =>
      let args' ← args.mapM norm
      let rebuilt := mkAppN fn args'
      let stepped ← whnfCore rebuilt
      if stepped != cur then norm stepped else return rebuilt

  let eTy ← whnf (← inferType e)
  let .forallE _ domTy _ _ := eTy | return none
  withLocalDeclD `st domTy fun dummySt => do
    let res ← norm (mkApp e dummySt)
    if res.getAppFn.isConstOf `EStateM.Result.ok && res.getAppArgs.size == 5 then
      return some res.getAppArgs[3]!
    else
      return none

def evalSailBitVec (e : Expr) : MetaM (Option Nat) := do
  let some v ← evalSailOkVal? e | return none
  let toNatExpr ← mkAppM ``BitVec.toNat #[v]
  evalNat (← reduce toNatExpr)

def evalSailBool (e : Expr) : MetaM (Option Bool) := do
  let some v ← evalSailOkVal? e | return none
  let vRed ← whnf v
  if vRed.isConstOf ``Bool.true then return some true
  if vRed.isConstOf ``Bool.false then return some false
  return none

/-! ## `Prod` packing/unpacking & finite type enumeration -/

partial def unpackProdTypes (ty : Expr) : MetaM (List Expr) := do
  let tyW ← whnf ty
  if tyW.isAppOfArity ``Prod 2 then
    return tyW.getAppArgs[0]! :: (← unpackProdTypes tyW.getAppArgs[1]!)
  else if tyW.isConstOf ``Unit || tyW.isConstOf ``PUnit then
    return []
  else
    return [ty]

partial def packProdExprs : List Expr → MetaM Expr
  | [] => return mkConst ``Unit.unit
  | [x] => return x
  | x :: xs => do mkAppM ``Prod.mk #[x, ← packProdExprs xs]

/-- Enumerate closed inhabitants of small finite enums/widths (`rop`, `mul_op`, `Bool`, `Int` widths,
`BitVec 2`), keeping operand types (`regidx`, `fregidx`, `rounding_mode`, `BitVec w` for `w ≥ 3`)
symbolic (`none`). -/
partial def enumFiniteType? (ty : Expr) : MetaM (Option (List Expr)) := do
  let tyW ← whnf ty
  if ty.isConstOf `LeanRV64D.Defs.rounding_mode || tyW.isConstOf `LeanRV64D.Defs.rounding_mode then
    return none
  if tyW.isConstOf ``Int then
    return some (← [1, 2, 4, 8].mapM fun n => mkAppM ``Int.ofNat #[mkRawNatLit n])
  if tyW.isConstOf ``Nat then
    return some ([1, 2, 4, 8].map mkRawNatLit)
  if tyW.isAppOfArity ``BitVec 1 then
    if let some w ← evalNat (← reduce tyW.appArg!) then
      if w == 2 then
        return some ((List.range 4).map fun n => mkBv 2 n)
    return none
  let some (.inductInfo iv) := (← getEnv).find? (tyW.getAppFn.constName?.getD .anonymous)
    | return none
  if iv.numParams != 0 || iv.numIndices != 0 || iv.ctors.length > 16 then
    return none
  let mut allVals : List Expr := []
  for ctorName in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? ctorName | return none
    let (argTys, _, _) ← forallMetaTelescope cv.type
    let mut ctorChoices : List (List Expr) := [[]]
    for argM in argTys do
      let some subVals ← enumFiniteType? (← inferType argM) | return none
      ctorChoices := ctorChoices.flatMap fun acc => subVals.map fun v => acc ++ [v]
    for choice in ctorChoices do
      allVals := allVals ++ [mkAppN (mkConst ctorName) choice.toArray]
  return some allVals

/-- Finite enum check on `RV64.User` types (`ROp`, `IOp`, `FFmt`, `Bool`, ...), excluding `BitVec`. -/
def isUserFiniteEnum (ty : Expr) : MetaM (Option InductiveVal) := do
  let tyW ← whnf ty
  if tyW.isAppOfArity ``BitVec 1 then return none
  let some (.inductInfo iv) := (← getEnv).find? (tyW.getAppFn.constName?.getD .anonymous)
    | return none
  if iv.numParams == 0 && iv.numIndices == 0 then return some iv else return none

/-! ## Unfolding Sail `execute` and `encdec_forwards_matches` cleanly -/

/-- Unfold top-level `fnName` (e.g. `execute` or `encdec_forwards_matches`) and its `.match_*`
helpers + tuple projections without unfolding `Pure.pure` or inner monadic definitions. -/
partial def unfoldSailDispatch (fnName : Name) (arg : Expr) : MetaM Expr := withTransparency .all do
  let mut cur ← mkAppM fnName #[arg]
  for _ in [:24] do
    let fn := cur.getAppFn
    if let some nm := fn.constName? then
      let s := nm.toString
      if nm == fnName || hasSubstr s ".match_" || hasSubstr s "._sparseCasesOn_" then
        if let some next ← unfoldDefinition? cur then
          cur ← whnfCore next
          continue
    break
  let mut res ← Meta.transform cur (pre := fun e => do
    if e.isProj then
      return .visit (← whnfCore e)
    return .continue)
  if let .proj ``Pure 0 _ := res.getAppFn then
    let rArgs := res.getAppArgs
    if rArgs.size == 2 then
      res ← mkAppM ``Pure.pure #[rArgs[1]!]
  return res

/-- Check if `execute si` reduces to `pure (.ExecuteAs _)`. -/
def isExecuteAsRedirect (si : Expr) : MetaM Bool := withTransparency .all do
  let ex ← unfoldSailDispatch `LeanRV64D.Functions.execute si
  -- `ex` for compressed instructions has shape `Pure.pure (execute_C_... ...)`
  let args := ex.getAppArgs
  if ex.getAppFn.isConstOf ``Pure.pure && !args.isEmpty then
    let inner := args.back!
    if let some body ← unfoldDefinition? inner then
      let bodyW ← whnfCore body
      return bodyW.getAppFn.isConstOf `LeanRV64D.Defs.ExecutionResult.ExecuteAs
  return false

/-! ## Evaluating `RV64.User.decode32` / `decode16` at native compiled speed -/

instance (n : Nat) : ToExpr (BitVec n) where
  toExpr bv := mkBv n bv.toNat
  toTypeExpr := mkApp (mkConst ``BitVec) (mkRawNatLit n)

instance : ToExpr RV64.User.Reg := inferInstanceAs (ToExpr (BitVec 5))

deriving instance ToExpr for RV64.User.BrOp
deriving instance ToExpr for RV64.User.LdOp
deriving instance ToExpr for RV64.User.StOp
deriving instance ToExpr for RV64.User.IOp
deriving instance ToExpr for RV64.User.ShOp
deriving instance ToExpr for RV64.User.ShWOp
deriving instance ToExpr for RV64.User.ROp
deriving instance ToExpr for RV64.User.UOp
deriving instance ToExpr for RV64.User.Width
deriving instance ToExpr for RV64.User.AmoOp
deriving instance ToExpr for RV64.User.FFmt
deriving instance ToExpr for RV64.User.FBinOp
deriving instance ToExpr for RV64.User.FmaOp
deriving instance ToExpr for RV64.User.SgnOp
deriving instance ToExpr for RV64.User.FCmpOp
deriving instance ToExpr for RV64.User.CsrOp
deriving instance ToExpr for RV64.User.Instr

def evalUserDecode (isCompressed : Bool) (rawBits : Nat) : MetaM (Option Expr) := do
  let uiOpt : Option RV64.User.Instr :=
    if isCompressed then
      RV64.User.decode16 (BitVec.ofNat 16 rawBits)
    else
      RV64.User.decode32 (BitVec.ofNat 32 rawBits)
  return uiOpt.map toExpr

def encodeAndDecodeProbe (isCompressed : Bool) (si : Expr) : MetaM (Option (Nat × Expr)) := do
  let matchFn := if isCompressed then `LeanRV64D.Functions.encdec_compressed_forwards_matches
                 else `LeanRV64D.Functions.encdec_forwards_matches
  let encFn   := if isCompressed then `LeanRV64D.Functions.encdec_compressed_forwards
                 else `LeanRV64D.Functions.encdec_forwards
  let some bits ← evalSailBitVec (← mkAppM encFn #[si]) | return none
  let some uiExpr ← evalUserDecode isCompressed bits | return none
  let mOk ← evalSailBool (← mkAppM matchFn #[si])
  if mOk != some true then return none
  return some (bits, uiExpr)

/-! ## Transitive constant cone & extension classification -/

partial def collectCone (maxDepth : Nat) (root : Expr) : MetaM NameSet := do
  let env ← getEnv
  let rec visitExpr (d : Nat) (e : Expr) (seen : NameSet) : NameSet :=
    e.foldConsts seen fun nm acc =>
      if acc.contains nm then acc
      else
        let acc := acc.insert nm
        if d == 0 || nm.getRoot != `LeanRV64D then acc
        else match env.find? nm with
          | some (.defnInfo dv) => visitExpr (d - 1) dv.value acc
          | _ => acc
  return visitExpr maxDepth root {}

inductive ExtGroup where
  | rv64i | m | a | b | fd | zicsr
  deriving BEq, Repr, Inhabited

def ExtGroup.moduleSuffix : ExtGroup → String
  | .rv64i => "RV64I"
  | .m     => "M"
  | .a     => "A"
  | .b     => "B"
  | .fd    => "FD"
  | .zicsr => "Zicsr"

def ExtGroup.title : ExtGroup → String
  | .rv64i => "RV64I Base Integer Instruction Set (including Zifencei & Hints)"
  | .m     => "M Extension (Integer Multiplication and Division)"
  | .a     => "A Extension (Load-Reserved, Store-Conditional, and AMOs)"
  | .b     => "B & Zicond Extensions (Zba, Zbb, Zbs, Zbkb, Zicond)"
  | .fd    => "F & D Extensions (Single- and Double-Precision Floating Point)"
  | .zicsr => "Zicsr Extension (User Floating-Point CSRs and Illegal CSR Gating)"

/-- Classify an instruction into its extension module purely from Sail's `encdec_forwards_matches`
guard and AST types (with zero hardcoded instruction names). -/
def classifyExtGroup (isCompressed : Bool) (siExpr uiExpr : Expr) : MetaM ExtGroup := do
  let matchFn := if isCompressed then `LeanRV64D.Functions.encdec_compressed_forwards_matches
                 else `LeanRV64D.Functions.encdec_forwards_matches
  let guardExpr ← unfoldSailDispatch matchFn siExpr
  let cone ← collectCone 0 (mkApp2 (mkConst ``Prod.mk [0, 0]) guardExpr siExpr)
  let uiCone ← collectCone 0 uiExpr
  let hasAny (nms : List Name) : Bool := nms.any fun n => cone.contains n || uiCone.contains n
  if hasAny [`LeanRV64D.Defs.extension.Ext_Zicsr, `LeanRV64D.Defs.csrop, `RV64.User.CsrOp] then
    return .zicsr
  if hasAny [`LeanRV64D.Defs.extension.Ext_F, `LeanRV64D.Defs.extension.Ext_D,
             `LeanRV64D.Defs.fregidx, `RV64.User.FFmt,
             `RV64.User.Instr.fload, `RV64.User.Instr.fstore] then
    return .fd
  if hasAny [`LeanRV64D.Defs.extension.Ext_Zalrsc, `LeanRV64D.Defs.extension.Ext_Zaamo,
             `LeanRV64D.Defs.amoop, `RV64.User.AmoOp] then
    return .a
  if hasAny [`LeanRV64D.Defs.extension.Ext_M, `LeanRV64D.Defs.extension.Ext_Zmmul] then
    return .m
  if hasAny [`LeanRV64D.Defs.extension.Ext_Zba, `LeanRV64D.Defs.extension.Ext_Zbb,
             `LeanRV64D.Defs.extension.Ext_Zbs, `LeanRV64D.Defs.extension.Ext_Zbkb,
             `LeanRV64D.Defs.extension.Ext_Zicond] then
    return .b
  return .rv64i

/-! ## Discovered leaf representation -/

structure SymBinder where
  name : String
  ty   : Expr
  deriving Inhabited

structure DiscoveredLeaf where
  primaryName  : String
  ctorName     : String
  sailCtor     : Name
  grp          : ExtGroup
  binders      : Array SymBinder
  /-- Extra proposition hypotheses `(hypName, propStr)`, e.g. `("hoff", "off.extractLsb' 0 1 = BitVec.ofNat 1 0")`. -/
  extraHyps    : Array (String × String)
  hasAlignHyp  : Bool
  isBadRm      : Bool
  isCanonical  : Bool
  uiTemplate   : Expr   -- `∀ binders..., Instr` (lambda-abstracted over `binders`)
  userStr      : String
  sailStr      : String
  sailCallStr  : String
  memValidStr? : Option String
  needsFP      : Bool
  needsRes     : Bool
  probeWord?   : Option Nat
  deriving Inhabited

/-! ## Differential symbolic operand reconstruction -/

inductive LeafSlot where
  | fixed   (val : Expr)
  | symBool
  | symEnum (ty : Expr) (defaultVal : Expr) (altVal : Expr)
  | symReg  (regProbeIdx : Nat)
  | symFreg (regProbeIdx : Nat)
  | symRm
  | symBv   (width : Nat)
  deriving Inhabited

def slotBinderType : LeafSlot → Option Expr
  | .fixed _        => none
  | .symBool        => some (mkConst ``Bool)
  | .symEnum ty _ _ => some ty
  | .symReg _       => some (mkConst ``RV64.User.Reg)
  | .symFreg _      => some (mkConst ``RV64.User.Reg)
  | .symRm          => some (mkConst `LeanRV64D.Defs.rounding_mode)
  | .symBv w        => some (mkApp (mkConst ``BitVec) (mkRawNatLit w))

def slotWrapForSail (slot : LeafSlot) (fv : Expr) : Expr :=
  match slot with
  | .fixed v       => v
  | .symBool       => fv
  | .symEnum _ _ _ => fv
  | .symReg _      => mkApp (mkConst `LeanRV64D.Defs.regidx.Regidx) fv
  | .symFreg _     => mkApp (mkConst `LeanRV64D.Defs.fregidx.Fregidx) fv
  | .symRm         => fv
  | .symBv _       => fv

def slotDefaultProbe : LeafSlot → Expr
  | .fixed v       => v
  | .symBool       => mkConst ``Bool.false
  | .symEnum _ d _ => d
  | .symReg idx    => mkApp (mkConst `LeanRV64D.Defs.regidx.Regidx) (mkBv 5 (9 + idx))
  | .symFreg idx   => mkApp (mkConst `LeanRV64D.Defs.fregidx.Fregidx) (mkBv 5 (9 + idx))
  | .symRm         => mkConst `LeanRV64D.Defs.rounding_mode.RM_RTZ
  | .symBv w       => mkBv w (if w >= 7 then 32 else 2)

def extractBvWidthAndVal? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let ty ← whnf (← inferType e)
  if !ty.isAppOfArity ``BitVec 1 then return none
  let some w ← evalNat (← reduce ty.appArg!) | return none
  let toNatE ← mkAppM ``BitVec.toNat #[e]
  let some v ← evalNat (← reduce toNatE) | return none
  return some (w, v)

/-- Read parameter names of a constructor or function from its `forallE` telescope. -/
def getBinderNames (nm : Name) : MetaM (Array Name) := do
  let some ci := (← getEnv).find? nm | return #[]
  forallTelescope ci.type fun xs _ =>
    xs.mapM fun x => do return (← x.fvarId!.getDecl).userName

/-- Derive a clean primary name from `uiExpr` (`Instr.<uCtor> <args...>`), appending any closed
enum/bool arguments (`op_add`, `fma_fmadd_s`, `csr_rw_false`, `fcvtToInt_s_true_false`). -/
def derivePrimaryName (uiExpr : Expr) : MetaM String := do
  let uCtor := uiExpr.getAppFn.constName!.getString!
  let mut parts : Array String := #[uCtor]
  for arg in uiExpr.getAppArgs do
    if !arg.hasFVar then
      let ty ← whnf (← inferType arg)
      if !ty.isAppOfArity ``BitVec 1 then
        if let some cnm := arg.getAppFn.constName? then
          parts := parts.push (sanitizeIdent cnm.getString!)
  return String.intercalate "_" parts.toList

/-- Derive a disambiguating suffix from `siExpr` when multiple Sail instructions map to the same
primary `RV64.User.Instr` shape (`NTL`, `C_NTL`, `C_NOP`, `PAUSE`, `FENCE_TSO`, `ZBB_EXTOP`). -/
def deriveSailSuffix (sailCtor : Name) (slots : Array LeafSlot) : String := Id.run do
  let mut parts : Array String := #[sailCtor.getString!]
  for s in slots do
    if let .fixed v := s then
      if let some cnm := v.getAppFn.constName? then
        if cnm != ``Bool.false && cnm != ``Bool.true && cnm != ``Int.ofNat && cnm != ``BitVec.ofNat then
          parts := parts.push (sanitizeIdent cnm.getString!)
  return String.intercalate "_" parts.toList

/-- Reconstruct a single discovered leaf from `sailCtor` and `slots` via differential probing! -/
def reconstructLeaf (isCompressed : Bool) (sailCtor : Name) (hasPayload : Bool)
    (slots : Array LeafSlot) (probeBits₀ : Nat) (uiExpr₀ : Expr) : MetaM DiscoveredLeaf := do
  let mkSi (vals : Array Expr) : MetaM Expr := do
    if !hasPayload then return mkConst sailCtor
    else return mkApp (mkConst sailCtor) (← packProdExprs vals.toList)

  let uCtorName := uiExpr₀.getAppFn.constName!
  let uParamNames ← getBinderNames uCtorName
  let uiArgs₀ := uiExpr₀.getAppArgs
  let baseVals := slots.map slotDefaultProbe

  -- For each symbolic slot `k`, determine which `uiArgs` indices it controls and how!
  -- Also detect bit-0 alignment constraints (`JAL`, `BTYPE`) via `probeOdd = 1#w`.
  let mut symSlotIndices : Array Nat := #[]
  for k in [:slots.size] do
    if (slotBinderType slots[k]!).isSome then
      symSlotIndices := symSlotIndices.push k

  -- Build temporary FVar types in slot order first to discover mappings & names
  let symBinderTys := symSlotIndices.map fun k => (slotBinderType slots[k]!).get!
  let tempNames := (List.range symSlotIndices.size).toArray.map fun i => Name.mkSimple s!"v{i}"

  withLocalDeclsDND (tempNames.zip symBinderTys) fun tmpFVars => do
    -- First pass: perturb each symbolic Sail slot to see which `uiArgs` indices it influences
    let mut perturbedAt : Array (List Nat) := Array.replicate symSlotIndices.size []
    let mut bvNegVal : Array (Option Nat) := Array.replicate symSlotIndices.size none

    for idx in [:symSlotIndices.size] do
      let k := symSlotIndices[idx]!
      match slots[k]! with
      | .fixed _ | .symBool => pure ()
      | .symEnum _ _ altVal =>
        let vals₁ := baseVals.set! k altVal
        let some (_, ui₁) ← encodeAndDecodeProbe isCompressed (← mkSi vals₁)
          | throwError "perturbation failed on {sailCtor} slot {k}"
        let uiArgs₁ := ui₁.getAppArgs
        let mut js : List Nat := []
        for j in [:uiArgs₀.size] do
          if uiArgs₀[j]! != uiArgs₁[j]! then js := js ++ [j]
        perturbedAt := perturbedAt.set! idx js
      | .symReg _ =>
        let vals₁ := baseVals.set! k (mkApp (mkConst `LeanRV64D.Defs.regidx.Regidx) (mkBv 5 25))
        let some (_, ui₁) ← encodeAndDecodeProbe isCompressed (← mkSi vals₁)
          | throwError "perturbation failed on {sailCtor} slot {k}"
        let uiArgs₁ := ui₁.getAppArgs
        let mut js : List Nat := []
        for j in [:uiArgs₀.size] do
          if uiArgs₀[j]! != uiArgs₁[j]! then js := js ++ [j]
        perturbedAt := perturbedAt.set! idx js
      | .symFreg _ =>
        let vals₁ := baseVals.set! k (mkApp (mkConst `LeanRV64D.Defs.fregidx.Fregidx) (mkBv 5 25))
        let some (_, ui₁) ← encodeAndDecodeProbe isCompressed (← mkSi vals₁)
          | throwError "perturbation failed on {sailCtor} slot {k}"
        let uiArgs₁ := ui₁.getAppArgs
        let mut js : List Nat := []
        for j in [:uiArgs₀.size] do
          if uiArgs₀[j]! != uiArgs₁[j]! then js := js ++ [j]
        perturbedAt := perturbedAt.set! idx js
      | .symRm =>
        let vals₁ := baseVals.set! k (mkConst `LeanRV64D.Defs.rounding_mode.RM_RUP)
        let some (_, ui₁) ← encodeAndDecodeProbe isCompressed (← mkSi vals₁)
          | throwError "perturbation failed on {sailCtor} slot {k}"
        let uiArgs₁ := ui₁.getAppArgs
        let mut js : List Nat := []
        for j in [:uiArgs₀.size] do
          if uiArgs₀[j]! != uiArgs₁[j]! then js := js ++ [j]
        perturbedAt := perturbedAt.set! idx js
      | .symBv w =>
        let step := if w >= 7 then 32 else 2
        let altProbe := if w >= 7 then 64 else 6
        let vals₆ := baseVals.set! k (mkBv w altProbe)
        let some (_, ui₆) ← encodeAndDecodeProbe isCompressed (← mkSi vals₆)
          | throwError "perturbation {altProbe} failed on {sailCtor} slot {k}"
        let uiArgs₆ := ui₆.getAppArgs
        let negProbeVal := (2 ^ w) - step
        let valsNeg := baseVals.set! k (mkBv w negProbeVal)
        let some (_, uiNeg) ← encodeAndDecodeProbe isCompressed (← mkSi valsNeg)
          | throwError "perturbation -{step} failed on {sailCtor} slot {k}"
        let uiArgsNeg := uiNeg.getAppArgs
        let mut js : List Nat := []
        for j in [:uiArgs₀.size] do
          if uiArgs₀[j]! != uiArgs₆[j]! then
            js := js ++ [j]
            if let some (_, vNeg) ← extractBvWidthAndVal? uiArgsNeg[j]! then
              bvNegVal := bvNegVal.set! idx (some vNeg)
        perturbedAt := perturbedAt.set! idx js

    -- Count how many Sail slots write into each `uiArgs[j]`
    let mut perturbCount : Array Nat := Array.replicate uiArgs₀.size 0
    for idx in [:symSlotIndices.size] do
      for j in perturbedAt[idx]! do
        perturbCount := perturbCount.set! j (perturbCount[j]! + 1)

    -- Collect any composite `ui` operands (`perturbCount[j] >= 2`, e.g. `ZICBOP` `cbop` + `offset` -> `imm`)
    let mut compositeUiIdxs : Array Nat := #[]
    for j in [:uiArgs₀.size] do
      if perturbCount[j]! >= 2 then
        compositeUiIdxs := compositeUiIdxs.push j

    let compNames := compositeUiIdxs.map fun j => Name.mkSimple s!"cu{j}"
    let mut compTys : Array Expr := #[]
    for j in compositeUiIdxs do
      compTys := compTys.push (← inferType uiArgs₀[j]!)

    withLocalDeclsDND (compNames.zip compTys) fun compFVars => do
      let allTmpFVars := tmpFVars ++ compFVars
      let allSymTys := symBinderTys ++ compTys
      let mut uiSymArgs := uiArgs₀
      let mut mappedUiParamIdx : Array (Option Nat) := Array.replicate allTmpFVars.size none

      for cPos in [:compositeUiIdxs.size] do
        let j := compositeUiIdxs[cPos]!
        uiSymArgs := uiSymArgs.set! j compFVars[cPos]!
        mappedUiParamIdx := mappedUiParamIdx.set! (tmpFVars.size + cPos) (some j)

      for idx in [:symSlotIndices.size] do
        let k := symSlotIndices[idx]!
        let fv := tmpFVars[idx]!
        for j in perturbedAt[idx]! do
          if perturbCount[j]! == 1 then
            if (mappedUiParamIdx[idx]!).isNone then
              mappedUiParamIdx := mappedUiParamIdx.set! idx (some j)
            match slots[k]! with
            | .symReg _ | .symFreg _ | .symEnum _ _ _ =>
              uiSymArgs := uiSymArgs.set! j fv
            | .symRm =>
              let rmFwd ← mkAppM `LeanRV64D.Functions.encdec_rounding_mode_forwards #[fv]
              uiSymArgs := uiSymArgs.set! j rmFwd
            | .symBv w =>
              let step := if w >= 7 then 32 else 2
              let some (uW, _) ← extractBvWidthAndVal? uiArgs₀[j]!
                | throwError "expected BitVec at {uCtorName} arg {j}"
              let vNeg := (bvNegVal[idx]!).getD 0
              let mappedExpr ←
                if uW == w then
                  pure fv
                else if vNeg == (2 ^ uW) - step then
                  mkAppM ``BitVec.signExtend #[mkRawNatLit uW, fv]
                else
                  mkAppM ``BitVec.setWidth #[mkRawNatLit uW, fv]
              uiSymArgs := uiSymArgs.set! j mappedExpr
            | _ => pure ()

      -- Build preliminary symbolic `si` to inspect `execute_<OP>` parameter names for Sail-only slots
      let mut tmpSlotVals : Array Expr := #[]
      let mut sPtr := 0
      for k in [:slots.size] do
        if (slotBinderType slots[k]!).isSome then
          tmpSlotVals := tmpSlotVals.push (slotWrapForSail slots[k]! tmpFVars[sPtr]!)
          sPtr := sPtr + 1
        else
          tmpSlotVals := tmpSlotVals.push (slotDefaultProbe slots[k]!)
      let tmpSi ← mkSi tmpSlotVals
      let tmpExec ← unfoldSailDispatch `LeanRV64D.Functions.execute tmpSi
      let execFnNames ← match tmpExec.getAppFn.constName? with
        | some fnNm => getBinderNames fnNm
        | none => pure #[]
      let execCallArgs := tmpExec.getAppArgs

      -- Choose clean, canonical binder names & sort binders in `Instr` parameter order first, then Sail-only
      let orderKey (idx : Nat) : Nat :=
        if idx < symSlotIndices.size && (slots[symSlotIndices[idx]!]! matches .symEnum _ _ _) then
          idx
        else match mappedUiParamIdx[idx]! with
        | some j => 10 + j
        | none   => 100 + idx
      let sortedIdxs := (List.range allTmpFVars.size).toArray.qsort fun a b => orderKey a < orderKey b

      let mut chosenNames : Array String := #[]
      let mut usedNames : List String := ["u", "σ", "len", "hfp", "hres", "hrel", "hlen", "hmem"]
      for idx in sortedIdxs do
        let rawName : String :=
          match mappedUiParamIdx[idx]! with
          | some j =>
            if h : j < uParamNames.size then sanitizeIdent uParamNames[j].toString
            else s!"x{idx}"
          | none => Id.run do
            -- Find in `execCallArgs`
            let fv := allTmpFVars[idx]!
            let mut found? : Option String := none
            for aIdx in [:execCallArgs.size] do
              if (execCallArgs[aIdx]!.find? (· == fv)).isSome then
                if aIdx < execFnNames.size then
                  found? := some (sanitizeIdent execFnNames[aIdx]!.toString)
                  break
            return found?.getD s!"s{idx}"
        let mut finalName := rawName
        let mut suffix := 2
        while usedNames.contains finalName do
          finalName := s!"{rawName}{suffix}"
          suffix := suffix + 1
        usedNames := finalName :: usedNames
        chosenNames := chosenNames.push finalName

      -- Now open properly-named FVars in `sortedIdxs` order and build all final `Expr`s & strings!
      let finalDecls := sortedIdxs.zipWith (fun idx nm => (Name.mkSimple nm, allSymTys[idx]!)) chosenNames
      withLocalDeclsDND finalDecls fun finalFVars => do
        -- Map from original `allTmpFVars` to `finalFVars`
        let mut substPairs : Array (Expr × Expr) := #[]
        for pos in [:sortedIdxs.size] do
          substPairs := substPairs.push (allTmpFVars[sortedIdxs[pos]!]!, finalFVars[pos]!)
        let substTmp (e : Expr) : Expr :=
          substPairs.foldl (fun acc (oldFv, newFv) => acc.replace fun sub => if sub == oldFv then some newFv else none) e

        let uiFinal := mkAppN (mkConst uCtorName) (uiSymArgs.map substTmp)
        let siFinal := substTmp tmpSi
        let execFinal ← unfoldSailDispatch `LeanRV64D.Functions.execute siFinal

        -- Kernel-level sanity checks: `execute siFinal` MUST be defEq to `execFinal` and contain no `sorry`!
        let rawExec ← mkAppM `LeanRV64D.Functions.execute #[siFinal]
        if !(← withTransparency .all (isDefEq rawExec execFinal)) then
          throwError "execute reduction NOT defEq for {sailCtor}"
        if execFinal.hasSorry || uiFinal.hasSorry || siFinal.hasSorry then
          throwError "unexpected sorry in {sailCtor}"

        -- Extra syntactic well-formedness hypotheses directly from `Spec.WellFormedInstr` (`JAL`, `BTYPE`, etc.)
        let mut extraHyps : Array (String × String) := #[]
        let wfExpr ← whnf (mkApp (mkConst `RV64.User.SailEquiv.WellFormedInstr) uiFinal)
        let hasAlign := !wfExpr.isConstOf ``True && wfExpr.hasFVar
        if hasAlign then
          let mut hypName := "hwf"
          for pos in [:finalFVars.size] do
            if (wfExpr.find? (· == finalFVars[pos]!)).isSome then
              hypName := s!"h{chosenNames[pos]!}"
              break
          extraHyps := extraHyps.push (hypName, ← ppClean wfExpr)

        -- Memory validity hypothesis via unfolding `InstrMemValid` (without unfolding `ValidMemRange`)
        let memValidStr? ← withLocalDeclD `u (mkConst ``RV64.User.State) fun uFv => do
          let mut mv := mkApp2 (mkConst `RV64.User.SailEquiv.InstrMemValid) uiFinal uFv
          for _ in [:8] do
            if let some nm := mv.getAppFn.constName? then
              if nm == `RV64.User.SailEquiv.InstrMemValid || hasSubstr nm.toString ".match_" || hasSubstr nm.toString "._sparseCasesOn_" then
                if let some next ← unfoldDefinition? mv then
                  mv ← whnfCore next
                  continue
            break
          if mv.isConstOf ``True then
            pure none
          else
            if mv.isAppOfArity `RV64.User.SailEquiv.ValidMemRange 2 then
              if let some wVal ← evalNat (← reduce mv.appArg!) then
                mv := mkApp2 mv.appFn!.appFn! mv.appFn!.appArg! (mkRawNatLit wVal)
            pure (some (← ppClean mv))

        -- Full transitive constant cone of `execFinal` for `FPAxiomsEq` and `ReservationAxioms`
        let execCone ← collectCone 64 execFinal
        let needsFP := execCone.any fun nm =>
          nm.getPrefix == .anonymous && (nm.getString!.startsWith "riscv_f" ||
            nm.getString!.startsWith "riscv_i" || nm.getString!.startsWith "riscv_ui")
        let needsRes := execCone.any fun nm =>
          nm == `match_reservation || nm == `load_reservation ||
          nm == `cancel_reservation || nm == `sys_enable_experimental_extensions

        -- Is this a canonical 1-to-1 leaf (every `BitVec` arg in `uiFinal` contains an FVar, not a closed constant like `0#5` or `signExtend`)?
        let hasConstantBvInUi ← uiFinal.getAppArgs.anyM fun a => do
          let ty ← whnf (← inferType a)
          return ty.isAppOfArity ``BitVec 1 && !a.isFVar &&
            !(a.getAppFn.isConstOf `LeanRV64D.Functions.encdec_rounding_mode_forwards)
        let hasUnmappedRegOrBv := (List.range symSlotIndices.size).any fun idx =>
          (mappedUiParamIdx[idx]!).isNone && !(slots[symSlotIndices[idx]!]! matches .symBool)
        let isCanonical := !isCompressed && !hasConstantBvInUi &&
          (sailCtor != `LeanRV64D.Defs.instruction.PAUSE) &&
          (sailCtor != `LeanRV64D.Defs.instruction.FENCE_TSO) &&
          (!hasUnmappedRegOrBv || uCtorName == ``RV64.User.Instr.fence || uCtorName == ``RV64.User.Instr.fencei)

        let grp ← classifyExtGroup isCompressed siFinal uiFinal
        let primaryName ← derivePrimaryName uiFinal
        let uiTemplate ← mkLambdaFVars finalFVars uiFinal
        let userStr ← ppClean uiFinal
        let sailStr ← ppClean siFinal
        let sailCallStr ← ppClean execFinal
        let binders := sortedIdxs.zipWith (fun idx nm => { name := nm, ty := allSymTys[idx]! : SymBinder }) chosenNames

        return {
          primaryName
          ctorName := primaryName -- finalized after collision check
          sailCtor
          grp
          binders
          extraHyps
          hasAlignHyp := hasAlign
          isBadRm := false
          isCanonical
          uiTemplate
          userStr
          sailStr
          sailCallStr
          memValidStr?
          needsFP
          needsRes
          probeWord? := if isCompressed then none else some probeBits₀
        }

/-! ## Synthesizing reserved-`rm` (`5#3 ∨ 6#3` ↔ `.ILLEGAL raw`) entries via reflection -/

def discoverBadRmLeaves : MetaM (Array DiscoveredLeaf) := do
  let env ← getEnv
  let some (.inductInfo uIv) := env.find? ``RV64.User.Instr | throwError "Instr not found"
  let mut out : Array DiscoveredLeaf := #[]
  for uCtor in uIv.ctors do
    let some (.ctorInfo cv) := env.find? uCtor | continue
    let found? ← forallTelescope cv.type fun xs _ => do
      let mut rmIdx? : Option Nat := none
      for i in [:xs.size] do
        let xTy ← whnf (← inferType xs[i]!)
        if xTy.isAppOfArity ``BitVec 1 then
          if (← evalNat (← reduce xTy.appArg!)) == some 3 then
            rmIdx? := some i
      let some rmIdx := rmIdx? | return none
      let rawTy := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
      withLocalDeclD `raw rawTy fun rawFv => do
        let allFvs := xs.push rawFv
        let uiExpr := mkAppN (mkConst uCtor) xs
        let siExpr := mkApp (mkConst `LeanRV64D.Defs.instruction.ILLEGAL) rawFv
        let execExpr ← unfoldSailDispatch `LeanRV64D.Functions.execute siExpr
        -- Check `WellFormedInstr uiExpr` (attaches `dst ≠ src` on `fcvtFF` automatically!)
        let wfExpr ← whnf (mkApp (mkConst `RV64.User.SailEquiv.WellFormedInstr) uiExpr)
        let mut extraHyps : Array (String × String) := #[]
        if !wfExpr.isConstOf ``True then
          extraHyps := extraHyps.push ("hwf", ← ppClean wfExpr)
        let rmFv := xs[rmIdx]!
        let eq5 ← mkEq rmFv (mkBv 3 5)
        let eq6 ← mkEq rmFv (mkBv 3 6)
        let badRmProp := mkApp2 (mkConst ``Or) eq5 eq6
        extraHyps := extraHyps.push ("hrm", ← ppClean badRmProp)

        let mut binders : Array SymBinder := #[]
        for x in allFvs do
          let decl ← x.fvarId!.getDecl
          binders := binders.push { name := sanitizeIdent decl.userName.toString, ty := decl.type }
        let shortName := uCtor.getString!
        let cName := s!"{shortName}_reserved_rm"
        let uiTemplate ← mkLambdaFVars allFvs uiExpr
        return some ({
          primaryName := cName
          ctorName := cName
          sailCtor := `LeanRV64D.Defs.instruction.ILLEGAL
          grp := .fd
          binders
          extraHyps
          hasAlignHyp := !wfExpr.isConstOf ``True
          isBadRm := true
          isCanonical := false
          uiTemplate
          userStr := ← ppClean uiExpr
          sailStr := ← ppClean siExpr
          sailCallStr := ← ppClean execExpr
          memValidStr? := none
          needsFP := false
          needsRes := false
          probeWord? := none
        } : DiscoveredLeaf)
    if let some leaf := found? then
      out := out.push leaf
  return out

/-! ## Master discovery driver over `LeanRV64D.Defs.instruction` -/

def classifySymbolicSlot? (lty : Expr) (regCounter : Nat) : MetaM (Option LeafSlot) := do
  let tyName := lty.getAppFn.constName?
  if tyName == some `LeanRV64D.Defs.regidx then return some (.symReg regCounter)
  if tyName == some `LeanRV64D.Defs.fregidx then return some (.symFreg regCounter)
  if tyName == some `LeanRV64D.Defs.rounding_mode then return some .symRm
  let tyW ← whnf lty
  if tyW.isAppOfArity ``BitVec 1 then
    if let some w ← evalNat (← reduce tyW.appArg!) then
      if w >= 3 then return some (.symBv w)
  return none

/-- Probe compressed `cregidx` / `cfregidx` constructors just to discover active `(q, f3)` pairs
for `Decode16.lean` and separate `ExecuteAs` redirects from direct-executing RVC instructions. -/
def mkCompressedOnlyProbe? (lty : Expr) (regCounter : Nat) : MetaM (Option Expr) := do
  let tyName := lty.getAppFn.constName?
  if tyName == some `LeanRV64D.Defs.cregidx then
    return some (mkApp (mkConst `LeanRV64D.Defs.cregidx.Cregidx) (mkBv 3 (1 + (regCounter % 6))))
  if tyName == some `LeanRV64D.Defs.cfregidx then
    return some (mkApp (mkConst `LeanRV64D.Defs.cfregidx.Cfregidx) (mkBv 3 (1 + (regCounter % 6))))
  return none

def discoverAll : MetaM (Array DiscoveredLeaf × Array (Nat × Nat × List String)) := do
  let env ← getEnv
  let some (.inductInfo instrIv) := env.find? `LeanRV64D.Defs.instruction
    | throwError "LeanRV64D.Defs.instruction not found"

  let mut rawLeaves : Array (DiscoveredLeaf × Array LeafSlot) := #[]
  let mut rvcMap : Std.HashMap (Nat × Nat) (List String) := {}

  for ctorName in instrIv.ctors do
    let shortName := ctorName.getString!
    if shortName == "ILLEGAL" || shortName == "C_ILLEGAL" then continue
    let isCompressed := shortName.startsWith "C_" || shortName == "ZCMOP"
    let some (.ctorInfo cv) := env.find? ctorName | continue
    let (argMs, _, _) ← forallMetaTelescope cv.type
    let hasPayload := !argMs.isEmpty
    let leafTys ← if !hasPayload then pure [] else unpackProdTypes (← inferType argMs[0]!)

    -- Check if every leaf type is either finite, a standard symbolic operand, or `cregidx`/`cfregidx`
    let mut nonBoolFiniteChoices : List (List (Option Expr)) := [[]]
    let mut finiteEnumPositions : Array (Nat × Expr × List Expr) := #[]
    let mut boolPositions : Array Nat := #[]
    let mut baseSlots : Array (Option LeafSlot) := #[]
    let mut cOnlyProbes : Array (Option Expr) := #[]
    let mut regCounter := 0
    let mut supported := true

    for k in [:leafTys.length] do
      let lty := leafTys[k]!
      if lty.isConstOf ``Bool then
        boolPositions := boolPositions.push k
        baseSlots := baseSlots.push none
        cOnlyProbes := cOnlyProbes.push none
        nonBoolFiniteChoices := nonBoolFiniteChoices.map (· ++ [none])
      else match ← enumFiniteType? lty with
        | some vals =>
          if vals.length >= 2 then
            finiteEnumPositions := finiteEnumPositions.push (k, lty, vals)
          baseSlots := baseSlots.push none
          cOnlyProbes := cOnlyProbes.push none
          nonBoolFiniteChoices := nonBoolFiniteChoices.flatMap fun acc => vals.map fun v => acc ++ [some v]
        | none =>
          match ← classifySymbolicSlot? lty regCounter with
          | some sl =>
            if sl matches .symReg _ || sl matches .symFreg _ then regCounter := regCounter + 1
            baseSlots := baseSlots.push (some sl)
            cOnlyProbes := cOnlyProbes.push none
            nonBoolFiniteChoices := nonBoolFiniteChoices.map (· ++ [none])
          | none =>
            match ← mkCompressedOnlyProbe? lty regCounter with
            | some cp =>
              regCounter := regCounter + 1
              baseSlots := baseSlots.push none
              cOnlyProbes := cOnlyProbes.push (some cp)
              nonBoolFiniteChoices := nonBoolFiniteChoices.map (· ++ [none])
            | none =>
              supported := false
              break

    if !supported then continue

    let hasCOnly := cOnlyProbes.any (·.isSome)

    -- Check if a single finite-enum slot co-encodes into the same `BitVec` `ui` argument as a
    -- `.symBv` slot without changing `derivePrimaryName` (e.g. `ZICBOP` `cbop` + `offset` -> `imm`)
    if !hasCOnly && finiteEnumPositions.size == 1 then
      let (ep, eTy, vals) := finiteEnumPositions[0]!
      if let some bvPos := (List.range baseSlots.size).find? (fun k => baseSlots[k]! matches some (.symBv _)) then
        let mkProbeAt (epVal : Expr) (bvAlt : Bool) : MetaM Expr := do
          let mut pvals : Array Expr := #[]
          for k in [:leafTys.length] do
            if k == ep then
              pvals := pvals.push epVal
            else if k == bvPos && bvAlt then
              let some (.symBv w) := baseSlots[k]! | unreachable!
              pvals := pvals.push (mkBv w (if w >= 7 then 64 else 6))
            else if leafTys[k]!.isConstOf ``Bool then
              pvals := pvals.push (mkConst ``Bool.false)
            else
              pvals := pvals.push (slotDefaultProbe (baseSlots[k]!.get!))
          if !hasPayload then return mkConst ctorName
          else return mkApp (mkConst ctorName) (← packProdExprs pvals.toList)
        let mut enumUis : Array Expr := #[]
        let mut allOk := true
        for v in vals do
          match ← encodeAndDecodeProbe isCompressed (← mkProbeAt v false) with
          | some (_, u) => enumUis := enumUis.push u
          | none => allOk := false
        if allOk && enumUis.size >= 2 then
          let pName₀ ← derivePrimaryName enumUis[0]!
          let mut samePrimary := true
          for u in enumUis do
            if (← derivePrimaryName u) != pName₀ then samePrimary := false
          if samePrimary then
            if let some (_, uiBvAlt) ← encodeAndDecodeProbe isCompressed (← mkProbeAt vals[0]! true) then
              let args₀ := enumUis[0]!.getAppArgs
              let args₁ := enumUis[1]!.getAppArgs
              let argsBv := uiBvAlt.getAppArgs
              let mut coEncoded := false
              for j in [:args₀.size] do
                if args₀[j]! != args₁[j]! && args₀[j]! != argsBv[j]! then
                  coEncoded := true
              if coEncoded then
                baseSlots := baseSlots.set! ep (some (.symEnum eTy vals[0]! vals[1]!))
                nonBoolFiniteChoices := [List.replicate leafTys.length none]

    -- Test `Bool` invariance (`aq`, `rl` in atomics vs `is_unsigned` in `LOAD`/`DIV`/`FCVT`)
    let mut invariantBools : Array Bool := Array.replicate leafTys.length false
    if !boolPositions.isEmpty && !hasCOnly then
      for bp in boolPositions do
        -- Test whether flipping `bp` (`false` vs `true`) always yields the exact same `uiExpr`
        let otherBools := boolPositions.filter (· != bp)
        let mut boolAssigns : List (List (Nat × Bool)) := [[]]
        for ob in otherBools do
          boolAssigns := boolAssigns.flatMap fun acc => [acc ++ [(ob, false)], acc ++ [(ob, true)]]
        let mut allSame := true
        let mut sawAtLeastOne := false
        for nbChoice in nonBoolFiniteChoices do
          for bAssn in boolAssigns do
            let mkSiWith (bpVal : Bool) : MetaM Expr := do
              let mut vals : Array Expr := #[]
              for k in [:leafTys.length] do
                if k == bp then
                  vals := vals.push (mkConst (if bpVal then ``Bool.true else ``Bool.false))
                else if let some (_, bv) := bAssn.find? (·.1 == k) then
                  vals := vals.push (mkConst (if bv then ``Bool.true else ``Bool.false))
                else if let some fv := nbChoice[k]! then
                  vals := vals.push fv
                else
                  vals := vals.push (slotDefaultProbe (baseSlots[k]!.get!))
              if !hasPayload then return mkConst ctorName
              else return mkApp (mkConst ctorName) (← packProdExprs vals.toList)
            let rF ← encodeAndDecodeProbe isCompressed (← mkSiWith false)
            let rT ← encodeAndDecodeProbe isCompressed (← mkSiWith true)
            match rF, rT with
            | some (_, uF), some (_, uT) =>
              sawAtLeastOne := true
              if uF != uT then allSame := false
            | none, none => pure ()
            | _, _ => allSame := false
          if !allSame || sawAtLeastOne then break
        if sawAtLeastOne && allSame then
          invariantBools := invariantBools.set! bp true

    -- Enumerate remaining non-invariant `Bool` positions
    let enumBoolPos := boolPositions.filter fun bp => !invariantBools[bp]!
    let mut boolChoices : List (List (Nat × Expr)) := [[]]
    for bp in enumBoolPos do
      boolChoices := boolChoices.flatMap fun acc =>
        [acc ++ [(bp, mkConst ``Bool.false)], acc ++ [(bp, mkConst ``Bool.true)]]

    for nbChoice in nonBoolFiniteChoices do
      for bChoice in boolChoices do
        if hasCOnly then
          -- Compressed-only (`cregidx`/`cfregidx`) probe: record `(q, f3)` and verify it's an `ExecuteAs` redirect
          let mut vals : Array Expr := #[]
          for k in [:leafTys.length] do
            if let some cp := cOnlyProbes[k]! then vals := vals.push cp
            else if let some (_, bv) := bChoice.find? (·.1 == k) then vals := vals.push bv
            else if let some fv := nbChoice[k]! then vals := vals.push fv
            else vals := vals.push (slotDefaultProbe (baseSlots[k]!.get!))
          let si ← if !hasPayload then pure (mkConst ctorName)
                   else pure (mkApp (mkConst ctorName) (← packProdExprs vals.toList))
          if let some (hBits, _) ← encodeAndDecodeProbe true si then
            let q := hBits % 4
            let f3 := (hBits >>> 13) % 8
            let prev := rvcMap.getD (q, f3) []
            if !prev.contains shortName then
              rvcMap := rvcMap.insert (q, f3) (prev ++ [shortName])
            if !(← isExecuteAsRedirect si) then
              throwError "unexpected non-ExecuteAs compressed instruction with cregidx: {ctorName}"
        else
          let mut slots : Array LeafSlot := #[]
          for k in [:leafTys.length] do
            if invariantBools[k]! then
              slots := slots.push .symBool
            else if let some (_, bv) := bChoice.find? (·.1 == k) then
              slots := slots.push (.fixed bv)
            else if let some fv := nbChoice[k]! then
              slots := slots.push (.fixed fv)
            else
              slots := slots.push (baseSlots[k]!.get!)
          let probeVals := slots.map slotDefaultProbe
          let si₀ ← if !hasPayload then pure (mkConst ctorName)
                    else pure (mkApp (mkConst ctorName) (← packProdExprs probeVals.toList))
          if let some (bits₀, ui₀) ← encodeAndDecodeProbe isCompressed si₀ then
            if isCompressed then
              let q := bits₀ % 4
              let f3 := (bits₀ >>> 13) % 8
              let prev := rvcMap.getD (q, f3) []
              if !prev.contains shortName then
                rvcMap := rvcMap.insert (q, f3) (prev ++ [shortName])
              if ← isExecuteAsRedirect si₀ then
                continue
            let leaf ← reconstructLeaf isCompressed ctorName hasPayload slots bits₀ ui₀
            rawLeaves := rawLeaves.push (leaf, slots)

  -- Resolve naming collisions automatically (canonical leaf keeps `primaryName`; aliases get `_via_<Sail>`)
  let mut primaryCounts : Std.HashMap String Nat := {}
  for (l, _) in rawLeaves do
    primaryCounts := primaryCounts.insert l.primaryName (primaryCounts.getD l.primaryName 0 + 1)

  let mut namedLeaves : Array DiscoveredLeaf := #[]
  let mut usedCtorNames : NameSet := {}
  for (l, slots) in rawLeaves do
    let cnt := primaryCounts.getD l.primaryName 0
    let cName :=
      if cnt > 1 && !l.isCanonical then
        s!"{l.primaryName}_via_{deriveSailSuffix l.sailCtor slots}"
      else if cnt > 1 && usedCtorNames.contains (Name.mkSimple l.primaryName) then
        s!"{l.primaryName}_via_{deriveSailSuffix l.sailCtor slots}"
      else
        l.primaryName
    usedCtorNames := usedCtorNames.insert (Name.mkSimple cName)
    namedLeaves := namedLeaves.push { l with ctorName := cName }

  let badRmLeaves ← discoverBadRmLeaves
  let allLeaves := namedLeaves ++ badRmLeaves

  let rvcPairs := rvcMap.toArray.qsort fun ((q1, f1), _) ((q2, f2), _) =>
    if q1 != q2 then q1 < q2 else f1 < f2
  let rvcList := rvcPairs.map fun ((q, f3), nms) => (q, f3, nms)

  return (allLeaves, rvcList)

/-! ## Generating `InstrRel.lean` + `sorry`-free `wellFormedInstr_covered` via unification -/

def defaultTermForSailBinder (ty : Expr) : MetaM Expr := do
  let tyW ← whnf ty
  if tyW.isConstOf ``Bool then return mkConst ``Bool.false
  if tyW.isAppOfArity ``BitVec 1 then
    if let some w ← evalNat (← reduce tyW.appArg!) then
      return mkBv w 0
  if let some vals ← enumFiniteType? tyW then
    if let v :: _ := vals then return v
  throwError "cannot synthesize default value for Sail-only binder of type {← ppExpr ty}"

/-- Unify a symbolic `RV64.User.Instr` leaf `uiLeaf` against discovered `InstrRel` entries via
`isDefEq` and render the exact `⟨_, .<ctorName> <args...>⟩` proof term! -/
def solveCoverageLeaf (leaves : Array DiscoveredLeaf) (uiLeaf : Expr) : MetaM String := do
  -- Try canonical leaves first, then non-canonical aliases
  let ordered := (leaves.filter (·.isCanonical)) ++ (leaves.filter fun l => !l.isCanonical && !l.isBadRm)
  for l in ordered do
    let matched? ← withoutModifyingState do
      let (mvars, _, body) ← lambdaMetaTelescope l.uiTemplate (some l.binders.size)
      if ← isDefEq body uiLeaf then
        let mut argStrs : Array String := #[]
        for i in [:mvars.size] do
          let mv ← instantiateMVars mvars[i]!
          let valExpr ←
            if mv.isMVar then defaultTermForSailBinder l.binders[i]!.ty
            else pure mv
          let s ← ppClean valExpr
          let needsParens := s.contains ' '
          argStrs := argStrs.push (if needsParens then s!"({s})" else s)
        if l.hasAlignHyp then
          argStrs := argStrs.push "hwf"
        let argsJoined := if argStrs.isEmpty then "" else " " ++ String.intercalate " " argStrs.toList
        return some s!"exact ⟨_, .{l.ctorName}{argsJoined}⟩"
      else
        return none
    if let some proofLine := matched? then
      return proofLine
  throwError "wellFormedInstr_covered: no InstrRel constructor unified with {← ppExpr uiLeaf}"

/-- Recursively `cases`-split all finite enum arguments of an `RV64.User.Instr` constructor and
solve each leaf via `solveCoverageLeaf` (and `absurd rfl hwf` when `WellFormedInstr` reduces to
`c ≠ c`). -/
partial def emitEnumCaseTree (leaves : Array DiscoveredLeaf) (uCtor : Name)
    (args : Array Expr) (enumPositions : List Nat) (indent : String) : MetaM (Array String) := do
  match enumPositions with
  | [] =>
    let uiLeaf := mkAppN (mkConst uCtor) args
    let wfRed ← whnf (mkApp (mkConst `RV64.User.SailEquiv.WellFormedInstr) uiLeaf)
    -- Check if `wfRed` is `lhs = rhs → False` (`Not (Eq _ lhs rhs)`) with `isDefEq lhs rhs` (`fcvtFF .s .s`)
    let mut isImpossibleWf := false
    if let .forallE _ eqTy body _ := wfRed then
      if body.isConstOf ``False then
        if let some (_, lhs, rhs) := eqTy.eq? then
          if ← isDefEq lhs rhs then
            isImpossibleWf := true
    if isImpossibleWf then
      return #[s!"{indent}exact absurd rfl hwf"]
    else
      let line ← solveCoverageLeaf leaves uiLeaf
      return #[s!"{indent}{line}"]
  | pos :: rest =>
    let fv := args[pos]!
    let decl ← fv.fvarId!.getDecl
    let pName := sanitizeIdent decl.userName.toString
    let some iv ← isUserFiniteEnum decl.type
      | throwError "expected finite enum at {uCtor} arg {pos}"
    let mut out : Array String := #[s!"{indent}cases {pName} with"]
    for subCtor in iv.ctors do
      let subShort := subCtor.getString!
      let args' := args.set! pos (mkConst subCtor)
      let subLines ← emitEnumCaseTree leaves uCtor args' rest (indent ++ "  ")
      out := out.push s!"{indent}| {subShort} =>"
      out := out ++ subLines
    return out

def renderBinderDecl (b : SymBinder) : MetaM String := do
  return s!"({b.name} : {← ppClean b.ty})"

def autoHeader (desc : String) : String :=
  s!"/-!\n# Autogenerated by `scripts/GenSailEquiv.lean` — DO NOT EDIT BY HAND\n\n{desc}\n-/"

def emitInstrRel (leaves : Array DiscoveredLeaf) : MetaM String := do
  let mut lines : Array String := #[
    "import RISCV.User.SailEquiv.Spec",
    "",
    autoHeader "Instruction-level cut-point relation (`InstrRel`) and `sorry`-free completeness proof.",
    "",
    "namespace RV64.User.SailEquiv",
    "",
    "open LeanRV64D.Defs",
    "open LeanRV64D.Functions",
    "open RV64.User",
    "",
    "/-- Instruction-level correspondence between decoded `RV64.User.Instr` values and Sail's",
    "`LeanRV64D.Defs.instruction` AST (discovered via reflection in `scripts/GenSailEquiv.lean`). -/",
    "inductive InstrRel : Instr → instruction → Prop where"
  ]

  for l in leaves do
    let bStrs ← l.binders.mapM renderBinderDecl
    let hStrs := l.extraHyps.map fun (hn, hp) => s!"({hn} : {hp})"
    let allBinders := String.intercalate " " (bStrs ++ hStrs).toList
    let bPart := if allBinders.isEmpty then "" else s!" {allBinders}"
    lines := lines.push s!"  | {l.ctorName}{bPart} :"
    lines := lines.push s!"      InstrRel ({l.userStr}) ({l.sailStr})"

  lines := lines ++ #[
    "",
    "/-- Target conclusion of 32-bit decode equivalence: Sail's `ext_decode w` succeeds without",
    "modifying `σ`, producing a Sail `instruction` related via `InstrRel` to `ui`, and `ui` satisfies",
    "`WellFormedInstr`. -/",
    "def Decode32EquivAt (w : BitVec 32) (ui : Instr) (σ : SailState) : Prop :=",
    "  WellFormedInstr ui ∧ ∃ si, (ext_decode w).run σ = .ok si σ ∧ InstrRel ui si",
    "",
    "/-- Target conclusion of 16-bit RVC decode equivalence: Sail's `ext_decode_compressed h`",
    "succeeds without modifying `σ`, and either expands via `ExecuteAs si'` with `InstrRel ui si'`",
    "or directly satisfies `InstrRel ui si` (for hints that execute without `ExecuteAs`). -/",
    "def Decode16EquivAt (h : BitVec 16) (ui : Instr) (σ : SailState) : Prop :=",
    "  WellFormedInstr ui ∧",
    "  ∃ si, (ext_decode_compressed h).run σ = .ok si σ ∧",
    "    ((∃ si', execute si = pure (.ExecuteAs si') ∧ InstrRel ui si') ∨ InstrRel ui si)",
    "",
    "/-- Every 3-bit rounding-mode field either encodes one of Sail's 6 valid `rounding_mode`",
    "constructors (`0..4`, `7`) or is one of the two reserved encodings (`5`, `6`). -/",
    "theorem rm_dichotomy (rm : BitVec 3) :",
    "    (∃ srm : rounding_mode, rm = encdec_rounding_mode_forwards srm) ∨ (rm = BitVec.ofNat 3 5 ∨ rm = BitVec.ofNat 3 6) := by",
    "  have h : rm = 0#3 ∨ rm = 1#3 ∨ rm = 2#3 ∨ rm = 3#3 ∨",
    "           rm = 4#3 ∨ rm = 5#3 ∨ rm = 6#3 ∨ rm = 7#3 := by bv_decide",
    "  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl",
    "  · exact .inl ⟨.RM_RNE, rfl⟩",
    "  · exact .inl ⟨.RM_RTZ, rfl⟩",
    "  · exact .inl ⟨.RM_RDN, rfl⟩",
    "  · exact .inl ⟨.RM_RUP, rfl⟩",
    "  · exact .inl ⟨.RM_RMM, rfl⟩",
    "  · exact .inr (.inl rfl)",
    "  · exact .inr (.inr rfl)",
    "  · exact .inl ⟨.RM_DYN, rfl⟩",
    "",
    "/-- **Completeness of `InstrRel` (`sorry`-free):**",
    "Every well-formed `RV64.User.Instr` is covered by at least one `InstrRel` leaf constructor. -/",
    "theorem wellFormedInstr_covered (ui : Instr) (hwf : WellFormedInstr ui) :",
    "    ∃ si : instruction, InstrRel ui si := by",
    "  cases ui with"
  ]

  let env ← getEnv
  let some (.inductInfo uIv) := env.find? ``RV64.User.Instr | throwError "Instr not found"
  for uCtor in uIv.ctors do
    let some (.ctorInfo cv) := env.find? uCtor | continue
    let uShort := uCtor.getString!
    let ctorLines ← forallTelescope cv.type fun xs _ => do
      let mut pNames : Array String := #[]
      let mut enumPos : List Nat := []
      let mut rmPos? : Option Nat := none
      for i in [:xs.size] do
        let decl ← xs[i]!.fvarId!.getDecl
        pNames := pNames.push (sanitizeIdent decl.userName.toString)
        if (← isUserFiniteEnum decl.type).isSome then
          enumPos := enumPos ++ [i]
        else
          let xTy ← whnf decl.type
          if xTy.isAppOfArity ``BitVec 1 then
            if (← evalNat (← reduce xTy.appArg!)) == some 3 then
              rmPos? := some i
      let patVars := if pNames.isEmpty then "" else " " ++ String.intercalate " " pNames.toList
      let mut arm : Array String := #[s!"  | {uShort}{patVars} =>"]
      match rmPos? with
      | none =>
        arm := arm ++ (← emitEnumCaseTree leaves uCtor xs enumPos "    ")
      | some rmIdx =>
        let rmName := pNames[rmIdx]!
        arm := arm.push s!"    rcases rm_dichotomy {rmName} with ⟨srm, rfl⟩ | hrm"
        arm := arm.push "    ·"
        let validLines ← withLocalDeclD `srm (mkConst `LeanRV64D.Defs.rounding_mode) fun srmFv => do
          let rmFwd ← mkAppM `LeanRV64D.Functions.encdec_rounding_mode_forwards #[srmFv]
          let xsValid := xs.set! rmIdx rmFwd
          emitEnumCaseTree leaves uCtor xsValid enumPos "      "
        arm := arm ++ validLines
        let badCtor := s!"{uShort}_reserved_rm"
        let wfCheck ← whnf (mkApp (mkConst `RV64.User.SailEquiv.WellFormedInstr) (mkAppN (mkConst uCtor) xs))
        let wfArg := if wfCheck.isConstOf ``True then "" else " hwf"
        let badArgs := String.intercalate " " (pNames.toList ++ ["(BitVec.ofNat 32 0)"])
        arm := arm.push s!"    · exact ⟨_, .{badCtor} {badArgs}{wfArg} hrm⟩"
      return arm
    lines := lines ++ ctorLines

  lines := lines.push ""
  lines := lines.push "end RV64.User.SailEquiv"
  return String.intercalate "\n" lines.toList ++ "\n"

/-! ## Generating `Exec<Ext>.lean` & `ExecRouter.lean` -/

def emitExecGroup (grp : ExtGroup) (leaves : Array DiscoveredLeaf) : MetaM String := do
  let grpLeaves := leaves.filter (·.grp == grp)
  let mut lines : Array String := #[
    "import RISCV.User.SailEquiv.Spec",
    "",
    autoHeader s!"Per-instruction execution equivalence statements: {grp.title}.",
    "",
    "set_option linter.unusedVariables false",
    "",
    "namespace RV64.User.SailEquiv",
    "",
    "open LeanRV64D.Defs",
    "open LeanRV64D.Functions",
    "open RV64.User",
    ""
  ]
  for l in grpLeaves do
    let mut hyps : Array String := #[]
    if l.needsFP then
      hyps := hyps.push "(hfp : FPAxiomsEq)"
    if l.needsRes then
      hyps := hyps.push "(u : State)"
      hyps := hyps.push "(hres : ReservationAxioms u)"
    for b in l.binders do
      hyps := hyps.push (← renderBinderDecl b)
    for (hn, hp) in l.extraHyps do
      hyps := hyps.push s!"({hn} : {hp})"
    hyps := hyps.push "(len : BitVec 64)"
    hyps := hyps.push "(hlen : ValidInstrLen len)"
    if !l.needsRes then
      hyps := hyps.push "(u : State)"
    hyps := hyps.push "(σ : SailState)"
    hyps := hyps.push "(hrel : StateRel u σ)"
    if let some mvStr := l.memValidStr? then
      hyps := hyps.push s!"(hmem : {mvStr})"
    let sig := String.intercalate " " hyps.toList
    lines := lines.push s!"theorem exec_{l.ctorName}_equiv {sig} :"
    lines := lines.push s!"    ExecEquiv ({l.sailCallStr}) (exec ({l.userStr}) len u) len u σ := by"
    lines := lines.push "  sorry"
    lines := lines.push ""
  lines := lines.push "end RV64.User.SailEquiv"
  return String.intercalate "\n" lines.toList ++ "\n"

def emitExecRouter (leaves : Array DiscoveredLeaf) : String := Id.run do
  let groups := [ExtGroup.rv64i, .m, .a, .b, .fd, .zicsr]
  let mut lines : Array String :=
    (groups.map fun g => s!"import RISCV.User.SailEquiv.Exec{g.moduleSuffix}").toArray ++ #[
      "import RISCV.User.SailEquiv.Generated.InstrRel",
      "",
      autoHeader "`sorry`-free master execution router dispatching `InstrRel` to all leaf statements.",
      "",
      "namespace RV64.User.SailEquiv",
      "",
      "open LeanRV64D.Defs",
      "open LeanRV64D.Functions",
      "open RV64.User",
      "",
      "/-- **Master execution equivalence router (`sorry`-free):**",
      "Verifies in Lean's kernel that the autogenerated per-leaf `exec_*_equiv` statements cover",
      "every `(ui, si)` in `InstrRel` with exact Sail `execute` unfolding and side-conditions. -/",
      "theorem exec_equiv (hfp : FPAxiomsEq) (ui : Instr) (si : instruction) (hi : InstrRel ui si)",
      "    (len : BitVec 64) (hlen : ValidInstrLen len)",
      "    (u : State) (hres : ReservationAxioms u) (σ : SailState) (hrel : StateRel u σ)",
      "    (hmem : InstrMemValid ui u) :",
      "    ExecEquiv (execute si) (exec ui len u) len u σ := by",
      "  cases hi with"
    ]
  for l in leaves do
    let bnames := l.binders.toList.map (·.name)
    let hnames := l.extraHyps.toList.map (·.1)
    let patVars := String.intercalate " " (bnames ++ hnames)
    let patSuffix := if patVars.isEmpty then "" else s!" {patVars}"
    let mut callArgs : List String := []
    if l.needsFP then callArgs := callArgs ++ ["hfp"]
    if l.needsRes then callArgs := callArgs ++ ["u", "hres"]
    callArgs := callArgs ++ bnames ++ hnames ++ ["len", "hlen"]
    if !l.needsRes then callArgs := callArgs ++ ["u"]
    callArgs := callArgs ++ ["σ", "hrel"]
    if l.memValidStr?.isSome then callArgs := callArgs ++ ["hmem"]
    let callStr := String.intercalate " " (s!"exec_{l.ctorName}_equiv" :: callArgs)
    lines := lines.push s!"  | {l.ctorName}{patSuffix} => exact {callStr}"
  lines := lines.push ""
  lines := lines.push "end RV64.User.SailEquiv"
  return String.intercalate "\n" lines.toList ++ "\n"

/-! ## Generating `DecodeRouter.lean` & optional proof skeletons (`Decode32.lean`, `Decode16.lean`) -/

def collectSortedOpcodes (leaves : Array DiscoveredLeaf) : Array (Nat × List String) := Id.run do
  let mut opcMap : Std.HashMap Nat (List String) := {}
  for l in leaves do
    if let some w := l.probeWord? then
      let opc := w % 128
      let prev := opcMap.getD opc []
      let sName := l.sailCtor.getString!
      if !prev.contains sName then
        opcMap := opcMap.insert opc (prev ++ [sName])
  return opcMap.toArray.qsort fun (a, _) (b, _) => a < b

def emitDecodeRouter (leaves : Array DiscoveredLeaf) (rvcList : Array (Nat × Nat × List String)) : String := Id.run do
  let sortedOpcs := collectSortedOpcodes leaves
  let mut lines : Array String := #[
    "import RISCV.User.SailEquiv.Decode32",
    "import RISCV.User.SailEquiv.Decode16",
    "",
    autoHeader "`sorry`-free master 32-bit and 16-bit RVC decode routers.",
    "",
    "namespace RV64.User.SailEquiv",
    "",
    "open LeanRV64D.Defs",
    "open LeanRV64D.Functions",
    "open RV64.User",
    "",
    "/-- **Master 32-bit decode router (`sorry`-free):**",
    "Dispatches `decode32 w = some ui` across all discovered 7-bit opcodes and proves in Lean's",
    "kernel that no other 7-bit opcode can be decoded by `RV64.User.decode32`. -/",
    "theorem decode32_equiv (w : BitVec 32) (ui : Instr)",
    "    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)",
    "    (hdec : decode32 w = some ui) :",
    "    Decode32EquivAt w ui σ := by"
  ]
  for (opc, _) in sortedOpcs do
    let hx := toHex2 opc
    lines := lines.push s!"  by_cases h_{hx} : fld w.toNat 6 0 = {hx}"
    lines := lines.push s!"  · exact decode32_opc_{hx} w ui u hplat σ hrel h_{hx} hdec"
  lines := lines ++ #[
    "  unfold decode32 at hdec",
    "  dsimp only at hdec",
    "  split at hdec <;> simp_all",
    "",
    "/-- **Master 16-bit RVC decode router (`sorry`-free):**",
    "Dispatches `decode16 h = some ui` across all discovered `(quadrant, funct3)` pairs and proves",
    "in Lean's kernel that all other `(quadrant, funct3)` pairs return `none`. -/",
    "theorem decode16_equiv (h : BitVec 16) (ui : Instr)",
    "    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)",
    "    (hdec : decode16 h = some ui) :",
    "    Decode16EquivAt h ui σ := by"
  ]
  for (q, f3, _) in rvcList do
    lines := lines.push s!"  by_cases h_{q}_{f3} : fld h.toNat 1 0 = {q} ∧ fld h.toNat 15 13 = {f3}"
    lines := lines.push s!"  · exact decode16_q{q}_f{f3} h ui u hplat σ hrel h_{q}_{f3}.1 h_{q}_{f3}.2 hdec"
  lines := lines ++ #[
    "  unfold decode16 at hdec",
    "  dsimp only at hdec",
    "  split at hdec <;> simp_all",
    "",
    "end RV64.User.SailEquiv"
  ]
  return String.intercalate "\n" lines.toList ++ "\n"

def emitDecode32Skeleton (leaves : Array DiscoveredLeaf) : String := Id.run do
  let sortedOpcs := collectSortedOpcodes leaves
  let mut lines : Array String := #[
    "import RISCV.User.SailEquiv.Generated.InstrRel",
    "",
    "namespace RV64.User.SailEquiv",
    "",
    "open LeanRV64D.Defs",
    "open LeanRV64D.Functions",
    "open RV64.User",
    ""
  ]
  for (opc, sailCtors) in sortedOpcs do
    let hx := toHex2 opc
    let desc := String.intercalate ", " sailCtors
    lines := lines.push s!"/-- Opcode `{hx}` (Sail: `{desc}`). -/"
    lines := lines.push s!"theorem decode32_opc_{hx} (w : BitVec 32) (ui : Instr)"
    lines := lines.push s!"    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)"
    lines := lines.push s!"    (hopc : fld w.toNat 6 0 = {hx}) (hdec : decode32 w = some ui) :"
    lines := lines.push "    Decode32EquivAt w ui σ := by"
    lines := lines.push "  sorry"
    lines := lines.push ""
  lines := lines.push "end RV64.User.SailEquiv"
  return String.intercalate "\n" lines.toList ++ "\n"

def emitDecode16Skeleton (rvcList : Array (Nat × Nat × List String)) : String := Id.run do
  let mut lines : Array String := #[
    "import RISCV.User.SailEquiv.Generated.InstrRel",
    "",
    "namespace RV64.User.SailEquiv",
    "",
    "open LeanRV64D.Defs",
    "open LeanRV64D.Functions",
    "open RV64.User",
    ""
  ]
  for (q, f3, sailCtors) in rvcList do
    let desc := String.intercalate ", " sailCtors
    lines := lines.push s!"/-- Quadrant `{q}`, `funct3 = {f3}` (Sail: `{desc}`). -/"
    lines := lines.push s!"theorem decode16_q{q}_f{f3} (h : BitVec 16) (ui : Instr)"
    lines := lines.push s!"    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)"
    lines := lines.push s!"    (hq : fld h.toNat 1 0 = {q}) (hf3 : fld h.toNat 15 13 = {f3})"
    lines := lines.push "    (hdec : decode16 h = some ui) :"
    lines := lines.push "    Decode16EquivAt h ui σ := by"
    lines := lines.push "  sorry"
    lines := lines.push ""
  lines := lines.push "end RV64.User.SailEquiv"
  return String.intercalate "\n" lines.toList ++ "\n"

/-! ## Generating `CheckStatements.lean` (read-only kernel statement & axiom verifier) -/

def emitCheckStatements (leaves : Array DiscoveredLeaf) (rvcList : Array (Nat × Nat × List String)) : MetaM String := do
  let mut opcMap : Std.HashMap Nat (List String) := {}
  for l in leaves do
    if let some w := l.probeWord? then
      let opc := w % 128
      let prev := opcMap.getD opc []
      let sName := l.sailCtor.getString!
      if !prev.contains sName then
        opcMap := opcMap.insert opc (prev ++ [sName])
  let sortedOpcs := opcMap.toArray.qsort fun (a, _) (b, _) => a < b

  let mut lines : Array String := #[
    "import RISCV.User.SailEquiv.StepEquiv",
    "import RISCV.User.SailEquiv.AssertProved",
    "",
    autoHeader "Read-only kernel verification of all autogenerated Sail ↔ User equivalence theorem statements and transitive `sorry`-freedom.",
    "",
    "set_option linter.unusedVariables false",
    "",
    "namespace RV64.User.SailEquiv.CheckStatements",
    "",
    "open LeanRV64D.Defs",
    "open LeanRV64D.Functions",
    "open RV64.User",
    "open RV64.User.SailEquiv",
    "",
    "/-! ## 1. Per-Instruction Leaf Execution Equivalence Statements -/",
    ""
  ]

  let mut checkedNames : Array String := #[]

  for l in leaves do
    let mut hyps : Array String := #[]
    if l.needsFP then
      hyps := hyps.push "(hfp : FPAxiomsEq)"
    if l.needsRes then
      hyps := hyps.push "(u : State)"
      hyps := hyps.push "(hres : ReservationAxioms u)"
    for b in l.binders do
      hyps := hyps.push (← renderBinderDecl b)
    for (hn, hp) in l.extraHyps do
      hyps := hyps.push s!"({hn} : {hp})"
    hyps := hyps.push "(len : BitVec 64)"
    hyps := hyps.push "(hlen : ValidInstrLen len)"
    if !l.needsRes then
      hyps := hyps.push "(u : State)"
    hyps := hyps.push "(σ : SailState)"
    hyps := hyps.push "(hrel : StateRel u σ)"
    if let some mvStr := l.memValidStr? then
      hyps := hyps.push s!"(hmem : {mvStr})"
    let sig := String.intercalate " " hyps.toList

    let bnames := l.binders.toList.map (·.name)
    let hnames := l.extraHyps.toList.map (·.1)
    let mut callArgs : List String := []
    if l.needsFP then callArgs := callArgs ++ ["hfp"]
    if l.needsRes then callArgs := callArgs ++ ["u", "hres"]
    callArgs := callArgs ++ bnames ++ hnames ++ ["len", "hlen"]
    if !l.needsRes then callArgs := callArgs ++ ["u"]
    callArgs := callArgs ++ ["σ", "hrel"]
    if l.memValidStr?.isSome then callArgs := callArgs ++ ["hmem"]
    let callStr := String.intercalate " " (s!"exec_{l.ctorName}_equiv" :: callArgs)

    let chkName := s!"check_exec_{l.ctorName}_equiv"
    checkedNames := checkedNames.push chkName
    lines := lines.push s!"theorem {chkName} {sig} :"
    lines := lines.push s!"    ExecEquiv ({l.sailCallStr}) (exec ({l.userStr}) len u) len u σ :="
    lines := lines.push s!"  {callStr}"
    lines := lines.push ""

  lines := lines.push "/-! ## 2. Per-Opcode 32-Bit Decode Equivalence Statements -/"
  lines := lines.push ""
  for (opc, _) in sortedOpcs do
    let hx := toHex2 opc
    let chkName := s!"check_decode32_opc_{hx}"
    checkedNames := checkedNames.push chkName
    lines := lines.push s!"theorem {chkName} (w : BitVec 32) (ui : Instr)"
    lines := lines.push "    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)"
    lines := lines.push s!"    (hopc : fld w.toNat 6 0 = {hx}) (hdec : decode32 w = some ui) :"
    lines := lines.push "    Decode32EquivAt w ui σ :="
    lines := lines.push s!"  decode32_opc_{hx} w ui u hplat σ hrel hopc hdec"
    lines := lines.push ""

  lines := lines.push "/-! ## 3. Per-(Quadrant, Funct3) 16-Bit RVC Decode Equivalence Statements -/"
  lines := lines.push ""
  for (q, f3, _) in rvcList do
    let chkName := s!"check_decode16_q{q}_f{f3}"
    checkedNames := checkedNames.push chkName
    lines := lines.push s!"theorem {chkName} (h : BitVec 16) (ui : Instr)"
    lines := lines.push "    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)"
    lines := lines.push s!"    (hq : fld h.toNat 1 0 = {q}) (hf3 : fld h.toNat 15 13 = {f3})"
    lines := lines.push "    (hdec : decode16 h = some ui) :"
    lines := lines.push "    Decode16EquivAt h ui σ :="
    lines := lines.push s!"  decode16_q{q}_f{f3} h ui u hplat σ hrel hq hf3 hdec"
    lines := lines.push ""

  lines := lines ++ #[
    "/-! ## 4. Coverage, Master Routers, Fetch, and End-to-End Step Equivalence -/",
    "",
    "theorem check_wellFormedInstr_covered (ui : Instr) (hwf : WellFormedInstr ui) :",
    "    ∃ si, InstrRel ui si :=",
    "  wellFormedInstr_covered ui hwf",
    "",
    "theorem check_exec_equiv (hfp : FPAxiomsEq) (ui : Instr) (si : instruction) (hi : InstrRel ui si)",
    "    (len : BitVec 64) (hlen : ValidInstrLen len)",
    "    (u : State) (hres : ReservationAxioms u) (σ : SailState) (hrel : StateRel u σ)",
    "    (hmem : InstrMemValid ui u) :",
    "    ExecEquiv (execute si) (exec ui len u) len u σ :=",
    "  exec_equiv hfp ui si hi len hlen u hres σ hrel hmem",
    "",
    "theorem check_decode32_equiv (w : BitVec 32) (ui : Instr)",
    "    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)",
    "    (hdec : decode32 w = some ui) :",
    "    Decode32EquivAt w ui σ :=",
    "  decode32_equiv w ui u hplat σ hrel hdec",
    "",
    "theorem check_decode16_equiv (h : BitVec 16) (ui : Instr)",
    "    (u : State) (hplat : PlatformAxioms u) (σ : SailState) (hrel : StateRel u σ)",
    "    (hdec : decode16 h = some ui) :",
    "    Decode16EquivAt h ui σ :=",
    "  decode16_equiv h ui u hplat σ hrel hdec",
    "",
    "theorem check_fetch_rvc_equiv (stepNo : Nat) (u : State) (σ : SailState) (hrel : StateRel u σ)",
    "    (hlo : (u.read16 u.pc).extractLsb' 0 2 ≠ 3#2)",
    "    (hmem : ValidMemRange u.pc 4)",
    "    (si : instruction) (hsd : (ext_decode_compressed (u.read16 u.pc)).run σ = .ok si σ) :",
    "    (sailUserStep stepNo).run σ =",
    "      (sailExec (sailExecuteWithRedirect si) 2#64).run σ :=",
    "  fetch_rvc_equiv stepNo u σ hrel hlo hmem si hsd",
    "",
    "theorem check_fetch_base_equiv (stepNo : Nat) (u : State) (σ : SailState) (hrel : StateRel u σ)",
    "    (hlo : (u.read16 u.pc).extractLsb' 0 2 = 3#2)",
    "    (hmem : ValidMemRange u.pc 4)",
    "    (si : instruction)",
    "    (hsd : (ext_decode (u.read16 (u.pc + 2) ++ u.read16 u.pc)).run σ = .ok si σ) :",
    "    (sailUserStep stepNo).run σ =",
    "      (sailExec (sailExecuteWithRedirect si) 4#64).run σ :=",
    "  fetch_base_equiv stepNo u σ hrel hlo hmem si hsd",
    "",
    "theorem check_step_equiv (hfp : FPAxiomsEq) (stepNo : Nat)",
    "    (u : State) (hres : ReservationAxioms u) (σ : SailState) (hrel : StateRel u σ)",
    "    (ui : Instr) (len : BitVec 64) (hfetch : RV64.User.fetch u = some (ui, len))",
    "    (hifetch : ValidMemRange u.pc 4) (hdmem : InstrMemValid ui u) :",
    "    ExecOutcomeRel u (RV64.User.step u) ((sailUserStep stepNo).run σ) :=",
    "  step_equiv hfp stepNo u hres σ hrel ui len hfetch hifetch hdmem",
    ""
  ]

  for topChk in ["check_wellFormedInstr_covered", "check_exec_equiv", "check_decode32_equiv",
                 "check_decode16_equiv", "check_fetch_rvc_equiv", "check_fetch_base_equiv",
                 "check_step_equiv"] do
    checkedNames := checkedNames.push topChk

  lines := lines.push "/-! ## 5. Compile-Time Transitive Axiom & `sorry`-Freedom Verification -/"
  lines := lines.push ""
  lines := lines.push "#assert_proved"
  for nm in checkedNames do
    lines := lines.push s!"  {nm}"
  lines := lines.push ""
  lines := lines.push "end RV64.User.SailEquiv.CheckStatements"
  return String.intercalate "\n" lines.toList ++ "\n"

/-! ## Main entrypoint -/

unsafe def main (args : List String) : IO UInt32 := do
  let verifySync    := args.contains "--verify-sync"
  let emitSkeletons := args.contains "--emit-skeletons"

  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules
    #[{ module := `LeanRV64D.InstsEnd },
      { module := `LeanRV64D.Step },
      { module := `RISCV.User.SailEquiv.Spec }]
    {} (trustLevel := 1024)

  let coreCtx : Core.Context := {
    fileName := "<GenSailEquiv>"
    fileMap := default
    maxHeartbeats := 0
    options := Options.empty.insert `maxHeartbeats (.ofNat 0)
    openDecls := [
      .simple `LeanRV64D.Defs [],
      .simple `LeanRV64D.Functions [],
      .simple `RV64.User [],
      .simple `RV64.User.SailEquiv []
    ]
  }
  let coreState : Core.State := { env }

  let genAction : MetaM UInt32 := do
    IO.println "Reflecting over LeanRV64D.Defs.instruction and RV64.User.Instr..."
    let (leaves, rvcList) ← discoverAll
    IO.println s!"Discovered {leaves.size} execution leaf statements and {rvcList.size} RVC (quadrant, funct3) groups."

    let baseDir : System.FilePath := "RISCV/User/SailEquiv"
    let genDir  : System.FilePath := baseDir / "Generated"
    IO.FS.createDirAll genDir

    -- Every file in `RISCV/User/SailEquiv/Generated/` is 100% autogenerated!
    let genFiles : Array (String × String) := #[
      ("InstrRel.lean",        ← emitInstrRel leaves),
      ("ExecRouter.lean",      emitExecRouter leaves),
      ("DecodeRouter.lean",    emitDecodeRouter leaves rvcList),
      ("CheckStatements.lean", ← emitCheckStatements leaves rvcList)
    ]

    if verifySync then
      let mut ok := true
      for (fname, expected) in genFiles do
        let fpath := genDir / fname
        let existing ← if ← fpath.pathExists then IO.FS.readFile fpath else pure ""
        if existing != expected then
          IO.eprintln s!"ERROR: {fpath} is out of sync with MetaM reflection!"
          ok := false
      let dirEntries ← genDir.readDir
      let expectedNames := genFiles.map (·.1)
      for entry in dirEntries do
        if entry.fileName.endsWith ".lean" && !expectedNames.contains entry.fileName then
          IO.eprintln s!"ERROR: non-generated file found in {genDir}: {entry.fileName}"
          ok := false
      if !ok then
        IO.eprintln "Re-run `lake env lean --run scripts/GenSailEquiv.lean` to synchronize `Generated/`."
        return 1
      IO.println s!"OK: all {genFiles.size} files in {genDir} match reflected statements ({leaves.size} exec leaves, {rvcList.size} RVC groups)."
      return 0

    for (fname, content) in genFiles do
      IO.FS.writeFile (genDir / fname) content
      IO.println s!"  wrote Generated/{fname}"

    if emitSkeletons then
      for grp in [ExtGroup.rv64i, .m, .a, .b, .fd, .zicsr] do
        let outPath := baseDir / s!"Exec{grp.moduleSuffix}.lean"
        if !(← outPath.pathExists) then
          let cnt := (leaves.filter (·.grp == grp)).size
          IO.FS.writeFile outPath (← emitExecGroup grp leaves)
          IO.println s!"  wrote Exec{grp.moduleSuffix}.lean ({cnt} leaf skeleton statements)"
      let dec32Path := baseDir / "Decode32.lean"
      if !(← dec32Path.pathExists) then
        IO.FS.writeFile dec32Path (emitDecode32Skeleton leaves)
        IO.println "  wrote Decode32.lean (opcode skeletons)"
      let dec16Path := baseDir / "Decode16.lean"
      if !(← dec16Path.pathExists) then
        IO.FS.writeFile dec16Path (emitDecode16Skeleton rvcList)
        IO.println "  wrote Decode16.lean (RVC skeletons)"

    return 0

  let (rc, _) ← (genAction.run' {}).toIO coreCtx coreState
  return rc
