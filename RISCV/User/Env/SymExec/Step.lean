import RISCV.User.Env.SymExec.Read
import RISCV.User.Env.SymExec.Machine

/-!
# One symbolic instruction

A symbolic state (`SState`) has a concrete program counter, a term per register, the atom
definitions, the memory writes, *facts* (branch conditions known to hold, added by a proof when
the executor cannot decide a branch) and the ranges of the variables. `symStep P ss` executes
the instruction at `ss.pc`, fetched from symbolic memory (it must be a constant there), checks
the accesses the model's guard (`wild`) checks, and returns the next state, `ecall` (the state is
left at the `ecall`), or `stop` with a reason.

`Rel P ρ ss s` says that the machine state `s` is `ss` in the environment `ρ`; `Step.lean`'s
soundness theorem (`symStep_ok`) says that a step of `ss` is a step of every such `s`.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- `evalBranch op a b = res` holds. -/
structure Fact where
  op : BrOp
  a : Term
  b : Term
  res : Bool
  deriving DecidableEq, Repr

structure SState where
  pc : BitVec 64
  /-- `regs[r]` for registers `1 ≤ r < 32`; `regs[0]` is never read -/
  regs : List Term
  defs : List Def
  mem : List Wr
  facts : List Fact := []
  vi : List VarInfo := []
  /-- terms known to be multiples of 16 -/
  al : List Term := []
  /-- range facts: `lo ≤ t ≤ hi` for `(t, lo, hi)`, the value of `t` read as a natural number -/
  rf : List (Term × Nat × Nat) := []
  deriving DecidableEq, Repr

def SState.reg (ss : SState) (r : BitVec 5) : Term :=
  if r = 0 then Term.const 0 else ss.regs.getD r.toNat (Term.const 0)

def SState.setReg (ss : SState) (r : BitVec 5) (t : Term) : SState :=
  if r = 0 then ss else { ss with regs := ss.regs.set r.toNat t }

def Fact.wf (N : Nat) (f : Fact) : Bool := f.a.wf N && f.b.wf N

def SState.wf (ss : SState) : Bool :=
  ss.regs.length == 32 && ss.regs.all (·.wf ss.defs.length) && ss.mem.all (·.wf ss.defs.length) &&
    ss.facts.all (·.wf ss.defs.length) && ss.al.all (·.wf ss.defs.length) &&
    ss.rf.all (·.1.wf ss.defs.length)

/-! ## Deciding things -/

/-- bounds of the value of `t` read as a natural number -/
def uRange (vi : List VarInfo) (defs : List Def) (t : Term) : Option (Nat × Nat) :=
  match t.asConst with
  | some x => some (x.toNat, x.toNat)
  | none => natRange vi defs t

/-- `e` if the first range lies below the second, `!e` if above; for a signed comparison
(`sgn`), only when both lie below `2^63`, where signed and unsigned agree -/
def cmpRange (A B : Option (Nat × Nat)) (e sgn : Bool) : Option Bool :=
  match A, B with
  | some (al, ah), some (bl, bh) =>
    if sgn && !(decide (ah < 2 ^ 63) && decide (bh < 2 ^ 63)) then none
    else if ah < bl then some e else if bh ≤ al then some (!e) else none
  | _, _ => none

/-- The value of `evalBranch op a b`, if the executor can tell. -/
def decideBranch (vi : List VarInfo) (defs : List Def) (facts : List Fact) (op : BrOp) (a b : Term) :
    Option Bool :=
  match a.asConst, b.asConst with
  | some x, some y => some (evalBranch op x y)
  | _, _ =>
    match facts.find? (fun f => f.op == op && f.a == a && f.b == b) with
    | some f => some f.res
    | none =>
      match op with
      | .beq | .bne =>
        -- `a - b` is a constant, or its range excludes `0` modulo `2^64`
        let d := a.sub b
        match d.asConst with
        | some k => some (if k = 0 then op == .beq else op == .bne)
        | none =>
          let R := termRange vi defs d
          let q := R.1 / 2 ^ 64
          if R.2 < (q + 1) * 2 ^ 64 ∧ q * 2 ^ 64 < R.1 then some (op == .bne) else none
      | .bltu => cmpRange (uRange vi defs a) (uRange vi defs b) true false
      | .bgeu => cmpRange (uRange vi defs a) (uRange vi defs b) false false
      | .blt => cmpRange (uRange vi defs a) (uRange vi defs b) true true
      | .bge => cmpRange (uRange vi defs a) (uRange vi defs b) false true

/-- The access of `n` bytes at `a` lies in a region with permission `perm`: by the ranges of the
variables, or by a range fact on a term that `a` exceeds by a constant. -/
def accessOk (P : Prog) (vi : List VarInfo) (defs : List Def) (rf : List (Term × Nat × Nat))
    (perm : Region → Bool) (a : Term) (n : Nat) : Bool :=
  match a.asConst with
  | some c => SysM.inRegions P.regions perm c.toNat n
  | none =>
    let R := termRange vi defs a
    regionsCover P.regions perm R.1 R.2 n ||
      rf.any fun f => match (a.sub f.1).asConst with
        | some k => regionsCover P.regions perm (f.2.1 + k.toNat) (f.2.2 + k.toNat) n
        | none => false

/-! ## Operations -/

/-- the coefficients are multiples of 16 -/
def coeffs16 (t : Term) : Bool := t.ts.all fun p => p.2 &&& 15#64 == 0

/-- `t &&& 15`, if known: the low bits of `t`'s constant, once the coefficients are multiples of
16, possibly after taking away one of the terms known to be a multiple of 16 (`al`). -/
def residue (al : List Term) (t : Term) : Option (BitVec 64) :=
  if coeffs16 t then some (t.k &&& 15#64) else
  al.findSome? fun u =>
    let t1 := t.sub u
    let t2 := t.add u
    if coeffs16 t1 then some (t1.k &&& 15#64) else if coeffs16 t2 then some (t2.k &&& 15#64) else none

def opImmT (vi : List VarInfo) (al : List Term) (o : IOp) (imm : BitVec 12) (a : Term) (defs : List Def) :
    Term × List Def :=
  match o with
  | .addi => (a.addK (imm.signExtend 64), defs)
  | .andi =>
    let m := imm.signExtend 64
    match residue al a with
    | some r =>
      if m &&& ~~~15#64 = 0 then (Term.const (r &&& m), defs)
      else if m = -16#64 then (a.addK (-r), defs)
      else allocS vi (.opImm o imm a) defs
    | none => allocS vi (.opImm o imm a) defs
  | _ => allocS vi (.opImm o imm a) defs

def shiftT (vi : List VarInfo) (o : ShOp) (sh : BitVec 6) (a : Term) (defs : List Def) : Term × List Def :=
  match o with
  | .slli => (a.scale (BitVec.twoPow 64 sh.toNat), defs)
  | _ => allocS vi (.sh o sh a) defs

def opT (vi : List VarInfo) (o : ROp) (a b : Term) (defs : List Def) : Term × List Def :=
  match o with
  | .add => (a.add b, defs)
  | .sub => (a.sub b, defs)
  | .mul =>
    match a.asConst, b.asConst with
    | some c, _ => (b.scale c, defs)
    | _, some c => (a.scale c, defs)
    | _, _ => allocS vi (.op o a b) defs
  | _ => allocS vi (.op o a b) defs

/-- The value of a load of kind `op` from the zero-extended bytes `t`. -/
def loadT (vi : List VarInfo) (op : LdOp) (t : Term) (defs : List Def) : Term × List Def :=
  match op with
  | .lb => allocS vi (.sext 8 t) defs
  | .lh => allocS vi (.sext 16 t) defs
  | .lw => allocS vi (.sext 32 t) defs
  | .ld | .lbu | .lhu | .lwu => (t, defs)

/-! ## The step -/

inductive Out
  | ok (ss : SState)
  | ecall
  | stop (why : String)
  deriving Repr

/-- The constant `n` bytes at `a`, if memory holds a constant there. -/
def readConst (P : Prog) (ss : SState) (a : BitVec 64) (n : Nat) : Option (BitVec 64) :=
  match readSym P ss.vi ss.mem (Term.const a) n ss.defs with
  | (some t, _) => t.asConst
  | (none, _) => none

def fetchSym (P : Prog) (ss : SState) : Option (Instr × BitVec 64) := do
  let lo := (← readConst P ss ss.pc 2).setWidth 16
  if lo.extractLsb' 0 2 = 3#2 then
    let hi := (← readConst P ss (ss.pc + 2) 2).setWidth 16
    (decode32 (hi ++ lo)).map (·, 4)
  else
    (decode16 lo).map (·, 2)

/-- Execute `i` (of length `len`, not `ecall`); `none` if the executor does not handle it. -/
def execSym (P : Prog) (ss : SState) (i : Instr) (len : BitVec 64) : Except String SState :=
  let next (ss' : SState) : SState := { ss' with pc := ss.pc + len }
  let wr (rd : BitVec 5) (r : Term × List Def) : SState := next ({ ss with defs := r.2 }.setReg rd r.1)
  match i with
  | .lui rd imm => pure (wr rd (Term.const (RV64.lui imm), ss.defs))
  | .auipc rd imm => pure (wr rd (Term.const (RV64.auipc imm ss.pc), ss.defs))
  | .jal rd off => pure { ss.setReg rd (Term.const (ss.pc + len)) with pc := ss.pc + off.signExtend 64 }
  | .jalr rd rs1 imm =>
    match ((ss.reg rs1).addK (imm.signExtend 64)).asConst with
    | some t => pure { ss.setReg rd (Term.const (ss.pc + len)) with pc := t &&& ~~~1#64 }
    | none => throw "jump to an unknown address"
  | .branch op rs1 rs2 off =>
    match decideBranch ss.vi ss.defs ss.facts op (ss.reg rs1) (ss.reg rs2) with
    | some true => pure { ss with pc := ss.pc + off.signExtend 64 }
    | some false => pure (next ss)
    | none => throw s!"branch: {repr op} {repr (ss.reg rs1)} {repr (ss.reg rs2)}"
  | .load op rd rs1 imm =>
    let a := (ss.reg rs1).addK (imm.signExtend 64)
    if !accessOk P ss.vi ss.defs ss.rf (·.r) a (ldSize op) then throw s!"load at {repr a}" else
    match readSym P ss.vi ss.mem a (ldSize op) ss.defs with
    | (some t, defs1) => pure (wr rd (loadT ss.vi op t defs1))
    | (none, _) => throw s!"load: cannot resolve {repr a}"
  | .store op rs1 rs2 imm =>
    let a := (ss.reg rs1).addK (imm.signExtend 64)
    if !accessOk P ss.vi ss.defs ss.rf (fun r => r.w) a (stSize op) then throw s!"store at {repr a}" else
    pure (next { ss with mem := ⟨a, stSize op, ss.reg rs2, none⟩ :: pruneW ss.vi ss.defs a (stSize op) ss.mem })
  | .opImm o rd rs1 imm => pure (wr rd (opImmT ss.vi ss.al o imm (ss.reg rs1) ss.defs))
  | .shiftImm o rd rs1 sh => pure (wr rd (shiftT ss.vi o sh (ss.reg rs1) ss.defs))
  | .shiftImmW o rd rs1 sh => pure (wr rd (allocS ss.vi (.shW o sh (ss.reg rs1)) ss.defs))
  | .op o rd rs1 rs2 => pure (wr rd (opT ss.vi o (ss.reg rs1) (ss.reg rs2) ss.defs))
  | .unary o rd rs1 => pure (wr rd (allocS ss.vi (.un o (ss.reg rs1)) ss.defs))
  | .fence | .fencei => pure (next ss)
  | i => throw s!"instruction not handled: {repr i}"

def symStep (P : Prog) (ss : SState) : Out :=
  match fetchSym P ss with
  | none => .stop s!"no instruction at {ss.pc.toNat}"
  | some (i, len) =>
    if !(SysM.inRegions P.regions (·.x) ss.pc.toNat 2 && SysM.inRegions P.regions (·.x) ss.pc.toNat len.toNat) then
      .stop s!"fetch at {ss.pc.toNat} not executable"
    else match i with
      | .ecall => .ecall
      | i => match execSym P ss i len with
        | .ok ss' => if ss'.wf then .ok ss' else .stop "ill-formed state"
        | .error e => .stop s!"at {ss.pc.toNat}: {e}"

/-- Run up to `k` steps; the number of steps made, the state, and why it stopped (`none`: after
`k` steps). -/
def symRun (P : Prog) : Nat → SState → Nat × SState × Option String
  | 0, ss => (0, ss, none)
  | k + 1, ss =>
    match symStep P ss with
    | .ok ss' => let r := symRun P k ss'; (r.1 + 1, r.2.1, r.2.2)
    | .ecall => (0, ss, some "ecall")
    | .stop why => (0, ss, some why)

end RV64.User.Env.SymExec
