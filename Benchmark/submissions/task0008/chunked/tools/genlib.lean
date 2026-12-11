/-! Generator library (not part of any proof): building loop heads for fresh starts (`Rel.rebase`).
`make_proof.py` puts it after an executable's chunks and `import RISCV.User.Env.SymExec.BlockFilter`. -/
namespace RV64.User.Env.SymExec
open RV64.User RV64.User.Env

instance : Inhabited SState := ⟨⟨0, [], [], [], [], [], [], []⟩⟩

def lit (name : String) (ss : SState) : String :=
  s!"def {name} : SState :=\n  {Std.Format.pretty (repr ss) 100000000}\n"

def full : VarInfo := ⟨0, 2 ^ 64 - 1, 1⟩

/-- no atoms and no input variables -/
def Term.plain (t : Term) : Bool :=
  t.lowVars && t.ts.all fun p => match p.1 with | .atom _ => false | .var _ => true

/-- where a value of a head lives -/
inductive Org
  | reg (r : Nat)
  | mem (a : Term) (n : Nat)
  deriving Repr, BEq, Inhabited

def valAt (P : Prog) (ss : SState) : Org → Option Term
  | .reg r => some (ss.reg (BitVec.ofNat 5 r))
  | .mem a n => (readSym P ss.vi ss.mem a n ss.defs).1

/-- a head built from the states `ss :: others` that reach it: a value the same plain term in all
of them stays; any other value becomes a new variable (full range), or `base + v` for the
origins in `offs` (with range `R`); memory entries of `ss` that some state cannot read are
dropped. Returns the head and the origins of its new variables. -/
def mkHead (P : Prog) (ss : SState) (others : List SState) (offs : List (Org × Term × VarInfo)) :
    SState × List (Nat × Org × Term) := Id.run do
  let all := ss :: others
  let mut vi := ss.vi
  let mut orgs : List (Nat × Org × Term) := []
  let mut regs := ss.regs
  for r in [1:32] do
    let o := Org.reg r
    match offs.find? (·.1 == o) with
    | some (_, b, info) =>
      let v := vi.length
      vi := vi ++ [info]
      orgs := orgs ++ [(v, o, b)]
      regs := regs.set r (b.add (Term.ofRef (.var v)))
    | none =>
      let ts := all.map fun s => s.reg (BitVec.ofNat 5 r)
      let t := ts.head!
      if ts.all (fun u => u.plain && u.same t) then pure () else
      let v := vi.length
      vi := vi ++ [full]
      orgs := orgs ++ [(v, o, Term.const 0)]
      regs := regs.set r (Term.ofRef (.var v))
  let mut mem : List Wr := []
  for w in dedup ss.mem do
    if !(w.blk.isNone && w.addr.plain && w.n ≤ 8) then continue
    let o := Org.mem w.addr w.n
    let ts := all.map fun s =>
      let r := readSym P s.vi s.mem w.addr w.n s.defs
      if r.2.length == s.defs.length then r.1 else none
    if ts.any (·.isNone) then continue
    let ts := ts.map (·.get!)
    let t := ts.head!
    if ts.all (fun u => u.plain && u.same t) then
      mem := mem ++ [{ w with val := t }]
    else
      let v := vi.length
      vi := vi ++ [full]
      orgs := orgs ++ [(v, o, Term.const 0)]
      mem := mem ++ [{ w with val := Term.ofRef (.var v) }]
  let facts := ss.facts.filter fun f => f.a.plain && f.b.plain &&
    others.all fun s => s.facts.any (Fact.same f)
  let al := ss.al.filter fun t => t.plain && others.all fun s => s.al.any (t.same ·)
  let rf := ss.rf.filter fun f => f.1.plain && others.all fun s => s.rf.any (fun g => g.1.same f.1 && g.2 == f.2)
  return ({ pc := ss.pc, regs, defs := [], mem, facts, vi, al, rf }, orgs)

/-- the terms of `ss` for the new variables of a head -/
def headF (P : Prog) (ss : SState) (orgs : List (Nat × Org × Term)) : List (Nat × Term) :=
  orgs.map fun (v, o, b) => (v, ((valAt P ss o).getD (Term.const 0)).sub b)

/-- iterate `mkHead` from `ss` until the states `back` it gives (by `run`) agree with it -/
partial def fixHead (P : Prog) (ss : SState) (offs : List (Org × Term × VarInfo))
    (run : SState → List SState) (fuel : Nat := 6) : SState × List (Nat × Org × Term) :=
  let rec go (others : List SState) (k : Nat) : SState × List (Nat × Org × Term) :=
    let (H, orgs) := mkHead P ss others offs
    let backs := run H
    if k == 0 then (H, orgs) else
    let (H', _) := mkHead P ss (others ++ backs) offs
    if H' == H then (H, orgs) else go (others ++ backs) (k - 1)
  go [] fuel

/-- steps from `ss` to the next time the machine is at `pc` (at least one step) -/
partial def stepsTo (P : Prog) (ss : SState) (pc : Nat) (k : Nat := 0) : Nat :=
  if k > 0 && ss.pc.toNat == pc then k
  else if k > 100000 then k else
  let r := symRun P 1 ss
  if r.1 == 1 then stepsTo P r.2.1 pc (k + 1) else k

def summ (ss : SState) : String :=
  s!"pc={ss.pc.toNat} a7={repr (ss.reg 17)} a0={repr (ss.reg 10)} a1={repr (ss.reg 11)} a2={repr (ss.reg 12)} vi={ss.vi.length} defs={ss.defs.length} mem={ss.mem.length} facts={ss.facts.length}"

/-- `a0` a constant after a call: the new variable replaced by it -/
def SState.retK (ss : SState) (x : BitVec 64) : SState :=
  (ss.afterCallIn x.toNat x.toNat).substV [(ss.vi.length, Term.const x)]

/-- the constant ranges `ss` writes -/
def writtenConst (ss : SState) : List (Nat × Nat) :=
  ss.mem.filterMap fun w => match w.addr.asConst, w.blk with
    | some k, none => some (k.toNat, k.toNat + w.n)
    | _, _ => none

/-- `[lo, hi)` without the ranges `ws` -/
def gaps (lo hi : Nat) (ws : List (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let ws := (ws.filter fun (a, b) => a < hi && lo < b).mergeSort (fun a b => a.1 ≤ b.1)
  let mut out := []
  let mut cur := lo
  for (a, b) in ws do
    if cur < a then out := out ++ [(cur, a)]
    if cur < b then cur := b
  if cur < hi then out := out ++ [(cur, hi)]
  return out

/-- the ranges a rebase keeps known: every segment but the last (the code, the constants, and the
relro segment with `.got`, `.init_array`, `.fini_array`), and the bytes of the last one (`.data`,
`.bss`) that none of `states` writes. `rebaseOk` checks that no write touches them. -/
def roOf (L : Elf.Layout) (states : List SState) : List (Nat × Nat) :=
  let segs := L.segs.map fun s => (s.region.lo, s.region.hi)
  let last := segs.getLast!
  segs.dropLast ++ gaps last.1 last.2 (states.flatMap writtenConst)

def rebaseWhy (P : Prog) (ro : List (Nat × Nat)) (ss ssT : SState) (F : List (Nat × Term)) : String :=
  s!"wf={ssT.wf} defs={ssT.defs.isEmpty} kept={ssT.mem.all (memKept P ss F)} " ++
  s!"bad={(ssT.mem.filter (fun w => !memKept P ss F w)).map (fun w => repr w.addr)} " ++
  s!"inputFree={ssT.inputFree} Fwf={F.all (·.2.wf ss.defs.length)} pc={ssT.pc == ss.pc} " ++
  s!"regs={(List.range 32).filter (fun r => !((ssT.reg (BitVec.ofNat 5 r)).subst F).same (ss.reg (BitVec.ofNat 5 r)))} " ++
  s!"facts={ssT.facts.all (fun f => ss.facts.any (Fact.same (f.subst F)))} " ++
  s!"al={ssT.al.all (fun t => ss.al.any ((t.subst F).same ·))} " ++
  s!"vi={(List.range ssT.vi.length).all (fun i => (lookupF F i).isSome || ssT.vi[i]? == ss.vi[i]?)} " ++
  s!"ro={ss.mem.all (fun w => ro.all fun r => w.avoidsRange ss.vi ss.defs r.1 r.2)}"

/-- `envFits`, except for the variables `skip` (the proof bounds them) and variables of full range -/
def envFitsX (ss ssT : SState) (F : List (Nat × Term)) (skip : List Nat) : Bool :=
  F.all fun p => skip.contains p.1 || match ssT.vi[p.1]? with
    | some v => (v.lo == 0 && v.hi == 2 ^ 64 - 1 && v.al == 1) || match factRange ss.vi ss.defs ss.facts p.2 with
      | some (lo, hi) => decide (v.lo ≤ lo) && decide (hi ≤ v.hi) && v.al == 1
      | none => false
    | none => true

/-- segments of at most `K` steps from `ss` (named `{pfx}0`) for `total` steps, or until the
executor stops; prints them and returns the last state's name and the state -/
partial def segs (P : String × Prog) (pfx : String) (seg : Nat) (ss : SState) (total : Option Nat) :
    IO (String × SState) := do
  let rec go (ss : SState) (i : Nat) (rest : Option Nat) (path : String) : IO (String × SState) := do
    let k := match rest with | some t => Nat.min seg t | none => seg
    if k == 0 then
      IO.println s!"theorem path{pfx} : SymPath {P.1} {pfx}0 {pfx}{i} :=\n  {path}(.refl _)\n"
      return (s!"{pfx}{i}", ss)
    let r := symRun P.2 k ss
    -- a stop other than at an `ecall` (an undecided branch): the steps before it, without the
    -- message, which the kernel would have to print
    let (k, r) := match r.2.2 with
      | some m => if m == "ecall" then (k, r) else (r.1, (r.1, r.2.1, none))
      | none => (k, r)
    if k == 0 then
      IO.println s!"theorem path{pfx} : SymPath {P.1} {pfx}0 {pfx}{i} :=\n  {path}(.refl _)\n"
      return (s!"{pfx}{i}", ss)
    let stopped := r.1 < k || (symRun P.2 1 r.2.1).2.2.isSome
    let cur := s!"{pfx}{i}"
    let nxt := s!"{pfx}{i+1}"
    let rhs := match r.2.2 with | none => "none" | some w => s!"some {repr w}"
    IO.println (lit nxt r.2.1)
    IO.println s!"theorem {pfx}_ok{i} : symRun {P.1} {k} {cur} = ({r.1}, {nxt}, {rhs}) := by decide +kernel\n"
    let path := path ++ s!".step {pfx}_ok{i} <| "
    let rest := rest.map (· - r.1)
    if r.2.2.isSome || stopped || rest == some 0 then
      IO.println s!"theorem path{pfx} : SymPath {P.1} {pfx}0 {nxt} :=\n  {path}(.refl _)\n"
      return (nxt, r.2.1)
    else go r.2.1 (i + 1) rest path
  go ss 0 total ""

/-- a run from the state named `start` (`{pfx}0 := start`), printed; `last` names its end -/
def runP (P : String × Prog) (pfx start last : String) (ss : SState) (total : Option Nat := none) :
    IO SState := do
  IO.println s!"def {pfx}0 : SState := {start}\n"
  let (n, e) ← segs P pfx 100 ss total
  IO.println s!"def {last} : SState := {n}\n"
  return e

def tmS (t : Term) : String := Std.Format.pretty (repr t) 100000000
def Term.plus (t : Term) (c : BitVec 64) (v : Nat) : Term := ⟨t.k + c, t.ts ++ [(.var v, 1)]⟩

def bufFree (vi : List VarInfo) (defs : List Def) (ws : List Wr) (buf : Term) : Bool :=
  ws.all fun w => w.blk.isNone && relOf vi defs w.addr w.n buf 64 == .disjoint

def say (name ty : String) : IO Unit := IO.println s!"theorem {name} : {ty} := by decide +kernel\n"
def report (s : String) : IO Unit := IO.println s!"-- report: {s.replace "\n" " "}"

end RV64.User.Env.SymExec
open RV64.User RV64.User.Env RV64.User.Env.SymExec
