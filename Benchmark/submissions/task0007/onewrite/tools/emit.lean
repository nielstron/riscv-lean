/-! Body of the run generator (not part of any proof). `make_proof.py` puts it after an executable's
chunks (`cs`, `csSize`), an `import RISCV.User.Env.SymExec.BlockFilter` and `def mode`, and runs it.
It runs the symbolic executor and prints, in Lean, the symbolic states the proof names and the runs
between them, each cut into segments of `K` steps that the kernel checks on their own
(`symRun … = … := by decide +kernel`), chained as `SymPath`s:

* `pathA`, `pathB`, `pathC`: the entry to `read(0, &n, 1)` (`RD`), as in task0005;
* `pathZ`, `pathY`: after the read at the end of input and after a read of one byte, to `openat`
  (`OPZ`, `OPY`); the proof relates both to `N := mkN OPY nA` (`nA` the address of `n`);
* `pathG1`..`pathG3`: after a failed `openat`, to `exit_group(1)` (`GE`), with the facts `g1`, `g2`
  the executor needs on the way;
* `pathO`: after `openat` returned 3, to the `write` (`mode = 0`, `OW`) or to the loop head (`S1`);
* `mode = 0` (straight line): `pathW` after the `write` to `close` (`OC`), `pathE` to `exit_group`;
* `mode > 0` (a loop whose head is at address `mode`): the head with variables for `a0`, `a1`, `i`
  (`H`) and the reset to it (`F0`); `pathX` to the loop's branch (`X`); `pathXT`, the branch taken,
  to `close` (`XC`) and `pathXE` to `exit_group` (`XE`); `pathXF`, not taken, to the `write` (`XW`)
  and `pathXB` back to the head (`CT`), and the reset (`F1`). -/
open RV64.User RV64.User.Env RV64.User.Env.SymExec

-- printers for the reports

def hx (b : BitVec 64) : String :=
  if b.toNat ≥ 2^63 then s!"-{(0 - b).toNat}" else s!"{b.toNat}"

def pr : Ref → String
  | .var i => s!"v{i}"
  | .atom j => s!"a{j}"

def pt (t : Term) : String :=
  let parts := t.ts.map fun (r, c) => if c == 1 then pr r else s!"{hx c}*{pr r}"
  let parts := if t.k == 0 && parts != [] then parts else parts ++ [hx t.k]
  " + ".intercalate parts

def pw (w : Wr) : String :=
  match w.blk with
  | none => s!"[{pt w.addr}]{w.n} := {pt w.val}"
  | some (l, o) => s!"[{pt w.addr}] := input[{pt o} .. +{pt l}]"

def pd (d : Def) : String :=
  match d with
  | .op o a b => s!"{repr o} ({pt a}) ({pt b})"
  | .opImm o i a => s!"{repr o} {i.toInt} ({pt a})"
  | .sh o k a => s!"{repr o} {k.toNat} ({pt a})"
  | .shW o k a => s!"{repr o} {k.toNat} ({pt a})"
  | .un o a => s!"{repr o} ({pt a})"
  | .load n a => s!"load{n} ({pt a})"
  | .extract o b a => s!"extract {o} {b} ({pt a})"
  | .sext b a => s!"sext {b} ({pt a})"
  | .inb a => s!"inb ({pt a})"


def lit (name : String) (ss : SState) : String :=
  s!"def {name} : SState :=\n  {Std.Format.pretty (repr ss) 100000000}\n"

/-- segments of at most `K` steps from `ss` (named `{pfx}0`) for `total` steps, or until the
executor stops; returns the text, the last state's name and the state -/
partial def segs (P : Prog) (pfx : String) (K : Nat) (ss : SState) (total : Option Nat) :
    String × String × SState :=
  let rec go (ss : SState) (i : Nat) (rest : Option Nat) (out : String) (path : String) :
      String × String × SState :=
    let k := match rest with | some t => min K t | none => K
    if k == 0 then (out ++ s!"theorem path{pfx} : SymPath P {pfx}0 {pfx}{i} :=\n  {path}(.refl _)\n", s!"{pfx}{i}", ss) else
    let r := symRun P k ss
    let cur := s!"{pfx}{i}"
    let nxt := s!"{pfx}{i+1}"
    let stmt := match r.2.2 with
      | none => s!"theorem {pfx}_ok{i} : symRun P {k} {cur} = ({r.1}, {nxt}, none) := by decide +kernel\n\n"
      | some _ => s!"theorem {pfx}_ok{i} : symRun P {k} {cur} = ({r.1}, {nxt}, (symRun P {k} {cur}).2.2) :=\n  symRun_of_runTo (by decide +kernel)\n\n"
    let out := out ++ lit nxt r.2.1 ++ stmt
    let path := path ++ s!".step {pfx}_ok{i} <| "
    let rest := rest.map (· - r.1)
    if r.2.2.isSome || r.1 < k || rest == some 0 then
      (out ++ s!"theorem path{pfx} : SymPath P {pfx}0 {nxt} :=\n  {path}(.refl _)\n", nxt, r.2.1)
    else go r.2.1 (i + 1) rest out path
  go ss 0 total "" ""

def loopHead (ss0 : SState) : SState :=
  { ss0 with
    regs := (ss0.regs.set 11 (strJ.addK 1)).set 15 (Term.ofRef (.var 7)),
    mem := ⟨ss0.reg 13, 8, Term.ofRef (.var 8), none⟩ :: (dedup ss0.mem).tail,
    vi := argvVi,
    rf := [(strJ, stackTop - 2 ^ 22, stackTop - 1)] }

/-- steps from `ss` to the next time the machine is at `pc` -/
partial def stepsTo (P : Prog) (ss : SState) (pc : Nat) (k : Nat := 0) : Nat :=
  if k > 0 && ss.pc.toNat == pc then k
  else if k > 100000 then k else
  let r := symRun P 1 ss
  if r.1 == 1 then stepsTo P r.2.1 pc (k + 1) else k

def full : VarInfo := ⟨0, 2 ^ 64 - 1, 1⟩

-- the same definitions as in `proof/SymCalls.lean`
def nW (a : Term) : Wr := ⟨a, 1, Term.ofRef (.var inBase), none⟩
def mkN (OPY : SState) (a : Term) : SState :=
  { OPY with mem := nW a :: OPY.mem, vi := OPY.vi.set 10 ⟨0, 1, 1⟩ }

def valAt (ss : SState) (a : Term) : Term :=
  ((dedup ss.mem).find? (fun w => w.blk.isNone && w.addr == a)).map (·.val) |>.getD (Term.const 0)

/-- the loop head: the word `i` (at `s0 - 32`) becomes variable `b`, the words at `as` the next
ones, and the registers `rs` the ones after them; all others stay as in `S1` -/
def mkHead (S1 : SState) (rs : List Nat) (as : List Term) : SState :=
  let b := S1.vi.length
  let as' := (S1.reg 8).addK (-0x20) :: as
  let m := (mergeBlks S1.vi S1.defs (dedup S1.mem)).map fun w =>
    match w.blk.isNone, as'.findIdx? (· == w.addr) with
    | true, some j => { w with val := Term.ofRef (.var (b + j)) }
    | _, _ => w
  let regs := (rs.zipIdx).foldl (fun regs (r, j) => regs.set r (Term.ofRef (.var (b + as'.length + j)))) S1.regs
  { S1 with regs := regs, mem := m, vi := S1.vi ++ List.replicate (as'.length + rs.length) full }

def headF (ss : SState) (b : Nat) (s0 : Term) (rs : List Nat) (as : List Term) : List (Nat × Term) :=
  let as' := s0.addK (-0x20) :: as
  (as'.zipIdx.map fun (a, j) => (b + j, valAt ss a)) ++
    (rs.zipIdx.map fun (r, j) => (b + as'.length + j, ss.reg (BitVec.ofNat 5 r)))

/-- which part of `resetOk` fails -/
def whyReset (ss ssT : SState) (F : List (Nat × Term)) : String :=
  let parts : List (String × Bool) := [
    ("wf", ssT.wf), ("defs", ss.defs.take ssT.defs.length == ssT.defs), ("avoids", ssT.defs.all (·.avoids F)),
    ("inBase", F.all (·.1 < inBase)), ("Fwf", F.all (·.2.wf ss.defs.length)), ("pc", ssT.pc == ss.pc),
    ("regs", (List.range 32).all (fun r => ((ssT.reg (BitVec.ofNat 5 r)).subst F).same (ss.reg (BitVec.ofNat 5 r)))),
    ("mem", memSame (ssT.mem.map (Wr.subst F)) (mergeBlks ss.vi ss.defs (dedup ss.mem))),
    ("facts", ssT.facts.all (fun f => ss.facts.any (Fact.same (f.subst F)))),
    ("al", ssT.al.all (fun t => ss.al.any ((t.subst F).same ·))),
    ("vi", (List.range ssT.vi.length).all (fun i => (lookupF F i).isSome || ssT.vi[i]? == ss.vi[i]?))]
  ", ".intercalate ((parts.filter (!·.2)).map (·.1))

/-- the fact at the undecided branch `ss` stopped at, as it is for the value `orc` -/
def factAt (P : Prog) (orc : Env) (ss : SState) : Fact :=
  match fetchSym P ss with
  | some (.branch op rs1 rs2 _, _) =>
    let a := ss.reg rs1
    let b := ss.reg rs2
    ⟨op, a, b, evalBranch op (a.eval (ss.Γ orc)) (b.eval (ss.Γ orc))⟩
  | _ => ⟨.beq, Term.const 0, Term.const 0, true⟩

def lf (name : String) (f : Fact) : String :=
  s!"def {name} : Fact :=\n  {Std.Format.pretty (repr f) 100000000}\n"

def emitAll (cs : List Nat) (n : Nat) (K : Nat) (mode : Nat) : IO Unit := do
  let L := layoutOf cs n
  let P := Prog.ofLayout cs n L
  IO.println s!"def L : Elf.Layout :=\n  {Std.Format.pretty (repr L) 100000000}\n"
  IO.println "def P : Prog := Prog.ofLayout cs csSize L\n"
  IO.println "theorem hL : layoutOf cs csSize = L := by decide +kernel\n"
  let e := entrySState L
  let r := symRun P 1000000 e
  IO.println "def A0 : SState := entrySState L\n"
  let (o, a, aS) := segs P "A" K e (some (r.1 - 1))
  IO.println o
  IO.println s!"def aLast : SState := {a}\n"
  let ssH := loopHead aS
  IO.println s!"def ssH : SState := loopHead aLast\n"
  IO.println s!"-- report: argv loop ok: {argvLoopOk P ssH}"
  let E := lpE P ssH
  IO.println (lit "B0" E)
  IO.println "theorem hE : lpE P ssH = B0 := by decide +kernel\n"
  let (o, b, bS) := segs P "B" K E none
  IO.println o
  IO.println s!"def bLast : SState := {b}\n"
  IO.println s!"def C0 : SState := bLast.afterCall\n"
  let (o, c, RD) := segs P "C" K bS.afterCall none
  IO.println o
  IO.println s!"def RD : SState := {c}\n"
  IO.println s!"-- report: read: ecall {isEcall P RD} readOk {readOk P RD (Term.const 0) 1}"
  -- the two reads, to `openat`
  IO.println "def Z0 : SState := RD.afterCallIn 0 0\n"
  let (o, z, OPZ) := segs P "Z" K (RD.afterCallIn 0 0) none
  IO.println o
  IO.println s!"def OPZ : SState := {z}\n"
  IO.println "def Y0 : SState := RD.afterRead (Term.const 0) 1\n"
  let (o, y, OPY) := segs P "Y" K (RD.afterRead (Term.const 0) 1) none
  IO.println o
  IO.println s!"def OPY : SState := {y}\n"
  let nA := ((OPY.mem.find? (·.blk.isSome)).map (·.addr)).getD (Term.const 0)
  let kM := (OPY.mem.findIdx? (·.blk.isSome)).getD 0
  IO.println s!"def nA : Term := {Std.Format.pretty (repr nA) 100000000}\n"
  IO.println s!"def kM : Nat := {kM}\n"
  IO.println "def N : SState := mkN OPY nA\n"
  let N := mkN OPY nA
  IO.println s!"-- report: openat: ecall {isEcall P OPZ} {isEcall P OPY} pc {OPZ.pc.toNat} {OPY.pc.toNat} N.wf {N.wf}"
  -- a failed `openat`
  let orcF : Env := ⟨fun i => if i == N.vi.length then (0 - 2 : BitVec 64) else if i == inBase then 5 else 1, fun _ => 0⟩
  IO.println "def FA0 : SState := N.afterCallIn (2 ^ 64 - 4095) (2 ^ 64 - 1)\n"
  let G0 := N.afterCallIn (2 ^ 64 - 4095) (2 ^ 64 - 1)
  let (o, g1, G1) := segs P "FA" K G0 none
  IO.println o
  IO.println s!"def G1 : SState := {g1}\n"
  let f1 := factAt P orcF G1
  IO.println (lf "g1" f1)
  IO.println "def FB0 : SState := addF G1 g1\n"
  let (o, g2, G2) := segs P "FB" K (addF G1 f1) none
  IO.println o
  IO.println s!"def G2 : SState := {g2}\n"
  let f2 := factAt P orcF G2
  IO.println (lf "g2" f2)
  IO.println "def FC0 : SState := addF G2 g2\n"
  let (o, ge, GE) := segs P "FC" K (addF G2 f2) none
  IO.println o
  IO.println s!"def GE : SState := {ge}\n"
  IO.println s!"-- report: fail: exit {isEcall P GE} {repr (GE.reg 10)}"
  -- `openat` returned 3
  IO.println "def O0 : SState := N.afterCallIn 3 3\n"
  let O0 := N.afterCallIn 3 3
  if mode == 0 then
    let (o, ow, OW) := segs P "O" K O0 none
    IO.println o
    IO.println s!"def OW : SState := {ow}\n"
    IO.println s!"-- report: write: {pt (OW.reg 17)} a0 {pt (OW.reg 10)} a1 {pt (OW.reg 11)} a2 {pt (OW.reg 12)} defs {OW.defs.map pd} vi {OW.vi.length}"
    IO.println "def W0 : SState := OW.afterCallIn 0 255\n"
    let (o, oc, OC) := segs P "W" K (OW.afterCallIn 0 255) none
    IO.println o
    IO.println s!"def OC : SState := {oc}\n"
    IO.println "def E0 : SState := OC.afterCallIn 0 0\n"
    let (o, oe, OE) := segs P "E" K (OC.afterCallIn 0 0) none
    IO.println o
    IO.println s!"def OE : SState := {oe}\n"
    IO.println s!"-- report: OC a0 {pt (OC.reg 10)} vi {OC.vi.length}"
    IO.println s!"-- report: close {repr (OC.reg 17)}, exit {repr (OE.reg 17)} {repr (OE.reg 10)}"
  else
    let k := stepsTo P O0 mode
    let (o, s1, S1) := segs P "O" K O0 (some k)
    IO.println o
    IO.println s!"def S1 : SState := {s1}\n"
    -- one pass of the loop from a head `Hd`, to the head again
    let pass (Hd : SState) : SState :=
      let X := (symRun P 1000 Hd).2.1
      let XW := (symRun P 1000 (addF X ⟨.bgeu, X.reg 10, X.reg 11, false⟩)).2.1
      let XB0 := XW.afterCallIn 0 1
      (symRun P (stepsTo P XB0 mode) XB0).2.1
    -- the first head: `a0`, `a1`, `i` variables
    let b0 := S1.vi.length
    let H0 := mkHead S1 [10, 11] []
    IO.println (lit "H0" H0)
    IO.println s!"-- report: R0 {(headF S1 b0 (S1.reg 8) [10, 11] []).map fun (i, t) => s!"{i} := {pt t}"}"
    IO.println s!"def R0 : List (Nat × Term) :=\n  {Std.Format.pretty (repr (headF S1 b0 (S1.reg 8) [10, 11] [])) 100000000}\n"
    let CT0 := pass H0
    -- the head of the later passes, from the state after the first: generalize what a pass changes
    let b1 := CT0.vi.length
    let mut rs : List Nat := [10, 11]
    let mut as : List Term := []
    for _ in List.range 8 do
      let H := mkHead CT0 rs as
      let CT := pass H
      let F := headF CT b1 (H.reg 8) rs as
      if resetOk CT H F then break
      let newRs := (List.range 32).filter fun r =>
        !rs.contains r && !(((H.reg (BitVec.ofNat 5 r)).subst F).same (CT.reg (BitVec.ofNat 5 r)))
      let newAs := (H.mem.filter (·.blk.isNone)).filterMap fun w =>
        if (as.contains w.addr) || w.addr == (H.reg 8).addK (-0x20) then none
        else if ((w.val.subst F).same (valAt CT w.addr)) then none else some w.addr
      rs := rs ++ newRs
      as := as ++ newAs
    let H1 := mkHead CT0 rs as
    IO.println s!"-- report: head: regs {rs}, words {as.length}"
    IO.println (lit "H1" H1)
    let emitPass (p : String) (Hd Ht : SState) (bt : Nat) : IO Unit := do
      IO.println s!"def {p}X0 : SState := {if p == "P" then "H0" else "H1"}\n"
      let (o, x, X) := segs P s!"{p}X" K Hd none
      IO.println o
      IO.println s!"def {p}X : SState := {x}\n"
      let f : Fact := ⟨.bgeu, X.reg 10, X.reg 11, true⟩
      IO.println s!"def {p}fT : Fact := ⟨.bgeu, {p}X.reg 10, {p}X.reg 11, true⟩\n"
      IO.println s!"def {p}fF : Fact := ⟨.bgeu, {p}X.reg 10, {p}X.reg 11, false⟩\n"
      IO.println s!"-- report: {p} branch a0 {pt (X.reg 10)} a1 {pt (X.reg 11)} defs {X.defs.map pd} vi {X.vi.length}"
      IO.println s!"def {p}T0 : SState := addF {p}X {p}fT\n"
      let (o, xc, XC) := segs P s!"{p}T" K (addF X f) none
      IO.println o
      IO.println s!"def {p}XC : SState := {xc}\n"
      IO.println s!"def {p}E0 : SState := {p}XC.afterCallIn 0 0\n"
      let (o, xe, XE) := segs P s!"{p}E" K (XC.afterCallIn 0 0) none
      IO.println o
      IO.println s!"def {p}XE : SState := {xe}\n"
      IO.println s!"-- report: {p} exit: close {repr (XC.reg 17)}, exit {repr (XE.reg 17)} {repr (XE.reg 10)}"
      IO.println s!"def {p}F0 : SState := addF {p}X {p}fF\n"
      let (o, xw, XW) := segs P s!"{p}F" K (addF X { f with res := false }) none
      IO.println o
      IO.println s!"def {p}XW : SState := {xw}\n"
      IO.println s!"def {p}B0 : SState := {p}XW.afterCallIn 0 1\n"
      let XB0 := XW.afterCallIn 0 1
      let k2 := stepsTo P XB0 mode
      let (o, ct, CT) := segs P s!"{p}B" K XB0 (some k2)
      IO.println o
      IO.println s!"def {p}CT : SState := {ct}\n"
      let F := headF CT bt (Ht.reg 8) rs as
      IO.println s!"def {p}R : List (Nat × Term) :=\n  {Std.Format.pretty (repr F) 100000000}\n"
      IO.println s!"-- report: {p} write {repr (XW.reg 17)} {repr (XW.reg 12)}; back after {k2}; reset {resetOk CT Ht F} {whyReset CT Ht F}"
      IO.println s!"-- report: {p} CT defs {CT.defs.map pd} R {F.map fun (i, t) => s!"{i} := {pt t}"} XW a0 {pt (XW.reg 10)} XC a0 {pt (XC.reg 10)} vi {XW.vi.length}"
    emitPass "P" H0 H1 b1
    emitPass "Q" H1 H1 b1
    IO.println s!"-- report: first reset {resetOk S1 H0 (headF S1 b0 (S1.reg 8) [10, 11] [])}"

#eval emitAll cs csSize 100 mode
