/-! Generator for the shared summaries (not part of any proof): it prints, for one executable, the
symbolic runs and checks a summary of `common/lean` needs (`StrlenFacts`, …). A generator file
puts it after `import CommonStrlen` (and the other shared modules), the executable's chunks and
`genlib.lean`; the program is named in the output as `PP.1`. -/
namespace RV64.User.Env.SymExec
open RV64.User RV64.User.Env

def stopFactG (P : Prog) (ss : SState) (res : Bool) : Fact :=
  match fetchSym P ss with
  | some (.branch op rs1 rs2 _, _) => ⟨op, ss.reg rs1, ss.reg rs2, res⟩
  | _ => ⟨.beq, Term.const 1, Term.const 0, res⟩

/-- the fresh start into a `strlen` head: the pointer `q`, and the variables of `a1`–`a5` that change -/
def slFOf (src head : SState) (q : Term) : List (Nat × Term) :=
  ([11, 12, 13, 14, 15].filterMap fun r =>
    let h := head.reg (BitVec.ofNat 5 r)
    let x := src.reg (BitVec.ofNat 5 r)
    if h == vT r && !(x == vT r) then some (r, x) else none) ++ [(32, q)]

def listS (F : List (Nat × Term)) : String :=
  "[" ++ ", ".intercalate (F.map fun (i, t) => s!"({i}, {tmS t})") ++ "]"

def factS (f : Fact) : String := s!"(⟨{repr f.op}, {tmS f.a}, {tmS f.b}, {f.res}⟩ : Fact)"

/-- a path from `ss` (named by the Lean expression `start`) to the next stop of the executor, or
to `pc` (`some`); prints `def {pfx}0`, the segments, `path{pfx}`, and `def {last}` -/
def pathTo (PP : String × Prog) (pfx start last : String) (ss : SState) (pc : Option Nat) : IO SState := do
  let total := pc.map (stepsTo PP.2 ss ·)
  runP PP pfx start last ss total

/-- `StrlenFacts PP.1 ro a lo hi`, named `nm` (`ro` is a Lean expression) -/
def emitStrlen (PP : String × Prog) (ro : List (Nat × Nat)) (roS : String) (a lo hi : Nat) (nm : String) : IO Unit := do
  let P := PP.2
  let aB := BitVec.ofNat 64 a
  let hd := s!"{a}#64 {lo} {hi}"
  let XE ← pathTo PP s!"{nm}E" s!"slE {hd}" s!"{nm}_XE" (slE aB lo hi) (some (a + 6))
  let A1 ← pathTo PP s!"{nm}A" s!"slB1 {hd}" s!"{nm}_A1" (slB1 aB lo hi) none
  let f1 := stopFactG P A1 true
  IO.println s!"def {nm}_f1 : Fact := {factS f1}\n"
  let X1W ← pathTo PP s!"{nm}T" s!"addF {nm}_A1 {nm}_f1" s!"{nm}_X1W" (addF A1 f1) (some (a + 58))
  let A2 ← pathTo PP s!"{nm}U" s!"addF {nm}_A1 \{ {nm}_f1 with res := !{nm}_f1.res }" s!"{nm}_A2"
    (addF A1 { f1 with res := !f1.res }) none
  let f2 := stopFactG P A2 true
  IO.println s!"def {nm}_f2 : Fact := {factS f2}\n"
  let X2 ← pathTo PP s!"{nm}V" s!"addF {nm}_A2 {nm}_f2" s!"{nm}_X2" (addF A2 f2) (some (a + 6))
  let Y2 ← pathTo PP s!"{nm}Y" s!"addF {nm}_A2 \{ {nm}_f2 with res := !{nm}_f2.res }" s!"{nm}_Y2"
    (addF A2 { f2 with res := !f2.res }) none
  let A3 ← pathTo PP s!"{nm}W" s!"slW {hd}" s!"{nm}_A3" (slW aB lo hi) none
  let f3t : Fact := ⟨.beq, aT 3, Term.const 0, true⟩
  let f3f : Fact := ⟨.beq, aT 3, Term.const 0, false⟩
  let X3 ← pathTo PP s!"{nm}X" s!"addF {nm}_A3 ⟨.beq, aT 3, Term.const 0, true⟩" s!"{nm}_X3" (addF A3 f3t) (some (a + 58))
  let X3p ← pathTo PP s!"{nm}Z" s!"addF {nm}_A3 ⟨.beq, aT 3, Term.const 0, false⟩" s!"{nm}_X3'" (addF A3 f3f) (some (a + 78))
  let A4 ← pathTo PP s!"{nm}B" s!"slB2 {hd}" s!"{nm}_A4" (slB2 aB lo hi) none
  let f4 := stopFactG P A4 true
  IO.println s!"def {nm}_f4 : Fact := {factS f4}\n"
  let X4 ← pathTo PP s!"{nm}C" s!"addF {nm}_A4 {nm}_f4" s!"{nm}_X4" (addF A4 f4) (some (a + 78))
  let Y4 ← pathTo PP s!"{nm}D" s!"addF {nm}_A4 \{ {nm}_f4 with res := !{nm}_f4.res }" s!"{nm}_Y4"
    (addF A4 { f4 with res := !f4.res }) none
  let FE := slFOf XE (slB1 aB lo hi) (vT 10)
  let F1W := slFOf X1W (slW aB lo hi) (vT 32)
  let F2 := slFOf X2 (slB1 aB lo hi) ((vT 32).addK 1)
  let F3 := slFOf X3 (slW aB lo hi) ((vT 32).addK 8)
  let F3' := slFOf X3p (slB2 aB lo hi) (vT 32)
  let F4 := slFOf X4 (slB2 aB lo hi) ((vT 32).addK 1)
  for (n, F) in [("FE", FE), ("F1W", F1W), ("F2", F2), ("F3", F3), ("F3'", F3'), ("F4", F4)] do
    IO.println s!"def {nm}_{n} : List (Nat × Term) := {listS F}\n"
  IO.println s!"def {nm} : StrlenFacts P ({roS}) {hd} where
  XE := {nm}_XE
  pE := path{nm}E
  FE := {nm}_FE
  hFE := by decide +kernel
  okE := by decide +kernel
  A1 := {nm}_A1
  p1 := path{nm}A
  f1 := {nm}_f1
  w1t := by decide +kernel
  w1f := by decide +kernel
  X1W := {nm}_X1W
  p1W := path{nm}T
  F1W := {nm}_F1W
  hF1W := by decide +kernel
  ok1W := by decide +kernel
  A2 := {nm}_A2
  p2 := path{nm}U
  f2 := {nm}_f2
  hf2 := by decide +kernel
  w2t := by decide +kernel
  w2f := by decide +kernel
  X2 := {nm}_X2
  p2B1 := path{nm}V
  F2 := {nm}_F2
  hF2 := by decide +kernel
  ok2B1 := by decide +kernel
  Y2 := {nm}_Y2
  p2Y := path{nm}Y
  e2 := by decide +kernel
  A3 := {nm}_A3
  p3 := path{nm}W
  hd3 := by decide +kernel
  w3t := by decide +kernel
  w3f := by decide +kernel
  X3 := {nm}_X3
  p3W := path{nm}X
  F3 := {nm}_F3
  hF3 := by decide +kernel
  ok3W := by decide +kernel
  X3' := {nm}_X3'
  p3B2 := path{nm}Z
  F3' := {nm}_F3'
  hF3' := by decide +kernel
  ok3B2 := by decide +kernel
  A4 := {nm}_A4
  p4 := path{nm}B
  f4 := {nm}_f4
  hf4 := by decide +kernel
  w4t := by decide +kernel
  w4f := by decide +kernel
  X4 := {nm}_X4
  p4B2 := path{nm}C
  F4 := {nm}_F4
  hF4 := by decide +kernel
  ok4B2 := by decide +kernel
  Y4 := {nm}_Y4
  p4Y := path{nm}D
  e4 := by decide +kernel
  hmem := by decide +kernel
"
  -- what the generator can check itself
  let checks := [("okE", rebaseOk P ro XE (slB1 aB lo hi) FE), ("ok1W", rebaseOk P ro X1W (slW aB lo hi) F1W),
    ("hf2", slByteFact A2 f2), ("ok2B1", rebaseOk P ro X2 (slB1 aB lo hi) F2), ("e2", slEnd P Y2),
    ("hd3", A3.defs == slWordDefs), ("ok3W", rebaseOk P ro X3 (slW aB lo hi) F3),
    ("ok3B2", rebaseOk P ro X3p (slB2 aB lo hi) F3'), ("hf4", slByteFact A4 f4),
    ("ok4B2", rebaseOk P ro X4 (slB2 aB lo hi) F4), ("e4", slEnd P Y4),
    ("hmem", [XE, X1W, X2, X3, X3p, X4].all (·.mem.isEmpty)),
    ("wf", (addF A1 f1).wf && (addF A2 f2).wf && (addF A3 f3t).wf && (addF A4 f4).wf)]
  report s!"{nm}: {checks.map fun (n, b) => s!"{n}={b}"}"
  for (n, b) in checks do
    if !b then
      report s!"FAILED {n}"
  report s!"{nm} rebase X1W: {rebaseWhy P ro X1W (slW aB lo hi) F1W}"
  report s!"{nm} rebase X3': {rebaseWhy P ro X3p (slB2 aB lo hi) F3'}"
  report s!"{nm} X1W regs {repr X1W.regs} vi {repr X1W.vi}"
  report s!"{nm} A2 defs {repr A2.defs} f2 {repr f2} A4 defs {repr A4.defs} Y2 a0 {repr (Y2.reg 10)}"

end RV64.User.Env.SymExec
