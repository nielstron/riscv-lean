/-! Body of the run generator (not part of any proof). `make_proof.py` puts it after an executable's
chunks (`cs`, `csSize`), an `import RISCV.User.Env.SymExec.BlockFilter` and `def mode`, and runs it
(`lean --run`). It runs the symbolic executor and prints, in Lean, the symbolic states the proof
names and the runs between them, each cut into segments of `K` steps that the kernel checks on
their own (`symRun … = … := by decide +kernel`), chained as `SymPath`s:

* both programs: `pathA` (entry to musl's program-name loop, `ssH` its head), `pathB` (to
  `set_tid_address`), `pathC` (to `read(0, &n, 1)`, `RD`); `pathZ`, after a read at the end of the
  input, to `write(1, …, 1)` (`ZW`), and `pathZE` on to `exit_group` (`ZE`);
* `mode = 0`, the baseline (`for (i = 0; i < n; i++) write(1, "*", 1); write(1, "\n", 1)` at
  -O0): `pathY`, after a read of one byte, to the loop head (`S1`); the head `H` (`mkHead`: the
  word `i`, registers and stack words that differ from pass to pass become variables) and the
  resets `F0`, `F1`; `pathX` to the branch `i >= n` (`X`); `pathXF`, not taken, to the write of a
  star (`WS`), `pathXS` back to the head (`CT`); `pathXT`, taken, to the write of the newline
  (`WN`), `pathXN` to `exit_group` (`XE`);
* `mode = 1`, the submission (one `write` of a buffer filled by a loop, at -O2): `pathY` to the
  branch `n == 0` (`Yb`); `pathY0`, `n = 0`, to the write (`W0`) and `pathV` to `exit_group`
  (`VE`); `pathY1`, `n ≠ 0`, to the fill loop's head (`S1`), which is *rebased* (`Rel.rebase`) to
  the head `H` (variables `n` and `k`, the memory forgotten but for main's saved registers) by
  `F0`; from `H`, in the program restricted to its read-only parts (`Q`), `pathX` to the branch
  `p != buf + n` (`X`), `pathXT` (taken) back to the head (`CT`, rebased by `F1`), `pathXF` to
  the write (`W`) and `pathE` to `exit_group` (`EE`). -/
open RV64.User RV64.User.Env RV64.User.Env.SymExec

/-- evaluate now (the compiler would otherwise recompute shared pure values) -/
@[noinline] def keep {α : Type} (x : α) : IO α := pure x

def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def report (s : String) : IO Unit := do IO.eprintln s!"report: {s}"; (← IO.getStderr).flush

def pp {α : Type} [Repr α] (x : α) : String := Std.Format.pretty (repr x) 100000000

def lit (name : String) (ss : SState) : String :=
  s!"def {name} : SState :=\n  {pp ss}\n"

/-- segments of at most `K` steps from `ss` (named `{pfx}0`) for `total` steps, or until the
executor stops; returns the text, the last state's name and the state -/
partial def segs (P : Prog) (pname : String) (pfx : String) (K : Nat) (ss : SState) (total : Option Nat) :
    String × String × SState :=
  let rec go (ss : SState) (i : Nat) (rest : Option Nat) (out : String) (path : String) :
      String × String × SState :=
    let k := match rest with | some t => min K t | none => K
    if k == 0 then (out ++ s!"theorem path{pfx} : SymPath {pname} {pfx}0 {pfx}{i} :=\n  {path}(.refl _)\n", s!"{pfx}{i}", ss) else
    let r := symRun P k ss
    let cur := s!"{pfx}{i}"
    let nxt := s!"{pfx}{i+1}"
    let rhs := match r.2.2 with | none => "none" | some w => s!"some {repr w}"
    let out := out ++ lit nxt r.2.1 ++
      s!"theorem {pfx}_ok{i} : symRun {pname} {k} {cur} = ({r.1}, {nxt}, {rhs}) := by decide +kernel\n\n"
    let path := path ++ s!".step {pfx}_ok{i} <| "
    let rest := rest.map (· - r.1)
    if r.2.2.isSome || r.1 < k || rest == some 0 then
      (out ++ s!"theorem path{pfx} : SymPath {pname} {pfx}0 {nxt} :=\n  {path}(.refl _)\n", nxt, r.2.1)
    else go r.2.1 (i + 1) rest out path
  go ss 0 total "" ""

/-- emit a run of `total` steps (or to the stop) from `ss`, named `{pfx}0`, and name its last state -/
def run (P : Prog) (pname pfx : String) (start : String) (ss : SState) (total : Option Nat) (last : String) :
    IO SState := do
  if start != "" then say s!"def {pfx}0 : SState := {start}\n"
  -- run exactly to the stop, so that no segment ends with a reason (long strings are slow to check)
  let total := total.getD (symRun P 1000000 ss).1
  let (o, z, zS) := segs P pname pfx 100 ss (some total)
  say o
  say s!"def {last} : SState := {z}\n"
  keep zS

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

def hx (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-! ## The baseline's head -/

/-- the head from `S1`: registers `rv` and the values of the (normalized) memory entries `mv`
become variables `b, b + 1, …` (registers first) -/
def mkHead (S1 : SState) (rv mv : List Nat) : SState :=
  let b := S1.vi.length
  let nm := mergeBlks S1.vi S1.defs (dedup S1.mem)
  let regs := (rv.zipIdx).foldl (fun rs (r, j) => rs.set r (Term.ofRef (.var (b + j)))) S1.regs
  let mem := nm.zipIdx.map fun (w, i) => match mv.idxOf? i with
    | some j => { w with val := Term.ofRef (.var (b + rv.length + j)) }
    | none => w
  { S1 with regs := regs, mem := mem, vi := S1.vi ++ List.replicate (rv.length + mv.length) full }

/-- the terms of a state for the head's variables -/
def headF (ss : SState) (b : Nat) (rv mv : List Nat) : List (Nat × Term) :=
  let nm := mergeBlks ss.vi ss.defs (dedup ss.mem)
  rv.zipIdx.map (fun (r, j) => (b + j, ss.reg (BitVec.ofNat 5 r))) ++
  mv.zipIdx.map (fun (i, j) => (b + rv.length + j, (nm.getD i ⟨Term.const 0, 0, Term.const 0, none⟩).val))

/-- the run of one pass of the baseline's loop body from the head `H`: to the write of the star,
and from after it back to the head -/
def basePass (P : Prog) (H : SState) : Option (SState × SState × SState × List Def) :=
  let X := (symRun P 2 H).2.1
  let fF : Fact := ⟨.bgeu, X.reg 10, X.reg 11, false⟩
  let WS := (symRun P 100000 (addF X fF)).2.1
  match readOut P WS.vi WS.mem (WS.reg 11) 1 WS.defs with
  | some (_, d) =>
    let W1 := WS.afterWrite 1 d
    let k := stepsTo P W1 0x11334
    some (X, WS, (symRun P k W1).2.1, d)
  | none => none

/-- the registers and memory entries that a pass changes, beyond those already variables -/
def diffs (H CT : SState) (rv mv : List Nat) : List Nat × List Nat :=
  let nH := mergeBlks H.vi H.defs (dedup H.mem)
  let nC := mergeBlks CT.vi CT.defs (dedup CT.mem)
  ((List.range 32).filter (fun r => r != 0 && !rv.contains r &&
      !(H.reg (BitVec.ofNat 5 r)).same (CT.reg (BitVec.ofNat 5 r))),
   (List.range nH.length).filter (fun i => !mv.contains i &&
      !((nH.getD i ⟨Term.const 0, 0, Term.const 0, none⟩).val.same
        (nC.getD i ⟨Term.const 0, 0, Term.const 0, none⟩).val)))

partial def fixHead (P : Prog) (S1 : SState) (rv mv : List Nat) (fuel : Nat) : IO (List Nat × List Nat) := do
  let H ← keep (mkHead S1 rv mv)
  match basePass P H with
  | none => throw (IO.userError "pass: readOut failed")
  | some (_, _, CT, _) =>
    let (dr, dm) := diffs H CT rv mv
    report s!"head: regs {rv} mem {mv}; new {dr} {dm}"
    if (dr.isEmpty && dm.isEmpty) || fuel == 0 then pure (rv, mv)
    else fixHead P S1 (rv ++ dr) (mv ++ dm) (fuel - 1)

/-! ## The runs -/

def emitAll (cs : List Nat) (n : Nat) (mode : Nat) : IO Unit := do
  let L ← keep (layoutOf cs n)
  let P ← keep (Prog.ofLayout cs n L)
  say s!"def L : Elf.Layout :=\n  {pp L}\n"
  say "def P : Prog := Prog.ofLayout cs csSize L\n"
  say "theorem hL : layoutOf cs csSize = L := by decide +kernel\n"
  let e ← keep (entrySState L)
  let r ← keep (symRun P 1000000 e)
  let aS ← run P "P" "A" "entrySState L" e (some (r.1 - 1)) "aLast"
  let ssH ← keep (loopHead aS)
  say s!"def ssH : SState := loopHead aLast\n"
  report s!"argv loop ok: {argvLoopOk P ssH}"
  let E ← keep (lpE P ssH)
  say (lit "B0" E)
  say "theorem hE : lpE P ssH = B0 := by decide +kernel\n"
  let bS ← run P "P" "B" "" E none "bLast"
  report s!"tid: {repr (bS.reg 17)} ecall {isEcall P bS}"
  let RD ← run P "P" "C" "bLast.afterCall" bS.afterCall none "RD"
  report s!"read: {repr (RD.reg 17)} ecall {isEcall P RD} readOk {readOk P RD (Term.const 0) 1}"
  -- end of input: write the newline, exit
  let ZW ← run P "P" "Z" "RD.afterCallIn 0 0" (RD.afterCallIn 0 0) none "ZW"
  match readOut P ZW.vi ZW.mem (ZW.reg 11) 1 ZW.defs with
  | some (ts, d) =>
    say s!"def tsZ : List Term := {pp ts}\n\ndef dZ : List Def :=\n  {pp d}\n"
    let ZE ← run P "P" "ZE" "ZW.afterWrite 1 dZ" (ZW.afterWrite 1 d) none "ZE"
    report s!"eof: writeOk {writeOk P ZW 1} ts {pp ts}; exit {repr (ZE.reg 17)} {repr (ZE.reg 10)} ecall {isEcall P ZE}"
  | none => report "eof: readOut failed"
  let Y0 ← keep (RD.afterRead (Term.const 0) 1)
  if mode == 0 then
    let k := stepsTo P Y0 0x11334
    let S1 ← run P "P" "Y" "RD.afterRead (Term.const 0) 1" Y0 (some k) "S1"
    -- the word `i` (at `s0 - 0x1c`), `a0` and `a1` are variables; then what the pass changes
    let nm := mergeBlks S1.vi S1.defs (dedup S1.mem)
    let iIdx := nm.findIdx (fun w => w.blk.isNone && w.addr == (S1.reg 8).addK (-0x1c))
    let (rv, mv) ← fixHead P S1 [10, 11] [iIdx] 10
    let H ← keep (mkHead S1 rv mv)
    let b := S1.vi.length
    say (lit "H" H)
    say s!"def F0 : List (Nat × Term) :=\n  {pp (headF S1 b rv mv)}\n"
    say s!"-- head variables: registers {rv} from {b}, memory entries {mv}; i is variable {b + rv.length}\n"
    let X ← run P "P" "X" "H" H (some 2) "X"
    say "def fT : Fact := ⟨.bgeu, X.reg 10, X.reg 11, true⟩\n"
    say "def fF : Fact := ⟨.bgeu, X.reg 10, X.reg 11, false⟩\n"
    let fF : Fact := ⟨.bgeu, X.reg 10, X.reg 11, false⟩
    let WS ← run P "P" "XF" "addF X fF" (addF X fF) none "WS"
    match readOut P WS.vi WS.mem (WS.reg 11) 1 WS.defs with
    | none => report "star: readOut failed"
    | some (ts, d) =>
      say s!"def tsS : List Term := {pp ts}\n\ndef dS : List Def :=\n  {pp d}\n"
      let W1 := WS.afterWrite 1 d
      let k2 := stepsTo P W1 0x11334
      let CT ← run P "P" "XS" "WS.afterWrite 1 dS" W1 (some k2) "CT"
      say s!"def F1 : List (Nat × Term) :=\n  {pp (headF CT b rv mv)}\n"
      report s!"star: writeOk {writeOk P WS 1} ts {pp ts}; resets {resetOk S1 H (headF S1 b rv mv)} {resetOk CT H (headF CT b rv mv)}"
    let fT : Fact := ⟨.bgeu, X.reg 10, X.reg 11, true⟩
    let WN ← run P "P" "XT" "addF X fT" (addF X fT) none "WN"
    match readOut P WN.vi WN.mem (WN.reg 11) 1 WN.defs with
    | none => report "newline: readOut failed"
    | some (ts, d) =>
      say s!"def tsN : List Term := {pp ts}\n\ndef dN : List Def :=\n  {pp d}\n"
      let XE ← run P "P" "XN" "WN.afterWrite 1 dN" (WN.afterWrite 1 d) none "XE"
      report s!"newline: writeOk {writeOk P WN 1} ts {pp ts}; exit {repr (XE.reg 17)} {repr (XE.reg 10)} ecall {isEcall P XE}"
  else
    let ro : List (Nat × Nat) :=
      (L.segs.filter (fun s => !s.region.w)).map (fun s => (s.region.lo, s.region.hi)) ++
      [(0x12ce8, 0x12d60), (0x13d70, 0x13d71)]
    say s!"def ro : List (Nat × Nat) := {pp ro}\n"
    say "def Q : Prog := P.restrict ro\n"
    let Q ← keep (P.restrict ro)
    let Yb ← run P "P" "Y" "RD.afterRead (Term.const 0) 1" Y0 none "Yb"
    say "def f0 : Fact := ⟨.beq, Yb.reg 12, Term.const 0, true⟩\n"
    say "def f1 : Fact := ⟨.beq, Yb.reg 12, Term.const 0, false⟩\n"
    let f0 : Fact := ⟨.beq, Yb.reg 12, Term.const 0, true⟩
    -- n = 0: straight to the write
    let W0 ← run P "P" "Y0" "addF Yb f0" (addF Yb f0) none "W0"
    let E0 ← run P "P" "V" "W0.afterWriteN" W0.afterWriteN none "VE"
    report s!"n = 0: write {repr (W0.reg 17)} {repr (W0.reg 12)}; exit {repr (E0.reg 17)} {repr (E0.reg 10)} ecall {isEcall P E0}"
    -- n ≠ 0: to the loop head
    let S1 ← run P "P" "Y1" "addF Yb f1" (addF Yb { f0 with res := false }) (some 4) "S1"
    let nv := S1.vi.length
    let kv := nv + 1
    let bufT := (S1.reg 8).addK (-0x112)
    say s!"def bufT : Term := {pp bufT}\n"
    let regs := (((S1.regs.set 10 (bufT.add (Term.ofRef (.var kv)))).set 11
      (bufT.add (Term.ofRef (.var nv)))).set 12 (Term.ofRef (.var nv)))
    let sp := S1.reg 2
    let inFrame (w : Wr) : Bool := match (w.addr.sub sp).asConst with
      | some d => decide (0x110 ≤ d.toNat ∧ d.toNat < 0x120)
      | none => false
    let kept := (dedup S1.mem).filter (fun w => w.blk.isNone && w.n ≤ 8 && inFrame w)
    let H : SState := { pc := S1.pc, regs := regs, defs := [], mem := kept, facts := [], vi := S1.vi ++ [⟨1, 255, 1⟩, ⟨0, 254, 1⟩], al := S1.al.filter (fun t => t.wf 0 && t.lowVars), rf := S1.rf.filter (fun f => f.1.wf 0 && f.1.lowVars) }
    let H ← keep H
    say (lit "H" H)
    let F0 : List (Nat × Term) := [(nv, S1.reg 12), (kv, Term.const 0)]
    say s!"def F0 : List (Nat × Term) := {pp F0}\n"
    report s!"head: n is variable {nv}, k {kv}; rebase S1: {rebaseOk P ro S1 H F0}"
    let X ← run Q "Q" "X" "H" H (some 2) "X"
    say "def fT : Fact := ⟨.bne, X.reg 10, X.reg 11, true⟩\n"
    say "def fF : Fact := ⟨.bne, X.reg 10, X.reg 11, false⟩\n"
    let fT : Fact := ⟨.bne, X.reg 10, X.reg 11, true⟩
    let CT ← run Q "Q" "XT" "addF X fT" (addF X fT) (some 1) "CT"
    let F1 : List (Nat × Term) := [(kv, (Term.ofRef (.var kv)).addK 1)]
    say s!"def F1 : List (Nat × Term) := {pp F1}\n"
    report s!"back: pc {hx CT.pc.toNat}; rebase CT: {rebaseOk Q ro CT H F1}"
    let W ← run Q "Q" "XF" "addF X fF" (addF X { fT with res := false }) none "W"
    let E ← run Q "Q" "E" "W.afterWriteN" W.afterWriteN none "EE"
    report s!"write {repr (W.reg 17)} {repr (W.reg 12)}; exit {repr (E.reg 17)} {repr (E.reg 10)} ecall {isEcall Q E}"
    report s!"W window: {pp (W.mem.filter (!·.avoidsT W.vi W.defs bufT 256))}"
    report s!"W0 window: {pp (W0.mem.filter (!·.avoidsT W0.vi W0.defs bufT 256))}"
    report s!"CT window: {pp (CT.mem.filter (!·.avoidsT CT.vi CT.defs bufT 256))}"

def main : IO Unit := emitAll cs csSize mode
