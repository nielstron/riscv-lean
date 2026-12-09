/-! Body of the run generator (not part of any proof). `make_proof.py` puts it after an executable's
chunks (`cs`, `csSize`), an `import RISCV.User.Env.SymExec.BlockFilter` and `def mode`, and runs it.
It runs the symbolic executor and prints, in Lean, the symbolic states the proof names and the runs
between them, each cut into segments of `K` steps that the kernel checks on their own
(`symRun … = … := by decide +kernel`), chained as `SymPath`s:

* `pathA`: the entry to musl's program-name loop (`ssH` is its head, as in `scripts/symexec`);
* `pathB`: the loop's exit to `set_tid_address`; `pathC`: from there to `read(0, &n, 1)` (`RD`);
* `pathZ`: after a `read` at the end of input, to `exit_group` (`ZE`);
* `mode = 0` (straight line): `pathY`, after a `read` of one byte, to `exit_group` (`YE`);
* `mode > 0` (a loop whose head is at address `mode`): `pathY` to the head (`S1`); the head with
  variables for `a0`, `a1`, `i` and `s` (`H`) and the reset to it (`F0`); `pathX`, from the head to
  the loop's branch (`X`); `pathET`, the branch taken, to `exit_group` (`ET`); `pathCT`, the branch
  not taken, back to the head (`CT`), and the reset (`F1`). -/
open RV64.User RV64.User.Env RV64.User.Env.SymExec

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
    let rhs := match r.2.2 with | none => "none" | some w => s!"some {repr w}"
    let out := out ++ lit nxt r.2.1 ++
      s!"theorem {pfx}_ok{i} : symRun P {k} {cur} = ({r.1}, {nxt}, {rhs}) := by decide +kernel\n\n"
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

/-- the loop head: `a0`, `a1` and the words `i` (at `s0 - 32`) and `s` (at `s0 - 28`) become
variables `b`, `b + 1`, `b + 2`, `b + 3` -/
def mkHead (S1 : SState) : SState :=
  let b := S1.vi.length
  let aI := (S1.reg 8).addK (-0x20)
  let aS := (S1.reg 8).addK (-0x1c)
  let m := (mergeBlks S1.vi S1.defs (dedup S1.mem)).map fun w =>
    if w.blk.isNone && w.addr == aI then { w with val := Term.ofRef (.var (b + 2)) }
    else if w.blk.isNone && w.addr == aS then { w with val := Term.ofRef (.var (b + 3)) }
    else w
  { S1 with regs := (S1.regs.set 10 (Term.ofRef (.var b))).set 11 (Term.ofRef (.var (b + 1))),
            mem := m, vi := S1.vi ++ [full, full, full, full] }

def valAt (ss : SState) (a : Term) : Term :=
  ((dedup ss.mem).find? (fun w => w.blk.isNone && w.addr == a)).map (·.val) |>.getD (Term.const 0)

def headF (ss : SState) (b : Nat) (s0 : Term) : List (Nat × Term) :=
  [(b, ss.reg 10), (b + 1, ss.reg 11), (b + 2, valAt ss (s0.addK (-0x20))),
   (b + 3, valAt ss (s0.addK (-0x1c)))]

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
  IO.println s!"-- report: tid: {repr (bS.reg 17)} ecall {isEcall P bS}"
  IO.println s!"def C0 : SState := bLast.afterCall\n"
  let (o, c, RD) := segs P "C" K bS.afterCall none
  IO.println o
  IO.println s!"def RD : SState := {c}\n"
  IO.println s!"-- report: read: {repr (RD.reg 17)} ecall {isEcall P RD} readOk {readOk P RD (Term.const 0) 1}"
  -- end of input
  IO.println "def Z0 : SState := RD.afterCallIn 0 0\n"
  let (o, z, ZE) := segs P "Z" K (RD.afterCallIn 0 0) none
  IO.println o
  IO.println s!"def ZE : SState := {z}\n"
  IO.println s!"-- report: eof exit: {repr (ZE.reg 17)} {repr (ZE.reg 10)} ecall {isEcall P ZE}"
  -- one byte
  let Y0 := RD.afterRead (Term.const 0) 1
  IO.println "def Y0 : SState := RD.afterRead (Term.const 0) 1\n"
  if mode == 0 then
    let (o, y, YE) := segs P "Y" K Y0 none
    IO.println o
    IO.println s!"def YE : SState := {y}\n"
    IO.println s!"-- report: byte exit: {repr (YE.reg 17)} {repr (YE.reg 10)} ecall {isEcall P YE}"
  else
    let k := stepsTo P Y0 mode
    let (o, y, S1) := segs P "Y" K Y0 (some k)
    IO.println o
    IO.println s!"def S1 : SState := {y}\n"
    let H := mkHead S1
    let bv := S1.vi.length
    IO.println (lit "H" H)
    IO.println s!"def F0 : List (Nat × Term) :=\n  {Std.Format.pretty (repr (headF S1 bv (S1.reg 8))) 100000000}\n"
    IO.println "def X0 : SState := H\n"
    let (o, x, X) := segs P "X" K H (some 2)
    IO.println o
    IO.println s!"def X : SState := {x}\n"
    let f : Fact := ⟨.bltu, X.reg 10, X.reg 11, true⟩
    IO.println "def fT : Fact := ⟨.bltu, X.reg 10, X.reg 11, true⟩\n"
    IO.println "def fF : Fact := ⟨.bltu, X.reg 10, X.reg 11, false⟩\n"
    IO.println "def XT0 : SState := addF X fT\n"
    let (o, et, ET) := segs P "XT" K (addF X f) none
    IO.println o
    IO.println s!"def ET : SState := {et}\n"
    IO.println s!"-- report: loop exit: {repr (ET.reg 17)} {repr (ET.reg 10)} ecall {isEcall P ET}"
    IO.println "def XF0 : SState := addF X fF\n"
    let XF := addF X { f with res := false }
    let k2 := stepsTo P XF mode
    let (o, ct, CT) := segs P "XF" K XF (some k2)
    IO.println o
    IO.println s!"def CT : SState := {ct}\n"
    IO.println s!"def F1 : List (Nat × Term) :=\n  {Std.Format.pretty (repr (headF CT bv (H.reg 8))) 100000000}\n"
    IO.println s!"-- report: loop: head after {k}, back after {k2}; resets {resetOk S1 H (headF S1 bv (S1.reg 8))} {resetOk CT H (headF CT bv (H.reg 8))}"

#eval emitAll cs csSize 100 mode
