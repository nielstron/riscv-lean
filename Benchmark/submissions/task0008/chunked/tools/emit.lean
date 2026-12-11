/-! Body of the run generator (not part of any proof). `make_proof.py` puts it after an
executable's chunks (`cs`, `csSize`), `def mode`, the imports and `genlib.lean`, and runs it. It
prints, in Lean, the symbolic states the proofs name and the runs between them, cut into segments
of 100 steps that the kernel checks on their own (`symRun … = … := by decide +kernel`), and the
facts about them the proofs use, each checked by the kernel too.

Both programs (`mode = 0`: the baseline, `mode = 1`: the submission):

* `pathA`, `pathB`, `pathC`: musl's start-up to `set_tid_address` (`bLast`) and on to `openat`
  (`OP`);
* `pathE`, `pathE2`, `pathE3`: `openat` failed (`a0` in `[-4095, -1]`): two branches on it, taken
  (facts `fE1`, `fE2`), and on to `exit_group(255)` (`EE`);
* `pathK`: `openat` returned 3, to the first `read` (`R1`).

The baseline: `R1` restarts (`Rel.rebase`, `F0`) as the loop head `H`, at the `read(3, &c, 1)`.
From `H`: `pathZ`, `pathZE`: the read returned 0, to `close` (`ZC`) and `exit_group(s)` (`ZE`);
`pathD`, `pathDE`: `EISDIR`, to `close` (`DC`) and `exit_group(254)` (`DE`); `pathY`: one byte, back
to the read (`CT`), which restarts as `H` (`F1`).

The submission: from `R1`, `read(3, buf, 64)`: `pathRZ`, `pathRZE`: 0 bytes, to `close` and
`exit_group(0)`; `pathRD`, `pathRDE`: `EISDIR`, `exit_group(254)`; `pathY`: `n` bytes, to the inner
loop (`S1`), which restarts as its head `IH` (`F1`): `a1 = buf + i`, `a0 = buf + n`, `s1 = s`. From
`IH`: `pathX` to the branch `bne a1, a0` (`X`); taken (`fT`), `pathXT` back to the head (`CT`, `F2`);
not taken (`fF`), `pathXF` to the next `read` (`CTo`), which restarts as the outer head `OH` (`F4`).
From `OH`: `pathOZ`, `pathOZE`: 0 bytes, to `close` and `exit_group(s & 255)`; `pathW`: `n` bytes, to
the inner loop (`S2`), which restarts as `IH` (`F3`). -/

def errLo : Nat := 2 ^ 64 - 4095
def errHi : Nat := 2 ^ 64 - 1
def eisdir : BitVec 64 := BitVec.ofInt 64 (-21)

def runTo (P : Prog) (ss : SState) (pc : Nat) : Nat × SState × Option String :=
  symRun P (stepsTo P ss pc) ss

def emitAll (cs : List Nat) (n : Nat) (mode : Nat) : IO Unit := do
  let L := layoutOf cs n
  let P := Prog.ofLayout cs n L
  let PP := ("P", P)
  IO.println s!"def L : Elf.Layout :=\n  {Std.Format.pretty (repr L) 100000000}\n"
  IO.println "def P : Prog := Prog.ofLayout cs csSize L\n"
  IO.println "theorem hL : layoutOf cs csSize = L := by decide +kernel\n"
  -- start-up
  let e := entrySState L
  let r := symRun P 1000000 e
  IO.println "def A0 : SState := entrySState L\n"
  let (a, aS) ← segs PP "A" 100 e (some (r.1 - 1))
  IO.println s!"def aLast : SState := {a}\n"
  let ssH := loopHead aS
  IO.println s!"def ssH : SState := loopHead aLast\n"
  report s!"argv loop ok: {argvLoopOk P ssH}"
  let E := lpE P ssH
  IO.println (lit "B0" E)
  IO.println "theorem hE : lpE P ssH = B0 := by decide +kernel\n"
  let (b, bS) ← segs PP "B" 100 E none
  IO.println s!"def bLast : SState := {b}\n"
  report s!"tid: {tmS (bS.reg 17)} ecall {isEcall P bS}"
  let OP ← runP PP "C" "bLast.afterCall" "OP" bS.afterCall
  report s!"open: {tmS (OP.reg 17)} ecall {isEcall P OP}"
  -- open failed
  let EX1 ← runP PP "E" s!"OP.afterCallIn {errLo} {errHi}" "EX1" (OP.afterCallIn errLo errHi)
  let fE1 : Fact := ⟨.blt, EX1.reg 15, Term.const 0, true⟩
  IO.println "def fE1 : Fact := ⟨.blt, EX1.reg 15, Term.const 0, true⟩\n"
  let EX2 ← runP PP "E2" "addF EX1 fE1" "EX2" (addF EX1 fE1)
  let fE2 : Fact := ⟨.bltu, EX2.reg 15, EX2.reg 10, true⟩
  IO.println "def fE2 : Fact := ⟨.bltu, EX2.reg 15, EX2.reg 10, true⟩\n"
  let EE ← runP PP "E3" "addF EX2 fE2" "EE" (addF EX2 fE2)
  report s!"open error: {tmS (EX1.reg 15)} {tmS (EX2.reg 15)} {tmS (EX2.reg 10)} defs {repr EX2.defs[1]?} exit {tmS (EE.reg 17)} {tmS (EE.reg 10)} {isEcall P EE}"
  IO.println "/-! ### Facts about the states, checked by the kernel -/\n"
  IO.println "theorem hlay : Elf.layout ⟨chunkByte cs csSize, csSize⟩ = .ok L := hL ▸ layout_eq (by decide +kernel)\n"
  say "hseg" "SegsOk csSize L = true"
  say "hwf0" "(entrySState L).wf = true"
  say "hreset" "resetOk aLast ssH [(6, Term.const 0), (7, aLast.reg 15), (8, ((dedup aLast.mem).head?.map (·.val)).getD (Term.const 0))] = true"
  say "hloop" "argvLoopOk P ssH = true"
  say "hvi" "ssH.vi = argvVi"
  say "hrf" "ssH.rf = [(strJ, stackTop - 2 ^ 22, stackTop - 1)]"
  say "tT" "isEcall P bLast = true"
  say "t17" "bLast.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address)"
  say "tav" "bLast.avoids [(bLast.vi.length, Term.const 0)] = true"
  say "twf" "bLast.afterCall.wf = true"
  IO.println "theorem oF : OpenFacts P OP := ⟨symStep_of_isEcall (by decide +kernel), by decide +kernel, by decide +kernel,\n  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,\n  by decide +kernel, by decide +kernel, by decide +kernel⟩\n"
  say "oav" "OP.avoids [(OP.vi.length, Term.const 0)] = true"
  say "owf1" "OP.afterCall.wf = true"
  say "owfE" s!"(OP.afterCallIn {errLo} {errHi}).wf = true"
  say "oK" "retOk OP 3 = true"
  say "ovl" "OP.vi.length = 10"
  say "e15" "EX1.reg 15 = Term.ofRef (.atom 1)"
  say "ed1" "EX1.defs[1]? = some (.opImm .addiw 0 (Term.ofRef (.var 10)))"
  say "ewf1" "(addF EX1 fE1).wf = true"
  say "e2r15" "EX2.reg 15 = Term.const 0xfffffffffffff000#64"
  say "e2r10" "EX2.reg 10 = Term.ofRef (.atom 1)"
  say "e2d1" "EX2.defs[1]? = some (.opImm .addiw 0 (Term.ofRef (.var 10)))"
  say "ewf2" "(addF EX2 fE2).wf = true"
  say "eeT" "isEcall P EE = true"
  say "ee17" "EE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)"
  say "ee10" "EE.reg 10 = Term.const 255"
  -- open returned 3
  let R1 ← runP PP "K" "OP.retK 3" "R1" (OP.retK 3)
  report s!"first read: {tmS (R1.reg 17)} {tmS (R1.reg 12)} ecall {isEcall P R1}"
  if mode == 0 then
    -- the head, restarted from R1 and from one byte later
    let back (Q : Prog) (H : SState) : List SState := [(symRun Q 100000 (H.afterRead (Term.const 0) 1)).2.1]
    let (H0, _) := fixHead P R1 [] (back P)
    let ro := roOf L [R1, (back P H0).head!]
    let Q := P.restrict ro
    let (H, orgs) := fixHead P R1 [] (back Q)
    IO.println s!"def ro : List (Nat × Nat) := {ro}\n"
    IO.println "def Q : Prog := P.restrict ro\n"
    IO.println (lit "H" H)
    let F0 := headF P R1 orgs
    IO.println s!"def F0 : List (Nat × Term) := {Std.Format.pretty (repr F0) 100000000}\n"
    report s!"head vars {orgs.map (·.1)}; rebase R1: {rebaseOk P ro R1 H F0} {envFitsX R1 H F0 []} {rfFits R1 H F0}"
    let QQ := ("Q", Q)
    let ZC ← runP QQ "Z" "H.retK 0" "ZC" (H.retK 0)
    let ZE ← runP QQ "ZE" "ZC.retK 0" "ZE" (ZC.retK 0)
    report s!"eof: close {tmS (ZC.reg 17)} {tmS (ZC.reg 10)}, exit {tmS (ZE.reg 17)} {tmS (ZE.reg 10)} defs {repr ZE.defs}"
    let DC ← runP QQ "D" "H.retK (BitVec.ofInt 64 (-21))" "DC" (H.retK eisdir)
    let DE ← runP QQ "DE" "DC.retK 0" "DE" (DC.retK 0)
    report s!"dir: close {tmS (DC.reg 17)} {tmS (DC.reg 10)}, exit {tmS (DE.reg 17)} {tmS (DE.reg 10)}"
    let CT ← runP QQ "Y" "H.afterRead (Term.const 0) 1" "CT" (H.afterRead (Term.const 0) 1)
    let F1 := headF Q CT orgs
    IO.println s!"def F1 : List (Nat × Term) := {Std.Format.pretty (repr F1) 100000000}\n"
    report s!"back: {CT.pc.toNat == H.pc.toNat}; rebase CT: {rebaseOk Q ro CT H F1} {envFitsX CT H F1 []} {rfFits CT H F1}"
    -- the sum, at s0 - 26
    let aS := (H.reg 8).addK (BitVec.ofInt 64 (-26))
    IO.println s!"def aS : Term := {tmS aS}\n"
    let rR := readSym P R1.vi R1.mem aS 1 R1.defs
    let rC := readSym Q CT.vi CT.mem aS 1 CT.defs
    report s!"sum byte: R1 {repr rR.1}; CT {repr rC.1} {repr (rC.2.drop CT.defs.length)}; CT defs {repr CT.defs}"
    IO.println s!"def dS : List Def := {Std.Format.pretty (repr rC.2) 100000000}\n"
    IO.println "/-! ### Facts about the loop, checked by the kernel -/\n"
    say "hr0" "rebaseOk P ro R1 H F0 = true"
    say "en0" "envFitsX R1 H F0 [] = true"
    say "rf0" "rfFits R1 H F0 = true"
    say "F0v" "F0.all (fun p => decide (4 ≤ p.1)) = true"
    say "hT" "isEcall Q H = true"
    say "hok" "fileReadOk Q H 1 = true"
    say "h12" "H.reg 12 = Term.const (BitVec.ofNat 64 1)"
    say "h17" "H.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read)"
    say "h10" "H.reg 10 = Term.const 3"
    say "hr0H" "retOk H 0 = true"
    say "hrD" "retOk H (BitVec.ofInt 64 (-21)) = true"
    say "hvl" "4 ≤ H.vi.length"
    say "aSw" "aS.wf 0 = true"
    say "aSv" "varsBelow aS 4 = true"
    say "rbR" "(readSym P R1.vi R1.mem aS 1 R1.defs).1 = some (Term.const 0)"
    say "zcT" "isEcall Q ZC = true"
    say "zc17" "ZC.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)"
    say "zc10" "ZC.reg 10 = Term.const 3"
    say "zcr" "retOk ZC 0 = true"
    say "zeT" "isEcall Q ZE = true"
    say "ze17" "ZE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)"
    say "ze10" "ZE.reg 10 = Term.ofRef (.atom 0)"
    say "zed0" "ZE.defs[0]? = some (.load 1 aS)"
    say "dcT" "isEcall Q DC = true"
    say "dc17" "DC.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)"
    say "dc10" "DC.reg 10 = Term.const 3"
    say "dcr" "retOk DC 0 = true"
    say "deT" "isEcall Q DE = true"
    say "de17" "DE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)"
    say "de10" "DE.reg 10 = Term.const 254"
    say "hr1" "rebaseOk Q ro CT H F1 = true"
    say "en1" "envFitsX CT H F1 [] = true"
    say "rf1" "rfFits CT H F1 = true"
    say "F1v" "F1.all (fun p => decide (4 ≤ p.1)) = true"
    say "cRd" "readSym Q CT.vi CT.mem aS 1 CT.defs = (some (Term.ofRef (.atom 2)), dS)"
    say "dS0" "dS[0]? = some (.inb (Term.const 0))"
    say "dS1" "dS[1]? = some (.load 1 aS)"
    say "dS2" "dS[2]? = some (.extract 0 8 ⟨0, [(.atom 1, 1), (.atom 0, 1)]⟩)"
  else
    -- the submission: first read
    let RZC ← runP PP "RZ" "R1.retK 0" "RZC" (R1.retK 0)
    let RZE ← runP PP "RZE" "RZC.retK 0" "RZE" (RZC.retK 0)
    report s!"eof: close {tmS (RZC.reg 17)} {tmS (RZC.reg 10)}, exit {tmS (RZE.reg 17)} {tmS (RZE.reg 10)}"
    let RDC ← runP PP "RD" "R1.retK (BitVec.ofInt 64 (-21))" "RDC" (R1.retK eisdir)
    let RDE ← runP PP "RDE" "RDC.retK 0" "RDE" (RDC.retK 0)
    report s!"dir: close {tmS (RDC.reg 17)} {tmS (RDC.reg 10)}, exit {tmS (RDE.reg 17)} {tmS (RDE.reg 10)}"
    let inner := 0x1134e
    let S1s := (runTo P (R1.afterRead (Term.const 0) 64) inner).2.1
    let buf := S1s.reg 2
    let offs : List (Org × Term × VarInfo) := [(.reg 11, buf, ⟨0, 63, 1⟩), (.reg 10, buf, ⟨1, 64, 1⟩)]
    let branch (Q : Prog) (H : SState) (res : Bool) (pc : Nat) : SState :=
      let X := (symRun Q 1000 H).2.1
      (runTo Q (addF X ⟨.bne, X.reg 11, X.reg 10, res⟩) pc).2.1
    let rdPc := R1.pc.toNat
    let heads (Q : Prog) : IO (SState × List (Nat × Org × Term) × SState × SState × SState ×
        List (Nat × Org × Term) × SState) := do
      let mut others : List SState := []
      let mut res := (S1s, [], S1s, S1s, S1s, [], S1s)
      for _ in [0:10] do
        let (IH, orgs) := mkHead P S1s others offs
        let CT := branch Q IH true inner
        let CTo := branch Q IH false rdPc
        let (OH, orgsO) := mkHead P CTo [] []
        let S2 := (runTo Q (OH.afterRead (Term.const 0) 64) inner).2.1
        res := (IH, orgs, CT, CTo, OH, orgsO, S2)
        let (IH', _) := mkHead P S1s [S2, CT] offs
        if IH' == IH then break
        others := [S2, CT]
      return res
    let (_, _, CT0, CTo0, _, _, S20) ← heads P
    let ro := roOf L [R1, S1s, CT0, CTo0, S20]
    let Q := P.restrict ro
    IO.println s!"def ro : List (Nat × Nat) := {ro}\n"
    IO.println "def Q : Prog := P.restrict ro\n"
    let QQ := ("Q", Q)
    let (IH, orgs, _, _, OH, orgsO, _) ← heads Q
    IO.println (lit "IH" IH)
    IO.println (lit "OH" OH)
    IO.println s!"def buf : Term := {tmS buf}\n"
    report s!"inner head vars {repr (orgs.map fun (v, o, _) => (v, o))}; outer {repr (orgsO.map fun (v, o, _) => (v, o))}"
    let vI := (orgs.find? (·.2.1 == .reg 11)).get!.1
    let S1 ← runP PP "Y" "R1.afterRead (Term.const 0) 64" "S1" (R1.afterRead (Term.const 0) 64)
      (some (stepsTo P (R1.afterRead (Term.const 0) 64) inner))
    let F1 := headF P S1 orgs
    IO.println s!"def F1 : List (Nat × Term) := {Std.Format.pretty (repr F1) 100000000}\n"
    report s!"into the inner loop: {rebaseOk P ro S1 IH F1} {envFitsX S1 IH F1 [vI]} {rfFits S1 IH F1}"
    let X ← runP QQ "X" "IH" "X" IH
    IO.println "def fT : Fact := ⟨.bne, X.reg 11, X.reg 10, true⟩\n"
    IO.println "def fF : Fact := ⟨.bne, X.reg 11, X.reg 10, false⟩\n"
    let fT : Fact := ⟨.bne, X.reg 11, X.reg 10, true⟩
    let CT ← runP QQ "XT" "addF X fT" "CT" (addF X fT) (some (stepsTo Q (addF X fT) inner))
    let F2 := headF Q CT orgs
    IO.println s!"def F2 : List (Nat × Term) := {Std.Format.pretty (repr F2) 100000000}\n"
    report s!"inner back: {rebaseOk Q ro CT IH F2} {envFitsX CT IH F2 [vI]} {rfFits CT IH F2}; X {tmS (X.reg 11)} {tmS (X.reg 10)} {tmS (X.reg 9)} defs {repr X.defs}"
    let CTo ← runP QQ "XF" "addF X { fT with res := false }" "CTo" (addF X { fT with res := false })
    let F4 := headF Q CTo orgsO
    IO.println s!"def F4 : List (Nat × Term) := {Std.Format.pretty (repr F4) 100000000}\n"
    report s!"inner exit: {CTo.pc.toNat == rdPc}; {rebaseOk Q ro CTo OH F4} {envFitsX CTo OH F4 []} {rfFits CTo OH F4}"
    let OZC ← runP QQ "OZ" "OH.retK 0" "OZC" (OH.retK 0)
    let OZE ← runP QQ "OZE" "OZC.retK 0" "OZE" (OZC.retK 0)
    report s!"outer eof: close {tmS (OZC.reg 17)} {tmS (OZC.reg 10)}, exit {tmS (OZE.reg 17)} {tmS (OZE.reg 10)} defs {repr OZE.defs}"
    let S2 ← runP QQ "W" "OH.afterRead (Term.const 0) 64" "S2" (OH.afterRead (Term.const 0) 64)
      (some (stepsTo Q (OH.afterRead (Term.const 0) 64) inner))
    let F3 := headF Q S2 orgs
    IO.println s!"def F3 : List (Nat × Term) := {Std.Format.pretty (repr F3) 100000000}\n"
    report s!"outer to inner: {rebaseOk Q ro S2 IH F3} {envFitsX S2 IH F3 [vI]} {rfFits S2 IH F3}"
    let k1 := (S1.mem.findIdx? (·.blk.isSome)).getD 0
    let k2 := (S2.mem.findIdx? (·.blk.isSome)).getD 0
    let blk (v : Nat) : Wr := ⟨buf, 0, Term.const 0, some (Term.ofRef (.var v), Term.const 0)⟩
    report s!"buffer: S1 {S1.mem[k1]? == some (blk 11)} {bufFree S1.vi S1.defs (S1.mem.take k1) buf} S2 {S2.mem[k2]? == some (blk 19)} {bufFree S2.vi S2.defs (S2.mem.take k2) buf} CT {bufFree CT.vi CT.defs CT.mem buf} X {X.reg 11 == buf.plus 1 15} {X.reg 10 == buf.plus 0 14} {X.defs[0]? == some (.load 1 (buf.plus 0 15))}"
    IO.println "/-! ### Facts about the loops, checked by the kernel -/\n"
    -- the first read
    say "r1T" "isEcall P R1 = true"
    say "r1ok" "fileReadOk P R1 64 = true"
    say "r112" "R1.reg 12 = Term.const (BitVec.ofNat 64 64)"
    say "r117" "R1.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read)"
    say "r110" "R1.reg 10 = Term.const 3"
    say "r111" "R1.reg 11 = buf"
    say "r1r0" "retOk R1 0 = true"
    say "r1rD" "retOk R1 (BitVec.ofInt 64 (-21)) = true"
    say "r1vl" "R1.vi.length = 11"
    say "rzcT" "isEcall P RZC = true"
    say "rzc17" "RZC.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)"
    say "rzc10" "RZC.reg 10 = Term.const 3"
    say "rzcr" "retOk RZC 0 = true"
    say "rzeT" "isEcall P RZE = true"
    say "rze17" "RZE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)"
    say "rze10" "RZE.reg 10 = Term.const 0"
    say "rdcT" "isEcall P RDC = true"
    say "rdc17" "RDC.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)"
    say "rdc10" "RDC.reg 10 = Term.const 3"
    say "rdcr" "retOk RDC 0 = true"
    say "rdeT" "isEcall P RDE = true"
    say "rde17" "RDE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)"
    say "rde10" "RDE.reg 10 = Term.const 254"
    -- into the inner loop, from the first read
    say "hr1" "rebaseOk P ro S1 IH F1 = true"
    say "en1" "envFitsX S1 IH F1 [15] = true"
    say "rf1" "rfFits S1 IH F1 = true"
    say "S1k" s!"S1.mem[{k1}]? = some ⟨buf, 0, Term.const 0, some (Term.ofRef (.var 11), Term.const 0)⟩"
    say "S1f" s!"bufFree S1.vi S1.defs (S1.mem.take {k1}) buf = true"
    say "F1v" "F1.all (fun p => decide (4 ≤ p.1)) = true"
    say "F1s" "lookupF F1 13 = some (Term.const 0)"
    say "F1n" "lookupF F1 14 = some (Term.ofRef (.var 11))"
    say "F1i" "lookupF F1 15 = some (Term.const 0)"
    -- the inner loop
    say "bufw" "buf.wf 0 = true"
    say "bufv" "varsBelow buf 4 = true"
    say "ivi15" "IH.vi[15]? = some ⟨0, 63, 1⟩"
    say "x11" "X.reg 11 = buf.plus 1 15"
    say "x10" "X.reg 10 = buf.plus 0 14"
    say "xd0" "X.defs[0]? = some (.load 1 (buf.plus 0 15))"
    say "wfT" "(addF X fT).wf = true"
    say "wfF" "(addF X fF).wf = true"
    say "hr2" "rebaseOk Q ro CT IH F2 = true"
    say "en2" "envFitsX CT IH F2 [15] = true"
    say "rf2" "rfFits CT IH F2 = true"
    say "CTf" "bufFree CT.vi CT.defs CT.mem buf = true"
    say "CTd0" "CT.defs[0]? = X.defs[0]?"
    say "F2v" "F2.all (fun p => decide (4 ≤ p.1)) = true"
    say "F2s" s!"lookupF F2 13 = some {tmS ((lookupF F2 13).getD (Term.const 0))}"
    say "F2n" "lookupF F2 14 = some (Term.ofRef (.var 14))"
    say "F2i" s!"lookupF F2 15 = some {tmS ((lookupF F2 15).getD (Term.const 0))}"
    -- out of the inner loop
    say "hr4" "rebaseOk Q ro CTo OH F4 = true"
    say "en4" "envFitsX CTo OH F4 [] = true"
    say "rf4" "rfFits CTo OH F4 = true"
    say "CTod0" "CTo.defs[0]? = X.defs[0]?"
    say "F4v" "F4.all (fun p => decide (4 ≤ p.1)) = true"
    say "F4s" s!"lookupF F4 18 = some {tmS ((lookupF F4 18).getD (Term.const 0))}"
    -- the outer head
    say "oT" "isEcall Q OH = true"
    say "ook" "fileReadOk Q OH 64 = true"
    say "o12" "OH.reg 12 = Term.const (BitVec.ofNat 64 64)"
    say "o17" "OH.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read)"
    say "o10" "OH.reg 10 = Term.const 3"
    say "o11" "OH.reg 11 = buf"
    say "or0" "retOk OH 0 = true"
    say "ohvl" "OH.vi.length = 19"
    say "ozcT" "isEcall Q OZC = true"
    say "ozc17" "OZC.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)"
    say "ozc10" "OZC.reg 10 = Term.const 3"
    say "ozcr" "retOk OZC 0 = true"
    say "ozeT" "isEcall Q OZE = true"
    say "oze17" "OZE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)"
    say "oze10" "OZE.reg 10 = Term.ofRef (.atom 0)"
    say "ozed0" "OZE.defs[0]? = some (.opImm .andi 0xff (Term.ofRef (.var 18)))"
    -- back into the inner loop
    say "hr3" "rebaseOk Q ro S2 IH F3 = true"
    say "en3" "envFitsX S2 IH F3 [15] = true"
    say "rf3" "rfFits S2 IH F3 = true"
    say "S2k" s!"S2.mem[{k2}]? = some ⟨buf, 0, Term.const 0, some (Term.ofRef (.var 19), Term.const 0)⟩"
    say "S2f" s!"bufFree S2.vi S2.defs (S2.mem.take {k2}) buf = true"
    say "F3v" "F3.all (fun p => decide (4 ≤ p.1)) = true"
    say "F3s" "lookupF F3 13 = some (Term.ofRef (.var 18))"
    say "F3n" "lookupF F3 14 = some (Term.ofRef (.var 19))"
    say "F3i" "lookupF F3 15 = some (Term.const 0)"

#eval emitAll cs csSize mode
