/-! Body of the run generator of task0009 (not part of any proof). `make_proof.py` puts it after an
executable's chunks (`cs`, `csSize`), `def mode` (0: the baseline, 1: the submission), the
imports and `genlib.lean`, and runs it. It prints, in Lean, the symbolic states the proofs name
and the runs between them, cut into segments of 100 steps that the kernel checks on their own
(`symRun … = … := by decide +kernel`), and the facts about them the proofs use (`say`), each
checked by the kernel too.

The states, for both programs:

* `pathA`, `pathB`, `pathC`: musl's start-up to `set_tid_address` (`bLast`) and on to the
  `openat` of `in` (`OP`);
* `E1`: that `openat` failed (`a0` in `[-4095, -1]`), to `exit_group(1)` (`EE1`);
* `K1`: it returned 3, to the `openat` of `out` (`OQ`);
* `E2`: that one failed, to `close(3)` (`EC2`), and `E2b` on to `exit_group(2)` (`EE2`);
* `K2`: it returned 4, to the first `read(3, …)` (`R1`), which restarts (`Rel.rebase`, `F0`) as
  the loop head `H`, at the `read`;
* from `H`: `Z`: the read returned 0, to `close(3)` (`ZC`), `close(4)` (`ZD`), `unlink("in")`
  (`ZU`), then `ZU0`: `unlink` returned 0, to `exit_group(0)` (`ZE0`), `ZU1`: it failed, to
  `exit_group(5)` (`ZE5`);
* `D`: the read failed with `EISDIR`, to `close(3)` (`DC`), `close(4)` (`DD`), `exit_group(4)`
  (`DE`);
* `Y`: the read returned `n ≥ 1` bytes, to `write(4, buf, n)` (`W`), and `YW`: the write returned
  `n`, back to the `read` (`CT`), which restarts as `H` (`F1`).
-/

def errLo : Nat := 2 ^ 64 - 4095
def errHi : Nat := 2 ^ 64 - 1
def eisdir : BitVec 64 := BitVec.ofInt 64 (-21)

/-- the count of the `read` -/
def cnt : Nat := if mode == 0 then 1 else 64

/-- the state after a call that returned the value of `t` -/
def RV64.User.Env.SymExec.SState.retT (ss : SState) (t : Term) : SState :=
  match natRange ss.vi ss.defs t with
  | some (lo, hi) => (ss.afterCallIn lo hi).substV [(ss.vi.length, t)]
  | none => ss.afterCallIn 0 0

/-- the bytes `write` takes are those of the read block: the entries above it are disjoint -/
def bufOk (vi : List VarInfo) (defs : List Def) (a : Term) (hi : Nat) (len : Term) : List Wr → Bool
  | [] => false
  | w :: ws => match w.blk with
    | none => relOf vi defs a hi w.addr w.n == .disjoint && bufOk vi defs a hi len ws
    | some (l, off) => w.addr == a && l == len && off == Term.const 0

def bufOkW (W : SState) : Bool :=
  match W.mem.find? (·.blk.isSome) with
  | some ⟨_, _, _, some (l, _)⟩ => bufOk W.vi W.defs (W.reg 11) cnt l W.mem
  | _ => false

def emitAll (cs : List Nat) (n : Nat) : IO Unit := do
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
  report s!"open in: {summ OP} ecall {isEcall P OP}"
  -- open in failed: two branches on the error, then exit 1
  let errPath (pfx start : String) (X0 : SState) (last : String) : IO SState := do
    let X1 ← runP PP s!"{pfx}a" start s!"{pfx}X1" X0
    let f1 : Fact := ⟨.blt, X1.reg 15, Term.const 0, true⟩
    let X2 ← runP PP s!"{pfx}b" s!"addF {pfx}X1 ⟨.blt, {pfx}X1.reg 15, Term.const 0, true⟩" s!"{pfx}X2" (addF X1 f1)
    let f2 : Fact := ⟨.bltu, X2.reg 15, X2.reg 10, true⟩
    runP PP s!"{pfx}c" s!"addF {pfx}X2 ⟨.bltu, {pfx}X2.reg 15, {pfx}X2.reg 10, true⟩" last (addF X2 f2)
  let EE1 ← errPath "E1" "OP.afterCallIn errLo errHi" (OP.afterCallIn errLo errHi) "EE1"
  report s!"open in failed: {summ EE1} ecall {isEcall P EE1}"
  -- open in returned 3
  let OQ ← runP PP "K1" "OP.retK 3" "OQ" (OP.retK 3)
  report s!"open out: {summ OQ} ecall {isEcall P OQ}"
  let EC2 ← errPath "E2" "OQ.afterCallIn errLo errHi" (OQ.afterCallIn errLo errHi) "EC2"
  report s!"open out failed: {summ EC2} ecall {isEcall P EC2}"
  let EE2 ← runP PP "E2d" "EC2.retK 0" "EE2" (EC2.retK 0)
  report s!"exit 2: {summ EE2} ecall {isEcall P EE2}"
  let R1 ← runP PP "K2" "OQ.retK 4" "R1" (OQ.retK 4)
  report s!"first read: {summ R1} ecall {isEcall P R1}"
  -- the loop head, restarted from R1 and from one iteration later
  let iter (Q : Prog) (H : SState) : SState × SState :=
    let W := (symRun Q 100000 (H.afterRead (Term.const 0) cnt)).2.1
    (W, (symRun Q 100000 (W.retT (W.reg 12))).2.1)
  let back (Q : Prog) (H : SState) : List SState := [(iter Q H).2]
  let (H0, _) := fixHead P R1 [] (back P)
  let it0 := iter P H0
  let ro := roOf L [R1, it0.1, it0.2]
  let Q := P.restrict ro
  let (H, orgs) := fixHead P R1 [] (back Q)
  IO.println s!"def ro : List (Nat × Nat) := {ro}\n"
  IO.println "def Q : Prog := P.restrict ro\n"
  IO.println (lit "H" H)
  let F0 := headF P R1 orgs
  IO.println s!"def F0 : List (Nat × Term) := {Std.Format.pretty (repr F0) 100000000}\n"
  report s!"head vars {orgs.map (·.1)}; rebase R1: {rebaseOk P ro R1 H F0} {envFitsX R1 H F0 []} {rfFits R1 H F0}"
  report s!"H: {summ H}"
  let QQ := ("Q", Q)
  let W ← runP QQ "Y" s!"H.afterRead (Term.const 0) {cnt}" "W" (H.afterRead (Term.const 0) cnt)
  report s!"write: {summ W} ecall {isEcall Q W}; buf {bufOkW W}"
  let woff := match W.mem.find? (·.blk.isSome) with
    | some ⟨_, _, _, some (_, o)⟩ => tmS o
    | _ => "Term.const 0"
  let CT ← runP QQ "YW" "W.retT (W.reg 12)" "CT" (W.retT (W.reg 12))
  let F1 := headF Q CT orgs
  IO.println s!"def F1 : List (Nat × Term) := {Std.Format.pretty (repr F1) 100000000}\n"
  report s!"back: {CT.pc.toNat == H.pc.toNat}; rebase CT: {rebaseOk Q ro CT H F1} {envFitsX CT H F1 []} {rfFits CT H F1} {rebaseWhy Q ro CT H F1}"
  let ZC ← runP QQ "Z" "H.retK 0" "ZC" (H.retK 0)
  let ZD ← runP QQ "Z2" "ZC.retK 0" "ZD" (ZC.retK 0)
  let ZU ← runP QQ "Z3" "ZD.retK 0" "ZU" (ZD.retK 0)
  let ZE0 ← runP QQ "ZU0" "ZU.retK 0" "ZE0" (ZU.retK 0)
  let ZE5 ← runP QQ "ZU1" "ZU.afterCallIn errLo errHi" "ZE5" (ZU.afterCallIn errLo errHi)
  report s!"eof: {summ ZC} / {summ ZD} / {summ ZU} / {summ ZE0} / {summ ZE5}"
  let DC ← runP QQ "D" "H.retK (BitVec.ofInt 64 (-21))" "DC" (H.retK eisdir)
  let DD ← runP QQ "D2" "DC.retK 0" "DD" (DC.retK 0)
  let DE ← runP QQ "D3" "DD.retK 0" "DE" (DD.retK 0)
  report s!"dir: {summ DC} / {summ DD} / {summ DE}"
  -- the facts, checked by the kernel, and the record of them
  let dk := "(by decide +kernel)"
  let ecallOf (Pn X : String) := s!"symStep_of_isEcall (P := {Pn}) (ss := {X}) ({dk})"
  let pathF (Pn X a str : String) :=
    s!"⟨{ecallOf Pn X}, {dk}, {dk}, {dk}, {dk}, ({dk} : strOk {Pn} {X} {a} {str} = true)⟩"
  let exitF (Pn X : String) (k : Nat) :=
    s!"(⟨{dk}, {dk}, {dk}, {dk}⟩ : ExitAt {Pn} {X} {k})"
  let closeF (Pn X : String) (fd : Nat) :=
    s!"(⟨{dk}, {dk}, {dk}, {dk}⟩ : CloseAt {Pn} {X} {fd})"
  let errF (pfx V X0 Xe : String) :=
    s!"def err{pfx} : ErrPath P ({V}) ({X0}) {Xe} where
  X1 := {pfx}X1
  p1 := path{pfx}a
  r15 := {dk}
  d1 := {dk}
  dw := {dk}
  w1 := {dk}
  X2 := {pfx}X2
  p2 := path{pfx}b
  r15' := {dk}
  r10' := {dk}
  d2 := {dk}
  w2 := {dk}
  p3 := path{pfx}c
"
  IO.println (errF "E1" "OP.vi.length" "OP.afterCallIn errLo errHi" "EE1")
  IO.println (errF "E2" "OQ.vi.length" "OQ.afterCallIn errLo errHi" "EC2")
  IO.println s!"def facts : Facts cs csSize {cnt} where
  L := L
  hlay := hL ▸ layout_eq ({dk})
  hseg := {dk}
  hwf0 := {dk}
  aLast := aLast
  pA := pathA
  ssH := ssH
  u7 := aLast.reg 15
  u8 := ((dedup aLast.mem).head?.map (·.val)).getD (Term.const 0)
  hreset := {dk}
  hloop := {dk}
  hvi := {dk}
  hrf := {dk}
  B0 := B0
  hE := hE
  bLast := bLast
  pB := pathB
  tT := {dk}
  t17 := {dk}
  tav := {dk}
  twf := {dk}
  OP := OP
  pC := pathC
  oIn := {pathF "P" "OP" "0x10204" "inPath"}
  o12 := {dk}
  oav := {dk}
  owf1 := {dk}
  owfE := {dk}
  EE1 := EE1
  e1 := errE1
  ee1 := {exitF "P" "EE1" 1}
  oK := {dk}
  OQ := OQ
  pK1 := pathK1
  qOut := {pathF "P" "OQ" "0x10200" "outPath"}
  q12 := {dk}
  q13 := {dk}
  qav := {dk}
  qwf1 := {dk}
  qwfE := {dk}
  EC2 := EC2
  e2 := errE2
  ec2 := {closeF "P" "EC2" 3}
  EE2 := EE2
  pE2 := pathE2d
  ee2 := {exitF "P" "EE2" 2}
  qK := {dk}
  R1 := R1
  pK2 := pathK2
  ro := ro
  H := H
  F0 := F0
  rb0 := {dk}
  en0 := {dk}
  rf0 := {dk}
  hT := {dk}
  hok := {dk}
  h12 := {dk}
  hcnt := {dk}
  hr0 := {dk}
  hrD := {dk}
  W := W
  pY := pathY
  wT := {dk}
  wok := {dk}
  wrt := {dk}
  woff := {woff}
  wbl := {dk}
  CT := CT
  pYW := pathYW
  F1 := F1
  rb1 := {dk}
  en1 := {dk}
  rf1 := {dk}
  ZC := ZC
  pZ := pathZ
  zc := {closeF "Q" "ZC" 3}
  ZD := ZD
  pZ2 := pathZ2
  zd := {closeF "Q" "ZD" 4}
  ZU := ZU
  pZ3 := pathZ3
  zu := {pathF "Q" "ZU" "0x10204" "inPath"}
  zu12 := {dk}
  zuK := {dk}
  ZE0 := ZE0
  pZU0 := pathZU0
  ze0 := {exitF "Q" "ZE0" 0}
  zav := {dk}
  zwf1 := {dk}
  zwfE := {dk}
  ZE5 := ZE5
  pZU1 := pathZU1
  ze5 := {exitF "Q" "ZE5" 5}
  DC := DC
  pD := pathD
  dc := {closeF "Q" "DC" 3}
  DD := DD
  pD2 := pathD2
  dd := {closeF "Q" "DD" 4}
  DE := DE
  pD3 := pathD3
  de := {exitF "Q" "DE" 4}
"
  IO.println s!"theorem runs (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    ∃ k, Observe (runImage (Image.ofElfChunks cs csSize) wi c k) =
      some (moveSpec (os0 wi) (c.next 17) (c.next 18) (c.next (qOf {cnt} (os0 wi) (c.next 17) (c.next 18)))) :=
  SymExec.runs facts wi hv c
"

#eval emitAll cs csSize
