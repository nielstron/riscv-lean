def loopHead (ss0 : SState) : SState :=
  { ss0 with
    regs := (ss0.regs.set 11 (strJ.addK 1)).set 15 (Term.ofRef (.var 7)),
    mem := ⟨ss0.reg 13, 8, Term.ofRef (.var 8), none⟩ :: (dedup ss0.mem).tail,
    vi := argvVi,
    rf := [(strJ, stackTop - 2 ^ 22, stackTop - 1)] }

def mkN (OPY : SState) : SState :=
  match OPY.mem with
  | b :: rest =>
    let w : Wr := ⟨b.addr, 1, Term.ofRef (.var inBase), none⟩
    let m : List Wr := w :: rest
    let fs : List Fact := OPY.facts.tail
    let vi : List VarInfo := OPY.vi.set 10 ⟨0, 1, 1⟩
    { OPY with mem := m, facts := fs, vi := vi }
  | [] => OPY

def explore : IO Unit := do
  let L := layoutOf cs csSize
  let P := Prog.ofLayout cs csSize L
  let e := entrySState L
  let r := symRun P 1000000 e
  let aS := (symRun P (r.1 - 1) e).2.1
  let ssH := loopHead aS
  let E := lpE P ssH
  let rb := symRun P 1000000 E
  let rc := symRun P 1000000 rb.2.1.afterCall
  let RD := rc.2.1
  let rz := symRun P 1000000 (RD.afterCallIn 0 0)
  let ry := symRun P 1000000 (RD.afterRead (Term.const 0) 1)
  let OPZ := rz.2.1
  let OPY := ry.2.1
  IO.println s!"Ymem = blk :: Zmem: {OPY.mem.tail == OPZ.mem}, facts {OPY.facts.tail == OPZ.facts}, regs {OPY.regs == OPZ.regs} defs {OPY.defs == OPZ.defs} pc {OPY.pc == OPZ.pc} al {OPY.al == OPZ.al} rf {OPY.rf == OPZ.rf}"
  IO.println s!"head {(OPY.mem.head?.map pw)}"
  let N := mkN OPY
  IO.println s!"N wf {N.wf}"
  let ro := symRun P 1000000 (N.afterCallIn 3 3)
  IO.println s!"OK steps {ro.1} {ro.2.2}"
  pss "OK" ro.2.1
  let rf := symRun P 1000000 (N.afterCallIn (2^64-4095) (2^64-1))
  IO.println s!"FAIL steps {rf.1} {rf.2.2}"
  pss "FAIL" rf.2.1

#eval explore
