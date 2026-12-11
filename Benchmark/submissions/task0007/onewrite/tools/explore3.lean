def loopHead (ss0 : SState) : SState :=
  { ss0 with
    regs := (ss0.regs.set 11 (strJ.addK 1)).set 15 (Term.ofRef (.var 7)),
    mem := ⟨ss0.reg 13, 8, Term.ofRef (.var 8), none⟩ :: (dedup ss0.mem).tail,
    vi := argvVi,
    rf := [(strJ, stackTop - 2 ^ 22, stackTop - 1)] }

def mkN (OPY : SState) : SState :=
  let w : Wr := ⟨((OPY.mem.find? (·.blk.isSome)).map (·.addr)).getD (Term.const 0), 1, Term.ofRef (.var inBase), none⟩
  let m : List Wr := w :: OPY.mem
  let vi : List VarInfo := OPY.vi.set 10 ⟨0, 1, 1⟩
  { OPY with mem := m, vi := vi }

/-- run, adding facts at undecided branches by the oracle -/
partial def runF (P : Prog) (orc : Env) (ss : SState) (acc : List (Nat × Fact)) (total : Nat) :
    List (Nat × Fact) × SState × Option String × Nat :=
  let r := symRun P 100000 ss
  let ss' := r.2.1
  let tot := total + r.1
  match r.2.2 with
  | some why =>
    if why.startsWith s!"at {ss'.pc.toNat}: branch" then
      match fetchSym P ss' with
      | some (.branch op rs1 rs2 _, _) =>
        let Γ := ss'.Γ orc
        let a := ss'.reg rs1
        let b := ss'.reg rs2
        let f : Fact := ⟨op, a, b, evalBranch op (a.eval Γ) (b.eval Γ)⟩
        runF P orc (addF ss' f) (acc ++ [(tot, f)]) tot
      | _ => (acc, ss', some why, tot)
    else (acc, ss', some why, tot)
  | none => (acc, ss', none, tot)

def pf (f : Fact) : String := s!"{repr f.op} ({pt f.a}) ({pt f.b}) = {f.res}"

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
  let ry := symRun P 1000000 (RD.afterRead (Term.const 0) 1)
  let OPY := ry.2.1
  IO.println s!"n addr {((OPY.mem.find? (·.blk.isSome)).map (fun w => pt w.addr))} idx {OPY.mem.findIdx? (·.blk.isSome)} len {OPY.mem.length}"
  let rz := symRun P 1000000 (RD.afterCallIn 0 0)
  let OPZ := rz.2.1
  let nA := ((OPY.mem.find? (·.blk.isSome)).map (·.addr)).getD (Term.const 0)
  let ry := readSym P OPY.vi OPY.mem nA 1 OPY.defs
  IO.println s!"readSym Y: {ry.1.map pt} defs {ry.2.drop OPY.defs.length |>.map pd}"
  let rz' := readSym P OPZ.vi OPZ.mem nA 1 OPZ.defs
  IO.println s!"readSym Z: {rz'.1.map pt} defs {rz'.2.drop OPZ.defs.length |>.map pd}"
  IO.println s!"m2 {OPY.mem == OPZ.mem.take 9 ++ (⟨nA, 0, Term.const 0, some (Term.ofRef (.var 10), Term.const 0)⟩ : Wr) :: OPZ.mem.drop 9}"
  IO.println s!"m3 {OPY.facts == (⟨.bltu, Term.const 1, Term.ofRef (.var 10), false⟩ : Fact) :: OPZ.facts}"
  IO.println s!"Zvi10 {repr OPZ.vi[10]?} Yvi10 {repr OPY.vi[10]?} len {OPZ.vi.length}"
  IO.println s!"avoids {OPZ.avoids [(inBase, Term.const 0)]}"
  let N := mkN OPY
  IO.println s!"N wf {N.wf}"
  let orcF : Env := ⟨fun i => if i == 11 then (0 - 2 : BitVec 64) else if i == inBase then 5 else 1, fun _ => 0⟩
  let (fs, ss, why, tot) := runF P orcF (N.afterCallIn (2^64-4095) (2^64-1)) [] 0
  IO.println s!"FAIL: {tot} steps, stop {why}, facts:"
  for (k, f) in fs do IO.println s!"  @{k}: {pf f}"
  IO.println s!"Ndefs {N.defs.length} new defs {(ss.defs.drop N.defs.length).map pd} raw {repr (ss.defs.drop N.defs.length |>.take 1)}"
  let orcO : Env := ⟨fun i => if i == 11 then 3 else if i == inBase then 5 else 1, fun _ => 0⟩
  let (fs, ss, why, tot) := runF P orcO (N.afterCallIn 3 3) [] 0
  IO.println s!"OK: {tot} steps, stop {why}, facts:"
  for (k, f) in fs do IO.println s!"  @{k}: {pf f}"
  pss "OKEND" ss

#eval explore

