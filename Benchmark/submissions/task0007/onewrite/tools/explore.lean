open RV64.User RV64.User.Env RV64.User.Env.SymExec

def loopHead (ss0 : SState) : SState :=
  { ss0 with
    regs := (ss0.regs.set 11 (strJ.addK 1)).set 15 (Term.ofRef (.var 7)),
    mem := ⟨ss0.reg 13, 8, Term.ofRef (.var 8), none⟩ :: (dedup ss0.mem).tail,
    vi := argvVi,
    rf := [(strJ, stackTop - 2 ^ 22, stackTop - 1)] }

def show1 (tag : String) (r : Nat × SState × Option String) : IO Unit := do
  let ss := r.2.1
  IO.println s!"{tag}: steps {r.1} stop {r.2.2} pc {ss.pc.toNat} a7 {repr (ss.reg 17)} a0 {repr (ss.reg 10)} a1 {repr (ss.reg 11)} a2 {repr (ss.reg 12)} a3 {repr (ss.reg 13)}"

def explore : IO Unit := do
  let L := layoutOf cs csSize
  let P := Prog.ofLayout cs csSize L
  let e := entrySState L
  let r := symRun P 1000000 e
  let aS := (symRun P (r.1 - 1) e).2.1
  let ssH := loopHead aS
  IO.println s!"argv loop ok {argvLoopOk P ssH}"
  let E := lpE P ssH
  let rb := symRun P 1000000 E
  show1 "B" rb
  let rc := symRun P 1000000 rb.2.1.afterCall
  show1 "C" rc
  let RD := rc.2.1
  IO.println s!"readOk {readOk P RD (Term.const 0) 1}"
  let rz := symRun P 1000000 (RD.afterCallIn 0 0)
  show1 "Z" rz
  let ry := symRun P 1000000 (RD.afterRead (Term.const 0) 1)
  show1 "Y" ry
  let OP := ry.2.1
  let rf := symRun P 1000000 (OP.afterCallIn (2^64-4095) (2^64-1))
  show1 "Fail" rf
  let rf2 := symRun P 1000000 rf.2.1.afterCall
  show1 "Fail2" rf2
  let ro := symRun P 1000000 (OP.afterCallIn 3 3)
  show1 "Ok" ro
  let W := ro.2.1
  let rw := symRun P 1000000 (W.setReg 10 (W.reg 12) |> fun x => { x with pc := x.pc + 4 })
  show1 "W1" rw
  let rw2 := symRun P 1000000 (rw.2.1.setReg 10 (rw.2.1.reg 12) |> fun x => { x with pc := x.pc + 4 })
  show1 "W2" rw2
  let rw3 := symRun P 1000000 (rw2.2.1.setReg 10 (Term.const 0) |> fun x => { x with pc := x.pc + 4 })
  show1 "W3" rw3

#eval explore
