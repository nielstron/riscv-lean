/-! Body of the proof-file generator (not part of any proof). `prove_exit0.py` puts it after the
executable's chunks (`cs`, `csSize`) and an `import RISCV.User.Env.SymExec.Exit`, and runs it: it runs
the symbolic executor and prints the literal states at segment boundaries and the theorems that
check each segment. -/
open RV64.User RV64.User.Env RV64.User.Env.SymExec

def lit (name : String) (ss : SState) : String :=
  s!"def {name} : SState :=\n  {Std.Format.pretty (repr ss) 100000000}\n"

/-- segments of `K` steps from `ss` until the executor stops (or `total` steps); returns the
emitted text, the last state and why it stopped -/
partial def segs (P : Prog) (pfx : String) (K : Nat) (ss : SState) (i : Nat) (total : Option Nat)
    (out : String) : String × String × Option String :=
  let k := match total with | some t => min K t | none => K
  let r := symRun P k ss
  let cur := s!"{pfx}{i}"
  let nxt := s!"{pfx}{i+1}"
  let out := out ++ lit nxt r.2.1
  let stop := r.2.2
  let rhs := match stop with | none => "none" | some w => s!"some {repr w}"
  let out := out ++ s!"theorem {pfx}_ok{i} : symRun P {k} {cur} = ({r.1}, {nxt}, {rhs}) := by decide +kernel\n\n"
  let rest := total.map (· - r.1)
  if stop.isSome || r.1 < k || rest == some 0 then (out, nxt, stop)
  else segs P pfx K r.2.1 (i+1) rest out

def loopHead (ss0 : SState) : SState :=
  { ss0 with
    regs := (ss0.regs.set 11 (strJ.addK 1)).set 15 (Term.ofRef (.var 7)),
    mem := ⟨ss0.reg 13, 8, Term.ofRef (.var 8), none⟩ :: (dedup ss0.mem).tail,
    vi := argvVi,
    rf := [(strJ, stackTop - 2 ^ 22, stackTop - 1)] }

def emit (cs : List Nat) (n : Nat) (K : Nat) : IO Unit := do
  let L := layoutOf cs n
  let P := Prog.ofLayout cs n L
  IO.println s!"def L : Elf.Layout :=\n  {Std.Format.pretty (repr L) 100000000}\n"
  IO.println "def P : Prog := Prog.ofLayout cs csSize L\n"
  IO.println "theorem hL : layoutOf cs csSize = L := by decide +kernel\n"
  let e := entrySState L
  let r := symRun P 1000000 e
  IO.eprintln s!"first stop after {r.1} steps at {r.2.1.pc.toNat}: {r.2.2}"
  let (o1, last1, _) := segs P "a" K e 0 (some (r.1 - 1)) (lit "a0" e)
  IO.println "-- from the entry to the program-name loop"
  IO.println o1
  IO.println s!"def ssH : SState := loopHead {last1}\n"
  let ssH := loopHead (symRun P (r.1 - 1) e).2.1
  IO.eprintln s!"loop ok: {argvLoopOk P ssH}"
  let E := lpE P ssH
  IO.println (lit "b0" E)
  IO.println "theorem hE : lpE P ssH = b0 := by decide +kernel\n"
  let (o2, last2, why2) := segs P "b" K E 0 none ""
  IO.eprintln s!"to the first call: {why2}"
  IO.println "-- from the loop to set_tid_address"
  IO.println o2
  let T := (symRun P 1000000 E).2.1
  IO.eprintln s!"call: {repr (T.reg 17)} ecall {isEcall P T}"
  IO.println s!"def c0 : SState := {last2}.afterCall\n"
  let C := T.afterCall
  let (o3, last3, why3) := segs P "c" K C 0 none ""
  IO.eprintln s!"to the second call: {why3}"
  IO.println "-- from set_tid_address to exit_group"
  IO.println o3
  let X := (symRun P 1000000 C).2.1
  IO.eprintln s!"exit: {repr (X.reg 17)} {repr (X.reg 10)} ecall {isEcall P X}"
  IO.println s!"-- LAST {last1} {last2} {last3}"


#eval emit cs csSize SEGMENT
