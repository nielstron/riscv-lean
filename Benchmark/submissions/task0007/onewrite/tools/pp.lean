open RV64.User RV64.User.Env RV64.User.Env.SymExec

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

def pss (tag : String) (ss : SState) : IO Unit := do
  IO.println s!"== {tag}: pc {ss.pc.toNat}"
  IO.println s!"  regs: {(List.range 32).filterMap fun r => let t := ss.reg (BitVec.ofNat 5 r); if r == 0 then none else some s!"x{r}={pt t}"}"
  IO.println s!"  defs: {(ss.defs.zipIdx.map fun (d, j) => s!"a{j}={pd d}")}"
  IO.println s!"  vi: {ss.vi.zipIdx.map fun (v, i) => s!"v{i}∈[{hx (BitVec.ofNat 64 v.lo)},{hx (BitVec.ofNat 64 v.hi)}]%{v.al}"}"
  IO.println s!"  facts: {ss.facts.map fun f => s!"{repr f.op} ({pt f.a}) ({pt f.b}) = {f.res}"}"
  IO.println s!"  rf: {ss.rf.map fun (t, lo, hi) => s!"{pt t}∈[{lo},{hi}]"}"
  IO.println s!"  mem:"
  for w in dedup ss.mem do IO.println s!"    {pw w}"
