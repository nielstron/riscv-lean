/-! Body of the run generator of task0010 (not part of any proof); `make_proof.py` puts it after
the chunks, the shared generator libraries and `def strlenAddr`. -/

def L : Elf.Layout := layoutOf cs csSize
def P0 : Prog := Prog.ofLayout cs csSize L
/-- the ranges fresh starts keep known: every segment but the last (code, constants, relro) -/
def ro0 : List (Nat × Nat) := (L.segs.map fun s => (s.region.lo, s.region.hi)).dropLast

def main0 : IO Unit := do
  IO.println s!"def L : Elf.Layout :=\n  {Std.Format.pretty (repr L) 100000000}\n"
  IO.println "def P : Prog := Prog.ofLayout cs csSize L\n"
  IO.println s!"def ro : List (Nat × Nat) := {repr ro0}\n"
  IO.println "def PR : Prog := P.restrict ro\n"
  let PP := ("PR", P0.restrict ro0)
  emitStrlen PP ro0 "ro" strlenAddr (stackTop - stackSize) stackTop "slStack"

#eval main0
