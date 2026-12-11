import RISCV.User.Env.Task

/-!
# What both programs do

They read one byte `n` of standard input (`n = 0` if there is none), write `n` stars and a
newline to standard output, and exit with status 0.
-/

namespace Benchmark.Task0006

/-- the output: `n` stars and a newline, `n` the first byte of standard input (0 if there is
none) -/
def starsOut : RV64.User.Env.ByteSeq → RV64.User.Env.ByteSeq
  | [] => [10]
  | b :: _ => List.replicate b.toNat 42 ++ [10]

/-- the exit status: 0 -/
def status0 : RV64.User.Env.ByteSeq → UInt8 := fun _ => 0

end Benchmark.Task0006
