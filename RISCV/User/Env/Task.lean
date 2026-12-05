import RISCV.User.Env.Elf
import RISCV.User.Env.Lemmas
import RISCV.User.Env.Choice
import RISCV.User.Env.Files
import RISCV.User.Env.Readdir
import RISCV.User.Env.Paths
import RISCV.User.Env.Example

/-!
# Whole-program tasks

What a whole-program proof obligation is stated with, and the library a proof of it may use (the
imports above). The benchmark writes the two programs into the obligation either as executables,
in hex (`Image.ofElfHex`), or as machine code loaded at `0x10000` (`Example.image`), and states
`Obligation baseline submission` (`Run.lean`).

`Obligation.refl`: a program may always replace itself, so submitting the baseline is always a
valid answer.
-/

namespace RV64.User.Env

def hexValue (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

/-- the bytes a string of hex digit pairs spells -/
def bytesOfHex (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (hexValue cs[2 * i]! * 16 + hexValue cs[2 * i + 1]!).toUInt8
  return out

/-- The image of the executable given in hex. The benchmark loads every executable with
`Image.ofElf` before stating an obligation about it, so the fallback (no segments) is never the
image of a task's program. -/
def Image.ofElfHex (s : String) : Image :=
  match Image.ofElf (bytesOfHex s) with
  | .ok img => img
  | .error _ => { segments := [], entry := 0 }

theorem Obligation.refl (B : Image) : Obligation B B :=
  fun _ _ h => ⟨h, fun _ ho => ho⟩

end RV64.User.Env
