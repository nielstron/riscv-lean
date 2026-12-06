import RISCV.User.Env.SymExec.Step
import RISCV.User.Env.Elf

/-!
# Starting a symbolic run at a program's entry

`Prog.ofLayout cs n L` is what the executor knows of the executable `cs` (`n` bytes, layout `L`,
as in `Image.ofElfChunks`): the bytes of its segments and the regions, the stack included.

`entrySState L` is the symbolic state at the entry point. `initialStack` places everything
relative to the argument strings, so the variables are:

* `0`: `S`, the total length of the argument strings (with their null bytes);
* `1`: `argc`; `2`: `r`, the padding below the strings that aligns the random bytes;
* `3`: `p`, the padding (0 or 8) that aligns `sp`; `4`, `5`: the uid and gid.

With `n` auxiliary entries, the strings start at `strBase = stackTop - 16 - S` (`argv[0]` is
`strBase`), the random bytes at `strBase - 16 - r`, and `e = sp + 8 * argc` (where `envp` starts,
less 16) is `stackTop - 56 - 16 * n - S - r - p`, independent of `argc`. Addresses written this way
have tight ranges and their differences are constants, which the executor needs to tell accesses
apart. The stack pointer is `e - 8 * argc`, a multiple of 16.

The memory holds the words Linux puts on the stack as writes: `argc` at `sp`, `argv[0]` at
`sp + 8`, the null pointer ending `envp` at `e + 16`, and the auxiliary vector after it. The other
`argv` pointers and the strings themselves are not described.
-/

namespace RV64.User.Env.SymExec

open RV64.User LinuxAbi

def layoutByte (cs : List Nat) (n : Nat) (L : Elf.Layout) (a : Nat) : Option UInt8 :=
  match L.segs.find? (fun d => d.lo ≤ a && a < d.region.hi) with
  | some d => some (if a - d.lo < d.fileHi - d.fileLo then chunkByte cs n (d.fileLo + (a - d.lo)) else 0)
  | none => none

def stackRegion : Region := ⟨stackTop - stackSize, stackTop, true, true, false⟩

def Prog.ofLayout (cs : List Nat) (n : Nat) (L : Elf.Layout) : Prog :=
  { byte := layoutByte cs n L, regions := L.segs.map (·.region) ++ [stackRegion] }

def tm (k : Int) (ts : List (Ref × Int)) : Term :=
  ⟨BitVec.ofInt 64 k, ts.map fun (r, c) => (r, BitVec.ofInt 64 c)⟩

/-- the number of auxiliary entries -/
def nAux (L : Elf.Layout) : Nat := if L.phnum = 0 then 10 else 13

/-- `e + k` -/
def eTerm (L : Elf.Layout) (k : Int) : Term :=
  tm (stackTop - 56 - 16 * nAux L + k) [(.var 0, -1), (.var 2, -1), (.var 3, -1)]

def strBaseTerm : Term := tm (stackTop - 16) [(.var 0, -1)]

def rndTerm : Term := tm (stackTop - 32) [(.var 0, -1), (.var 2, -1)]

/-- the stack pointer, `e - 8 * argc` -/
def spTerm (L : Elf.Layout) : Term :=
  tm (stackTop - 56 - 16 * nAux L) [(.var 0, -1), (.var 1, -8), (.var 2, -1), (.var 3, -1)]

/-- the auxiliary vector of `initialStack`, with the variables for the uid, gid and `AT_RANDOM` -/
def entryAuxv (L : Elf.Layout) : List (Term × Term) :=
  let c (v : Nat) := Term.const (BitVec.ofNat 64 v)
  let phdrAux := if L.phnum = 0 then [] else
    [(c AT_PHDR, c L.phdr), (c AT_PHENT, c L.phent), (c AT_PHNUM, c L.phnum)]
  phdrAux ++ [(c AT_PAGESZ, c pageSize), (c AT_ENTRY, c L.entry),
    (c AT_UID, Term.ofRef (.var 4)), (c AT_EUID, Term.ofRef (.var 4)),
    (c AT_GID, Term.ofRef (.var 5)), (c AT_EGID, Term.ofRef (.var 5)),
    (c AT_SECURE, c 0), (c AT_RANDOM, rndTerm), (c AT_HWCAP, c hwcap), (c AT_NULL, c 0)]

def entryMem (L : Elf.Layout) : List Wr :=
  let auxv := (entryAuxv L).zipIdx.flatMap fun ((k, v), i) =>
    [⟨eTerm L (24 + 16 * i), 8, k, none⟩, ⟨eTerm L (32 + 16 * i), 8, v, none⟩]
  [⟨spTerm L, 8, Term.ofRef (.var 1), none⟩, ⟨(spTerm L).addK 8, 8, strBaseTerm, none⟩,
   ⟨eTerm L 16, 8, Term.const 0, none⟩] ++ auxv

/-- The ranges of the variables (`WorldInput.Valid` bounds `S` and `argc`). -/
def entryVi : List VarInfo :=
  [⟨1, 2 ^ 21, 1⟩, ⟨1, 2 ^ 18, 1⟩, ⟨0, 15, 1⟩, ⟨0, 8, 1⟩, ⟨0, 2 ^ 64 - 1, 1⟩, ⟨0, 2 ^ 64 - 1, 1⟩]

def entrySState (L : Elf.Layout) : SState :=
  { pc := BitVec.ofNat 64 L.entry,
    regs := (List.range 32).map fun r => if r = 2 then spTerm L else Term.const 0,
    defs := [], mem := entryMem L, vi := entryVi, al := [spTerm L] }

end RV64.User.Env.SymExec
