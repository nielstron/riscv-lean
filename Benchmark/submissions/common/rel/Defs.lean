import RelRegions

/-!
# Two programs that differ in one byte of an execute-only page

The relational proof compares the runs of two executables `B` and `B'` whose images are the same
bytes at the same addresses except one byte, `d`, which lies in a page (`pg`) that both map
execute-only. A run's configuration (`Cfg`) is what `runIO` carries: machine state, world, position
in the choice stream and memory table.

**The relation.** `runImage` starts both runs with the memory table `{ base := <entry memory>, … }`.
Every later change to the table is a write into its overlay `ov`, and identical code writes
identical bytes; so a configuration of `B'` that corresponds to one of `B` is that configuration
with the base memory of `B'` (`swapCfg b'`). The two differ at most at `d`, and only while nothing
has been written there (`Fresh`).

**The invariant** (`Inv`) of a configuration of `B` that makes this a simulation:

* the machine's memory is the table's (as `runIO` keeps it), and the program counter is even;
* `b'` is the base memory of `B` except at `d` (and the byte of `B'` there);
* `Hidden`: while `d` is fresh, no region that holds `d` may be read or written (so no load,
  store or system-call buffer can see the difference), and either no region holding `d` is
  executable (then no instruction can be fetched from it), or the page is `Intact`: one executable
  region covers it, every region that meets it is execute-only, and its bytes are those of `B`.
  In an intact page the patched code runs as in the executables; only there does the run of `B`
  and `B'` differ, and the proof of the patched function (`PatchSim`) shows that they meet again.
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env SysM

/-- A configuration of `runIO`. -/
structure Cfg where
  s : State
  w : World
  pos : Nat
  M : Mem

def Cfg.run (c : Choices) (n : Nat) (σ : Cfg) : RunResult := runIO n σ.s σ.w c σ.pos σ.M

/-- What the two programs share and where they differ. -/
structure Patch where
  /-- the start of the patch page (page-aligned) -/
  pg : Nat
  /-- the address of the byte in which the programs differ: the high byte of a 16-bit
  instruction at `d - 1`, which is the patch point; `d - 3` holds a 16-bit instruction -/
  d : Nat
  /-- the bytes of the patch page in `B` -/
  code : Nat → BitVec 8
  /-- the byte of `B'` at `d` -/
  dB' : BitVec 8

/-- the facts about a patch the generic proof needs; checked by computation for a given one -/
structure Patch.Ok (Pt : Patch) : Prop where
  pg_al : Pt.pg % 4096 = 0
  pg_hi : Pt.pg + 4096 < 2 ^ 63
  d_lo : Pt.pg + 3 ≤ Pt.d
  d_hi : Pt.d < Pt.pg + 4096
  d_odd : Pt.d % 2 = 1
  /-- the instruction before the patch point is 16 bits long -/
  short : (Pt.code (Pt.d - 3)).toNat % 4 ≠ 3

/-- the byte of `d` as an address -/
abbrev Patch.at (Pt : Patch) : BitVec 64 := BitVec.ofNat 64 Pt.d
/-- the patch point -/
abbrev Patch.p (Pt : Patch) : BitVec 64 := BitVec.ofNat 64 (Pt.d - 1)

/-- the page of `B'` -/
def Patch.code' (Pt : Patch) (a : Nat) : BitVec 8 := if a = Pt.d then Pt.dB' else Pt.code a

/-- the memory table with another base memory -/
def swapMem (b' : BitVec 64 → BitVec 8) (M : Mem) : Mem := { M with base := b' }

/-- the configuration of `B'` that corresponds to `σ` -/
def swapCfg (b' : BitVec 64 → BitVec 8) (σ : Cfg) : Cfg :=
  ⟨{ σ.s with mem := (swapMem b' σ.M).read }, σ.w, σ.pos, swapMem b' σ.M⟩

/-- nothing has been written at `d` -/
def Fresh (Pt : Patch) (M : Mem) : Prop := M.ov.get? Pt.d = none

/-- the page is as loaded: covered by an executable region, met only by execute-only regions,
holding the bytes of `B` -/
def Intact (Pt : Patch) (w : World) (M : Mem) : Prop :=
  (∃ r ∈ w.regions, r.x = true ∧ r.lo ≤ Pt.pg ∧ Pt.pg + 4096 ≤ r.hi) ∧
  (∀ r ∈ w.regions, r.lo < Pt.pg + 4096 → Pt.pg < r.hi → r.r = false ∧ r.w = false) ∧
  (∀ a, Pt.pg ≤ a → a < Pt.pg + 4096 → M.read (BitVec.ofNat 64 a) = Pt.code a)

def Hidden (Pt : Patch) (w : World) (M : Mem) : Prop :=
  Fresh Pt M →
    (∀ r ∈ w.regions, r.lo ≤ Pt.d → Pt.d < r.hi → r.r = false ∧ r.w = false) ∧
    ((∀ r ∈ w.regions, r.lo ≤ Pt.d → Pt.d < r.hi → r.x = false) ∨ Intact Pt w M)

/-- the invariant of a configuration of `B`, for the base memory `b'` of `B'` -/
structure Inv (Pt : Patch) (b' : BitVec 64 → BitVec 8) (σ : Cfg) : Prop where
  ok : Pt.Ok
  mem : σ.s.mem = σ.M.read
  pc : σ.s.pc.toNat % 2 = 0
  base : ∀ a, a ≠ Pt.at → b' a = σ.M.base a
  baseD : b' Pt.at = Pt.dB'
  /-- `d` is in the initial memory, so a fresh mapping over it writes it -/
  inBase : ∃ lh ∈ σ.M.baseRanges, lh.1 ≤ Pt.d ∧ Pt.d < lh.2
  bounded : ∀ lh ∈ σ.M.baseRanges, lh.2 ≤ 2 ^ 64
  hidden : Hidden Pt σ.w σ.M

/-! ## Runs in steps -/

/-- `σ` runs `k` instructions or system calls, none of which ends the run, to `τ`. -/
structure Steps (c : Choices) (σ : Cfg) (k : Nat) (τ : Cfg) : Prop where
  run : ∀ n, σ.run c (n + k) = τ.run c n
  short : ∀ m < k, σ.run c m = .timeout

/-- `σ` ends at once, with world `w` and finish `f`. -/
def Done (c : Choices) (σ : Cfg) (w : World) (f : Finish) : Prop :=
  ∃ why, ∀ n, σ.run c (n + 1) = .done w f why

/-- `o` is an observation of the run from `σ`. -/
def Ends (c : Choices) (σ : Cfg) (o : Observation) : Prop := ∃ n, Observe (σ.run c n) = some o

theorem Steps.refl (c : Choices) (σ : Cfg) : Steps c σ 0 σ :=
  ⟨fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Steps.one {c : Choices} {σ τ : Cfg} (h : ∀ n, σ.run c (n + 1) = τ.run c n) : Steps c σ 1 τ :=
  ⟨h, fun m hm => by
    obtain rfl : m = 0 := by omega
    rfl⟩

theorem Steps.trans {c : Choices} {σ τ υ : Cfg} {k j : Nat} (h1 : Steps c σ k τ) (h2 : Steps c τ j υ) :
    Steps c σ (k + j) υ :=
  ⟨fun n => by rw [show n + (k + j) = (n + j) + k by omega, h1.run, h2.run],
   fun m hm => by
    by_cases h : m < k
    · exact h1.short m h
    · rw [show m = (m - k) + k by omega, h1.run]; exact h2.short _ (by omega)⟩

end RV64.User.Env.Rel
