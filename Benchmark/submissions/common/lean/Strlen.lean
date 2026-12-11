import CommonHeads
import CommonBits

/-!
# A summary of musl's `strlen` (shared)

musl's `strlen` (`src/string/strlen.c`, as Alpine's gcc compiles it for riscv64) checks bytes
until the pointer is aligned to 8, then whole words with the zero-byte test of `Bits.lean`, then
bytes again. `strlen_summary` proves, for an executable whose `strlen` is at `a`, that a call
with `a0` pointing at a string of `n` bytes (`CStrAt`) in a readable range `[lo, hi)` (with 8
bytes to spare after it) returns `n` and changes nothing but `a0`–`a5` (`CallPost`).

The proof goes through three loop heads (fresh starts, `headS`): `slB1` (the first byte loop),
`slW` (the word loop) and `slB2` (the last byte loop), with the pointer in variable 32. What the
executor computes between them for a given executable is in `StrlenFacts`, which the generator
(`tools/summaries.lean`, `strlenFacts`) fills and the kernel checks.
-/

namespace RV64.User.Env.SymExec

open RV64.User

def slK1 : Term := Term.const 0xfefefefefefefeff#64
def slK2 : Term := Term.const 0x8080808080808080#64
def vT (i : Nat) : Term := Term.ofRef (.var i)
def aT (j : Nat) : Term := Term.ofRef (.atom j)

def slVi (lo hi qlo qhi : Nat) : List VarInfo :=
  (List.range 33).map fun i => if i = 10 then ⟨lo, hi - 8, 1⟩ else if i = 32 then ⟨qlo, qhi, 1⟩ else fullVI

def slE (a : BitVec 64) (lo hi : Nat) : SState := headS a [] (slVi lo hi 0 (2 ^ 64 - 1))
def slB1 (a : BitVec 64) (lo hi : Nat) : SState := headS (a + 6) [(15, vT 32)] (slVi lo hi lo (hi - 1))
def slW (a : BitVec 64) (lo hi : Nat) : SState :=
  headS (a + 58) [(11, slK1), (12, slK2), (15, vT 32)] (slVi lo hi lo (hi - 8))
def slB2 (a : BitVec 64) (lo hi : Nat) : SState :=
  headS (a + 78) [(11, slK1), (12, slK2), (15, vT 32)] (slVi lo hi lo (hi - 1))

/-- a fresh start that sets the pointer (variable 32) to `q` and may change the variables of
`a1`–`a5` -/
def slFOk (F : List (Nat × Term)) (q : Term) : Bool :=
  F.all (fun p => [11, 12, 13, 14, 15].contains p.1 || (p.1 == 32 && p.2 == q)) && lookupF F 32 == some q

/-- the definitions of the word test: the word at the pointer, its complement, and the test -/
def slWordDefs : List Def :=
  [.load 8 (vT 32), .opImm .xori 0xfff#12 (aT 0), .op .and (slK1.add (aT 0)) (aT 1),
   .op .and (aT 2) slK2]

/-- the registers `strlen` keeps -/
def slSaved : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

/-- a state at `ret` with `a0 = q - p` -/
def slEnd (P : Prog) (Y : SState) : Bool :=
  fetchSym P Y == some (.jalr 0 1 0, 2) &&
  (SysM.inRegions P.regions (·.x) Y.pc.toNat 2 && SysM.inRegions P.regions (·.x) Y.pc.toNat 2) &&
  Y.mem.isEmpty && Y.reg 10 == (vT 32).sub (vT 10) &&
  slSaved.all (fun r => Y.reg (BitVec.ofNat 5 r) == vT r)

/-- a byte test `bne (load 1 q) 0` -/
def slByteFact (A : SState) (f : Fact) : Bool :=
  match f.a.ts with
  | [(.atom j, 1)] => f.a.k == 0 && f.op == .bne && f.b == Term.const 0 && f.res &&
      A.defs[j]? == some (.load 1 (vT 32)) && (Def.load 1 (vT 32)).wf j
  | _ => false

/-- What the executor computes in `strlen` (at `a`, for strings in `[lo, hi)`), for the program
`P.restrict ro`. -/
structure StrlenFacts (P : Prog) (ro : List (Nat × Nat)) (a : BitVec 64) (lo hi : Nat) where
  XE : SState
  pE : SymPath (P.restrict ro) (slE a lo hi) XE
  FE : List (Nat × Term)
  hFE : slFOk FE (vT 10) = true
  okE : rebaseOk (P.restrict ro) ro XE (slB1 a lo hi) FE = true
  -- the first byte loop: the alignment test
  A1 : SState
  p1 : SymPath (P.restrict ro) (slB1 a lo hi) A1
  f1 : Fact
  w1t : (addF A1 f1).wf = true
  w1f : (addF A1 { f1 with res := !f1.res }).wf = true
  X1W : SState
  p1W : SymPath (P.restrict ro) (addF A1 f1) X1W
  F1W : List (Nat × Term)
  hF1W : slFOk F1W (vT 32) = true
  ok1W : rebaseOk (P.restrict ro) ro X1W (slW a lo hi) F1W = true
  -- not aligned: the byte
  A2 : SState
  p2 : SymPath (P.restrict ro) (addF A1 { f1 with res := !f1.res }) A2
  f2 : Fact
  hf2 : slByteFact A2 f2 = true
  w2t : (addF A2 f2).wf = true
  w2f : (addF A2 { f2 with res := !f2.res }).wf = true
  X2 : SState
  p2B1 : SymPath (P.restrict ro) (addF A2 f2) X2
  F2 : List (Nat × Term)
  hF2 : slFOk F2 ((vT 32).addK 1) = true
  ok2B1 : rebaseOk (P.restrict ro) ro X2 (slB1 a lo hi) F2 = true
  Y2 : SState
  p2Y : SymPath (P.restrict ro) (addF A2 { f2 with res := !f2.res }) Y2
  e2 : slEnd (P.restrict ro) Y2 = true
  -- the word loop
  A3 : SState
  p3 : SymPath (P.restrict ro) (slW a lo hi) A3
  hd3 : A3.defs = slWordDefs
  w3t : (addF A3 ⟨.beq, aT 3, Term.const 0, true⟩).wf = true
  w3f : (addF A3 ⟨.beq, aT 3, Term.const 0, false⟩).wf = true
  X3 : SState
  p3W : SymPath (P.restrict ro) (addF A3 ⟨.beq, aT 3, Term.const 0, true⟩) X3
  F3 : List (Nat × Term)
  hF3 : slFOk F3 ((vT 32).addK 8) = true
  ok3W : rebaseOk (P.restrict ro) ro X3 (slW a lo hi) F3 = true
  X3' : SState
  p3B2 : SymPath (P.restrict ro) (addF A3 ⟨.beq, aT 3, Term.const 0, false⟩) X3'
  F3' : List (Nat × Term)
  hF3' : slFOk F3' (vT 32) = true
  ok3B2 : rebaseOk (P.restrict ro) ro X3' (slB2 a lo hi) F3' = true
  -- the last byte loop
  A4 : SState
  p4 : SymPath (P.restrict ro) (slB2 a lo hi) A4
  f4 : Fact
  hf4 : slByteFact A4 f4 = true
  w4t : (addF A4 f4).wf = true
  w4f : (addF A4 { f4 with res := !f4.res }).wf = true
  X4 : SState
  p4B2 : SymPath (P.restrict ro) (addF A4 f4) X4
  F4 : List (Nat × Term)
  hF4 : slFOk F4 ((vT 32).addK 1) = true
  ok4B2 : rebaseOk (P.restrict ro) ro X4 (slB2 a lo hi) F4 = true
  Y4 : SState
  p4Y : SymPath (P.restrict ro) (addF A4 { f4 with res := !f4.res }) Y4
  e4 : slEnd (P.restrict ro) Y4 = true
  hmem : [XE, X1W, X2, X3, X3', X4].all (·.mem.isEmpty) = true

/-- the string of `n` bytes at `p` -/
def CStrAt (m : BitVec 64 → BitVec 8) (p : BitVec 64) (n : Nat) : Prop :=
  (∀ i < n, m (p + BitVec.ofNat 64 i) ≠ 0) ∧ m (p + BitVec.ofNat 64 n) = 0

/-- what `strlen` needs at its entry `s0`: a string of `n` bytes at `a0`, inside `[lo, hi)` with 8
bytes to spare -/
def SlPre (lo hi n : Nat) (s0 : State) : Prop :=
  lo ≤ (s0.getX 10).toNat ∧ (s0.getX 10).toNat + n + 8 ≤ hi ∧ hi ≤ 2 ^ 64 ∧ CStrAt s0.mem (s0.getX 10) n

/-- what `strlen` guarantees -/
def SlPost (n : Nat) (s0 s : State) : Prop :=
  CallPost slSaved [] [] s0 s ∧ s.getX 10 = BitVec.ofNat 64 n

/-! ## The proof -/

section
variable {P : Prog} {ro : List (Nat × Nat)} {a : BitVec 64} {lo hi : Nat}

theorem headS_reg (pc : BitVec 64) (ov : List (Nat × Term)) (vi : List VarInfo) (r : BitVec 5) :
    (headS pc ov vi).reg r = if r = 0 then Term.const 0 else (lookupF ov r.toNat).getD (vT r.toNat) := by
  simp only [SState.reg, headS]
  split
  · rfl
  · rename_i h0
    have : r.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt]
    simp [this, vT]

theorem slVi_get (lo hi qlo qhi i : Nat) (v : VarInfo) (h : (slVi lo hi qlo qhi)[i]? = some v) :
    v = (if i = 10 then ⟨lo, hi - 8, 1⟩ else if i = 32 then ⟨qlo, qhi, 1⟩ else fullVI) := by
  simp only [slVi, List.getElem?_map] at h
  by_cases hi : i < 33
  · rw [List.getElem?_range hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact h.symm
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- a full-range variable takes any value -/
theorem fullVI_ok (x : BitVec 64) : fullVI.lo ≤ x.toNat ∧ x.toNat ≤ fullVI.hi ∧ x.toNat % fullVI.al = 0 := by
  simp only [fullVI, Nat.zero_le, Nat.mod_one, and_true, true_and]
  have := x.isLt; omega


theorem lookup_mem {i : Nat} {u : Term} : ∀ {F : List (Nat × Term)}, F.lookup i = some u → (i, u) ∈ F
  | [], h => by cases h
  | (k, v) :: F, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      have : i = k := by simpa using e
      subst this; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem slFOk_lookup {F : List (Nat × Term)} {q u : Term} {i : Nat} (hF : slFOk F q = true)
    (h : lookupF F i = some u) : (i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) ∨ (i = 32 ∧ u = q) := by
  simp only [slFOk, Bool.and_eq_true, List.all_eq_true] at hF
  have := hF.1 _ (lookup_mem h)
  simp at this
  omega

theorem slFOk_32 {F : List (Nat × Term)} {q : Term} (hF : slFOk F q = true) : lookupF F 32 = some q := by
  simp only [slFOk, Bool.and_eq_true, beq_iff_eq] at hF; exact hF.2

theorem slSaved_lt {r : Nat} (h : r ∈ slSaved) :
    r < 32 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 32 := by
  have key : slSaved.all (fun r => decide (r < 32 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧
    r ≠ 15 ∧ r ≠ 32)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp key r h)

theorem slFOk_none {F : List (Nat × Term)} {q : Term} (hF : slFOk F q = true) {i : Nat}
    (hi : i = 10 ∨ i ∈ slSaved) : lookupF F i = none := by
  cases e : lookupF F i with
  | none => rfl
  | some u =>
    exfalso
    have := slFOk_lookup hF e
    rcases hi with hi | hi
    · omega
    · have := slSaved_lt hi; omega

/-- what stays true at the heads of `strlen` from the entry `s0` -/
def SlInv (s0 : State) (ρ : Env) (s : State) : Prop :=
  ρ.var 10 = s0.getX 10 ∧ (∀ r ∈ slSaved, ρ.var r = s0.getX r) ∧ s.mem = s0.mem

/-- a fresh start into a head of `strlen` -/
theorem sl_rebase {P : Prog} {ro : List (Nat × Nat)} {ρ : Env} {X H : SState} {s : State} {w : World}
    {M : Mem} {s0 : State} {lo hi qlo qhi : Nat} {F : List (Nat × Term)} {qT : Term}
    (h : Sym (P.restrict ro) ρ X s w M) (hinv : SlInv s0 ρ s) (hok : rebaseOk (P.restrict ro) ro X H F = true)
    (hF : slFOk F qT = true) (hvi : H.vi = slVi lo hi qlo qhi) (hrf : H.rf = [])
    (hq : qlo ≤ (qT.eval (X.Γ ρ)).toNat ∧ (qT.eval (X.Γ ρ)).toNat ≤ qhi) (hXm : X.mem = []) :
    ∃ ρ', Sym (P.restrict ro) ρ' H s w M ∧ SlInv s0 ρ' s ∧ ρ'.var 32 = qT.eval (X.Γ ρ) ∧ ρ'.mem = s.mem := by
  have h' := h.rebase hok (fun i u v hu hv => by
      rw [hvi] at hv
      have hv' := slVi_get _ _ _ _ _ _ hv
      rcases slFOk_lookup hF hu with hi | ⟨hi, rfl⟩
      · have : v = fullVI := by rw [hv']; rcases hi with e | e | e | e | e <;> subst e <;> rfl
        rw [this]; exact fullVI_ok _
      · subst hi
        simp only [show (32 : Nat) ≠ 10 from by decide, if_false, if_true] at hv'
        subst hv'
        exact ⟨hq.1, hq.2, Nat.mod_one _⟩)
    (fun f hf => by rw [hrf] at hf; cases hf)
  refine ⟨_, h', ⟨?_, fun r hr => ?_, hinv.2.2⟩, ?_, rfl⟩
  · rw [rebase_var_none (by simp [inBase]) (slFOk_none hF (Or.inl rfl))]; exact hinv.1
  · rw [rebase_var_none (by have := (slSaved_lt hr).1; simp only [inBase]; omega) (slFOk_none hF (Or.inr hr))]; exact hinv.2.1 r hr
  · rw [rebase_var_some (by simp [inBase]) (slFOk_32 hF)]

theorem gam_var (ρ : Env) (vs : List (BitVec 64)) (i : Nat) : gam ρ vs (.var i) = ρ.var i := rfl

theorem eval_vT (Γ : Ref → BitVec 64) (i : Nat) : (vT i).eval Γ = Γ (.var i) := by
  simp [vT]

/-- the byte test: taken when the byte at the pointer is not 0 -/
theorem slByteFact_sound {P : Prog} {ρ : Env} {A : SState} {s : State} {f : Fact}
    (h : Rel P ρ A s) (hf : slByteFact A f = true) :
    f.res = true ∧ (evalBranch f.op (f.a.eval (A.Γ ρ)) (f.b.eval (A.Γ ρ)) = true ↔ ρ.mem (ρ.var 32) ≠ 0) := by
  unfold slByteFact at hf
  split at hf
  · rename_i j hts
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨⟨hk, hop⟩, hb⟩, hres⟩, hd⟩, hw⟩ := hf
    refine ⟨hres, ?_⟩
    have ha : f.a.eval (A.Γ ρ) = (A.Γ ρ) (.atom j) := by
      simp only [Term.eval, hts, evalTs, hk]; simp
    rw [ha, hb, hop, Term.eval_const]
    simp only [SState.Γ]
    rw [atom_load hd hw, eval_vT, gam_var, readLE_one]
    simp only [evalBranch]
    rw [ne_eq, ← setWidth_eq_zero_iff]
    simp
  · cases hf


theorem slWord_eval (ρ : Env) :
    (aT 3).eval (gam ρ (vals ρ slWordDefs)) =
      (readLE ρ.mem (ρ.var 32) 8 + 0xfefefefefefefeff#64) &&& ~~~(readLE ρ.mem (ρ.var 32) 8) &&& 0x8080808080808080#64 := by
  simp [vals, slWordDefs, Def.eval, gam, aT, vT, slK1, slK2, Term.eval, evalTs, Term.ofRef, Term.const, Term.add, addTs, insertT]
  simp only [evalOp, evalOpImm, RV64.and, RV64.xori]
  generalize readLE ρ.mem (ρ.var 32) 8 = x
  have : BitVec.signExtend 64 (4095#12) = -1#64 := by decide
  rw [this, BitVec.add_comm]
  simp only [BitVec.xor_eq, BitVec.xor_allOnes, show (-1#64) = BitVec.allOnes 64 by decide]

/-- the word test: when it finds no zero byte, the 8 bytes at the pointer are not 0 -/
theorem slWord_sound {ρ : Env} {A : SState} (hd : A.defs = slWordDefs)
    (h : evalBranch .beq ((aT 3).eval (A.Γ ρ)) ((Term.const 0).eval (A.Γ ρ)) = true) :
    ∀ i < 8, ρ.mem (ρ.var 32 + BitVec.ofNat 64 i) ≠ 0 := by
  have hv : (aT 3).eval (A.Γ ρ) = 0 := by
    simpa [evalBranch, Term.eval_const] using h
  rw [SState.Γ, hd, slWord_eval] at hv
  exact (hasZero_readLE_iff ρ.mem (ρ.var 32)).mp hv

theorem addr_toNat {p : BitVec 64} {j : Nat} (h : p.toNat + j < 2 ^ 64) : (p + BitVec.ofNat 64 j).toNat = p.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem addr_add (p : BitVec 64) (j k : Nat) : p + BitVec.ofNat 64 j + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (j + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- the end of `strlen`: its `ret`, with `a0 = n` -/
theorem sl_end {c : Choices} {P : Prog} {ρ : Env} {Y : SState} {s s0 : State} {w : World} {pos : Nat}
    {M : Mem} {n : Nat} (h : Sym P ρ Y s w M) (he : slEnd P Y = true)
    (hreg : ∀ r ∈ slSaved, ρ.var r = s0.getX (BitVec.ofNat 5 r)) (hm : ρ.mem = s0.mem)
    (hn : ρ.var 32 - ρ.var 10 = BitVec.ofNat 64 n) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ s'.mem = M'.read ∧ SlPost n s0 s') := by
  simp only [slEnd, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at he
  obtain ⟨⟨⟨⟨hf, hx⟩, hym⟩, h10⟩, hsv⟩ := he
  have hx' : (SysM.inRegions P.regions (·.x) Y.pc.toNat 2 && SysM.inRegions P.regions (·.x) Y.pc.toNat (2 : BitVec 64).toNat) = true := by
    simpa using hx
  refine (Sym.ret h hf hx').mono ?_
  rintro s' w' pos' M' ⟨rfl, rfl, rfl, rfl⟩
  have hrel := h.2.1
  have er : ∀ r ∈ slSaved, s.getX (BitVec.ofNat 5 r) = s0.getX (BitVec.ofNat 5 r) := by
    intro r hr
    rw [hrel.regs, hsv r hr, eval_vT]
    exact hreg r hr
  have hsm : s.mem = s0.mem := by rw [hrel.mem, hym]; exact hm
  refine ⟨rfl, rfl, h.2.2, ⟨?_, fun r hr => ?_, fun a _ => hsm ▸ rfl, fun w hw => by cases hw⟩, ?_⟩
  · show s.getX 1 &&& ~~~1#64 = s0.getX 1 &&& ~~~1#64
    rw [show (1 : BitVec 5) = BitVec.ofNat 5 1 from rfl, er 1 (by decide)]
  · exact er r hr
  · show s.getX 10 = _
    rw [hrel.regs, h10, Term.eval_sub, eval_vT, eval_vT]
    exact hn


theorem slB2_vi (a : BitVec 64) (lo hi : Nat) : (slB2 a lo hi).vi = slVi lo hi lo (hi - 1) := rfl
theorem slB1_vi (a : BitVec 64) (lo hi : Nat) : (slB1 a lo hi).vi = slVi lo hi lo (hi - 1) := rfl
theorem slW_vi (a : BitVec 64) (lo hi : Nat) : (slW a lo hi).vi = slVi lo hi lo (hi - 8) := rfl

theorem StrlenFacts.mems {P : Prog} {ro : List (Nat × Nat)} {a : BitVec 64} {lo hi : Nat}
    (F : StrlenFacts P ro a lo hi) :
    F.XE.mem = [] ∧ F.X1W.mem = [] ∧ F.X2.mem = [] ∧ F.X3.mem = [] ∧ F.X3'.mem = [] ∧ F.X4.mem = [] := by
  have := F.hmem
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.isEmpty_iff] at this
  exact this

/-- the string facts at `q = p + j` -/
theorem str_zero {m : BitVec 64 → BitVec 8} {p : BitVec 64} {n j : Nat} (hs : CStrAt m p n) (hj : j ≤ n)
    (h0 : m (p + BitVec.ofNat 64 j) = 0) : j = n := by
  rcases Nat.lt_or_ge j n with h | h
  · exact absurd h0 (hs.1 j h)
  · omega

theorem str_nonzero {m : BitVec 64 → BitVec 8} {p : BitVec 64} {n j : Nat} (hs : CStrAt m p n) (hj : j ≤ n)
    (h0 : m (p + BitVec.ofNat 64 j) ≠ 0) : j < n := by
  rcases Nat.lt_or_ge j n with h | h
  · exact h
  · have : j = n := by omega
    subst this; exact absurd hs.2 h0

theorem eval_vT_addK (Γ : Ref → BitVec 64) (i : Nat) (k : BitVec 64) :
    ((vT i).addK k).eval Γ = Γ (.var i) + k := by
  rw [Term.eval_addK, eval_vT]


/-- **The last byte loop.** -/
theorem sl_B2 (F : StrlenFacts P ro a lo hi) {c : Choices} {s0 : State} {n : Nat} (hpre : SlPre lo hi n s0) :
    ∀ d, ∀ {ρ : Env} {s : State} {w : World} {pos : Nat} {M : Mem} {j : Nat},
      Sym (P.restrict ro) ρ (slB2 a lo hi) s w M → SlInv s0 ρ s →
      ρ.var 32 = s0.getX 10 + BitVec.ofNat 64 j → j + d = n →
      Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ s'.mem = M'.read ∧ SlPost n s0 s') := by
  obtain ⟨hlo, hhi, h64, hs⟩ := hpre
  intro d
  induction d with
  | zero =>
    intro ρ s w pos M j h hinv hq hjd
    have hρm : ρ.mem = s0.mem := by rw [← h.2.1.mem_nil rfl]; exact hinv.2.2
    refine (Sym.path h F.p4).trans ?_
    rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
    rcases Sym.byCases h1 F.f4 F.w4t F.w4f with ⟨hb, h2⟩ | ⟨hb, h2⟩
    · exfalso
      obtain ⟨hr, hiff⟩ := slByteFact_sound h1.2.1 F.hf4
      rw [hr] at hb
      have := hiff.mp hb
      rw [hq, hρm] at this
      have := str_nonzero hs (by omega) this
      omega
    · refine (Sym.path h2 F.p4Y).trans ?_
      rintro s2 w2 pos2 M2 ⟨rfl, rfl, h3⟩
      refine (sl_end (n := n) h3 F.e4 hinv.2.1 hρm ?_).mono ?_
      · rw [hq, hinv.1]; have : j = n := by omega
        subst this; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      · rintro s' w' pos' M' ⟨rfl, rfl, hM, hp⟩; exact ⟨rfl, rfl, hM, hp⟩
  | succ d ih =>
    intro ρ s w pos M j h hinv hq hjd
    have hρm : ρ.mem = s0.mem := by rw [← h.2.1.mem_nil rfl]; exact hinv.2.2
    refine (Sym.path h F.p4).trans ?_
    rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
    rcases Sym.byCases h1 F.f4 F.w4t F.w4f with ⟨hb, h2⟩ | ⟨hb, h2⟩
    · refine (Sym.path h2 F.p4B2).trans ?_
      rintro s2 w2 pos2 M2 ⟨rfl, rfl, h3⟩
      have hm2 : s2.mem = s0.mem := by rw [h3.2.1.mem_nil F.mems.2.2.2.2.2, hρm]
      have hjn : j + 1 ≤ n := by omega
      have hpj : (s0.getX 10).toNat + (j + 1) < 2 ^ 64 := by omega
      obtain ⟨ρ', h4, hinv', hq', -⟩ := sl_rebase h3 ⟨hinv.1, hinv.2.1, hm2⟩ F.ok4B2 F.hF4 (slB2_vi a lo hi) rfl
        (by
          rw [eval_vT_addK]; show lo ≤ (ρ.var 32 + 1#64).toNat ∧ (ρ.var 32 + 1#64).toNat ≤ hi - 1
          rw [hq, BitVec.add_assoc, show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by
            rw [BitVec.ofNat_add], addr_toNat hpj]
          constructor <;> omega) F.mems.2.2.2.2.2
      refine ih (j := j + 1) h4 hinv' ?_ (by omega)
      rw [hq', eval_vT_addK]; show ρ.var 32 + 1#64 = _
      rw [hq, addr_add]
    · exfalso
      obtain ⟨hr, hiff⟩ := slByteFact_sound h1.2.1 F.hf4
      rw [hr] at hb
      have h0 : ¬ (ρ.mem (ρ.var 32) ≠ 0) := fun e => by rw [hiff.mpr e] at hb; cases hb
      rw [hq, hρm] at h0
      have := str_zero hs (by omega) (Classical.not_not.mp h0)
      omega

theorem slPre_toNat {s0 : State} {n j : Nat} (hhi : (s0.getX 10).toNat + n + 8 ≤ hi) (h64 : hi ≤ 2 ^ 64)
    (hj : j ≤ n) : (s0.getX 10 + BitVec.ofNat 64 j).toNat = (s0.getX 10).toNat + j :=
  addr_toNat (by omega)

/-- **The word loop.** -/
theorem sl_W (F : StrlenFacts P ro a lo hi) {c : Choices} {s0 : State} {n : Nat} (hpre : SlPre lo hi n s0) :
    ∀ d, ∀ {ρ : Env} {s : State} {w : World} {pos : Nat} {M : Mem} {j : Nat},
      Sym (P.restrict ro) ρ (slW a lo hi) s w M → SlInv s0 ρ s →
      ρ.var 32 = s0.getX 10 + BitVec.ofNat 64 j → j + d = n →
      Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ s'.mem = M'.read ∧ SlPost n s0 s') := by
  obtain ⟨hlo, hhi, h64, hs⟩ := hpre
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro ρ s w pos M j h hinv hq hjd
  have hρm : ρ.mem = s0.mem := by rw [← h.2.1.mem_nil rfl]; exact hinv.2.2
  refine (Sym.path h F.p3).trans ?_
  rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
  rcases Sym.byCases h1 ⟨.beq, aT 3, Term.const 0, true⟩ F.w3t F.w3f with ⟨hb, h2⟩ | ⟨hb, h2⟩
  · -- no zero byte in the word: on to the next word
    have hnz := slWord_sound F.hd3 hb
    have hj8 : j + 8 ≤ n := by
      rcases Nat.lt_or_ge (j + 8) (n + 1) with e | e
      · omega
      · exfalso
        have := hnz (n - j) (by omega)
        rw [hq, hρm, addr_add, show j + (n - j) = n by omega] at this
        exact this hs.2
    refine (Sym.path h2 F.p3W).trans ?_
    rintro s2 w2 pos2 M2 ⟨rfl, rfl, h3⟩
    have hm2 : s2.mem = s0.mem := by rw [h3.2.1.mem_nil F.mems.2.2.2.1, hρm]
    have hpj : (s0.getX 10).toNat + (j + 8) < 2 ^ 64 := by omega
    obtain ⟨ρ', h4, hinv', hq', -⟩ := sl_rebase h3 ⟨hinv.1, hinv.2.1, hm2⟩ F.ok3W F.hF3 (slW_vi a lo hi) rfl
      (by
        rw [eval_vT_addK]; show lo ≤ (ρ.var 32 + 8#64).toNat ∧ (ρ.var 32 + 8#64).toNat ≤ hi - 8
        rw [hq, BitVec.add_assoc, show BitVec.ofNat 64 j + 8#64 = BitVec.ofNat 64 (j + 8) by
          rw [BitVec.ofNat_add], addr_toNat hpj]
        constructor <;> omega) F.mems.2.2.2.1
    refine ih (d - 8) (by omega) (j := j + 8) h4 hinv' ?_ (by omega)
    rw [hq', eval_vT_addK]; show ρ.var 32 + 8#64 = _
    rw [hq, addr_add]
  · -- a zero byte: the last byte loop
    refine (Sym.path h2 F.p3B2).trans ?_
    rintro s2 w2 pos2 M2 ⟨rfl, rfl, h3⟩
    have hm2 : s2.mem = s0.mem := by rw [h3.2.1.mem_nil F.mems.2.2.2.2.1, hρm]
    obtain ⟨ρ', h4, hinv', hq', -⟩ := sl_rebase h3 ⟨hinv.1, hinv.2.1, hm2⟩ F.ok3B2 F.hF3' (slB2_vi a lo hi) rfl
      (by
        rw [eval_vT]; show lo ≤ (ρ.var 32).toNat ∧ (ρ.var 32).toNat ≤ hi - 1
        rw [hq, slPre_toNat hhi h64 (by omega)]
        constructor <;> omega) F.mems.2.2.2.2.1
    refine sl_B2 F ⟨hlo, hhi, h64, hs⟩ d h4 hinv' ?_ hjd
    rw [hq', eval_vT]; exact hq

/-- **The first byte loop.** -/
theorem sl_B1 (F : StrlenFacts P ro a lo hi) {c : Choices} {s0 : State} {n : Nat} (hpre : SlPre lo hi n s0) :
    ∀ d, ∀ {ρ : Env} {s : State} {w : World} {pos : Nat} {M : Mem} {j : Nat},
      Sym (P.restrict ro) ρ (slB1 a lo hi) s w M → SlInv s0 ρ s →
      ρ.var 32 = s0.getX 10 + BitVec.ofNat 64 j → j + d = n →
      Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ s'.mem = M'.read ∧ SlPost n s0 s') := by
  obtain ⟨hlo, hhi, h64, hs⟩ := hpre
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro ρ s w pos M j h hinv hq hjd
  have hρm : ρ.mem = s0.mem := by rw [← h.2.1.mem_nil rfl]; exact hinv.2.2
  refine (Sym.path h F.p1).trans ?_
  rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
  rcases Sym.byCases h1 F.f1 F.w1t F.w1f with ⟨-, h2⟩ | ⟨-, h2⟩
  · -- aligned: the word loop
    refine (Sym.path h2 F.p1W).trans ?_
    rintro s2 w2 pos2 M2 ⟨rfl, rfl, h3⟩
    have hm2 : s2.mem = s0.mem := by rw [h3.2.1.mem_nil F.mems.2.1, hρm]
    obtain ⟨ρ', h4, hinv', hq', -⟩ := sl_rebase h3 ⟨hinv.1, hinv.2.1, hm2⟩ F.ok1W F.hF1W (slW_vi a lo hi) rfl
      (by
        rw [eval_vT]; show lo ≤ (ρ.var 32).toNat ∧ (ρ.var 32).toNat ≤ hi - 8
        rw [hq, slPre_toNat hhi h64 (by omega)]
        constructor <;> omega) F.mems.2.1
    refine sl_W F ⟨hlo, hhi, h64, hs⟩ d h4 hinv' ?_ hjd
    rw [hq', eval_vT]; exact hq
  · refine (Sym.path h2 F.p2).trans ?_
    rintro s2 w2 pos2 M2 ⟨rfl, rfl, h3⟩
    obtain ⟨hr, hiff⟩ := slByteFact_sound h3.2.1 F.hf2
    rcases Sym.byCases h3 F.f2 F.w2t F.w2f with ⟨hb, h4⟩ | ⟨hb, h4⟩
    · -- a byte that is not 0: the next byte
      rw [hr] at hb
      have hj : j < n := by
        have := hiff.mp hb
        rw [hq, hρm] at this
        exact str_nonzero hs (by omega) this
      refine (Sym.path h4 F.p2B1).trans ?_
      rintro s4 w4 pos4 M4 ⟨rfl, rfl, h5⟩
      have hm4 : s4.mem = s0.mem := by rw [h5.2.1.mem_nil F.mems.2.2.1, hρm]
      have hpj : (s0.getX 10).toNat + (j + 1) < 2 ^ 64 := by omega
      obtain ⟨ρ', h6, hinv', hq', -⟩ := sl_rebase h5 ⟨hinv.1, hinv.2.1, hm4⟩ F.ok2B1 F.hF2 (slB1_vi a lo hi) rfl
        (by
          rw [eval_vT_addK]; show lo ≤ (ρ.var 32 + 1#64).toNat ∧ (ρ.var 32 + 1#64).toNat ≤ hi - 1
          rw [hq, BitVec.add_assoc, show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by
            rw [BitVec.ofNat_add], addr_toNat hpj]
          constructor <;> omega) F.mems.2.2.1
      refine ih (d - 1) (by omega) (j := j + 1) h6 hinv' ?_ (by omega)
      rw [hq', eval_vT_addK]; show ρ.var 32 + 1#64 = _
      rw [hq, addr_add]
    · -- the end of the string
      rw [hr] at hb
      have h0 : ¬ (ρ.mem (ρ.var 32) ≠ 0) := fun e => by rw [hiff.mpr e] at hb; cases hb
      rw [hq, hρm] at h0
      have hjn := str_zero hs (by omega) (Classical.not_not.mp h0)
      refine (Sym.path h4 F.p2Y).trans ?_
      rintro s4 w4 pos4 M4 ⟨rfl, rfl, h5⟩
      refine (sl_end (n := n) h5 F.e2 hinv.2.1 hρm ?_).mono ?_
      · rw [hq, hinv.1]; subst hjn; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      · rintro s' w' pos' M' ⟨rfl, rfl, hM, hp⟩; exact ⟨rfl, rfl, hM, hp⟩

/-- **`strlen`.** A call at the entry of `strlen` (a state `slE`, which a caller reaches by a
fresh start, `Sym.rebase`) with a string of `n` bytes at `a0`, in `[lo, hi)` with 8 bytes to
spare, returns `n`, keeping all but `a0`–`a5` and memory. -/
theorem strlen_summary (F : StrlenFacts P ro a lo hi) {c : Choices} {ρ : Env} {s : State} {w : World}
    {pos : Nat} {M : Mem} {n : Nat} (h : Sym (P.restrict ro) ρ (slE a lo hi) s w M)
    (hpre : SlPre lo hi n s) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ s'.mem = M'.read ∧ SlPost n s s') := by
  obtain ⟨hlo, hhi, h64, hs⟩ := hpre
  have hreg : ∀ r : Nat, r ≠ 0 → r < 32 → ρ.var r = s.getX (BitVec.ofNat 5 r) := by
    intro r h0 h32
    rw [h.2.1.regs, slE, headS_reg, if_neg (by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega)]
    simp [lookupF, eval_vT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, gam_var, SState.Γ]
  have hinv : SlInv s ρ s := ⟨hreg 10 (by decide) (by decide), fun r hr => by
    have := slSaved_lt hr
    exact hreg r (by intro e; subst e; revert hr; decide) this.1, rfl⟩
  refine (Sym.path h F.pE).trans ?_
  rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
  have hρm : ρ.mem = s.mem := (h.2.1.mem_nil rfl).symm
  have hm1 : s1.mem = s.mem := by rw [h1.2.1.mem_nil F.mems.1, hρm]
  obtain ⟨ρ', h2, hinv', hq', -⟩ := sl_rebase h1 ⟨hinv.1, hinv.2.1, hm1⟩ F.okE F.hFE (slB1_vi a lo hi) rfl
    (by
      rw [eval_vT]; show lo ≤ (ρ.var 10).toNat ∧ (ρ.var 10).toNat ≤ hi - 1
      rw [hinv.1]; constructor <;> omega) F.mems.1
  exact sl_B1 F ⟨hlo, hhi, h64, hs⟩ n (j := 0) h2 hinv' (by rw [hq', eval_vT]; show ρ.var 10 = _; rw [hinv.1]; simp) (by omega)

/-- **A call of `strlen`**, for a caller at its entry (`K`, with `K.pc = a`): what the generator
checks of `K` (`hokE`, `hcall`) and the string at `a0` give the caller's state after the call,
with `a0 = n`. -/
theorem Sym.callStrlen (Fs : StrlenFacts P ro a lo hi) {c : Choices} {ρ : Env} {K : SState} {s : State}
    {w : World} {pos : Nat} {M : Mem} {n : Nat} {ret : BitVec 64} (h : Sym (P.restrict ro) ρ K s w M)
    (hokE : rebaseOk (P.restrict ro) ro K (slE a lo hi) (entryF K) = true)
    (hcall : callOk ro K slSaved [] [] ret = true) (hret : s.getX 1 &&& ~~~1#64 = ret)
    (hpre : SlPre lo hi n s) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧
      Sym (P.restrict ro) (callEnv ρ K.vi.length slSaved s') (callState K slSaved [] ret) s' w' M' ∧
      s'.getX 10 = BitVec.ofNat 64 n) := by
  refine Sym.callVia (Q := fun s' => s'.getX 10 = BitVec.ofNat 64 n) h hokE ?_ rfl
    (fun ρE hE => (strlen_summary Fs hE hpre).mono ?_) hcall hret
  · intro i u v hu hv
    obtain ⟨h1, h32, rfl⟩ := entryF_lookup hu
    have hv' := slVi_get _ _ _ _ _ _ hv
    have hx : (K.reg (BitVec.ofNat 5 i)).eval (K.Γ ρ) = s.getX (BitVec.ofNat 5 i) := (h.2.1.regs _).symm
    rw [hx]
    by_cases e : i = 10
    · subst e
      simp only [if_true] at hv'; subst hv'
      obtain ⟨hlo, hhi, h64, -⟩ := hpre
      exact ⟨hlo, by show (s.getX 10).toNat ≤ hi - 8; omega, Nat.mod_one _⟩
    · have : v = fullVI := by rw [hv', if_neg e, if_neg (by omega)]
      subst this; exact fullVI_ok _
  · rintro s' w' pos' M' ⟨rfl, rfl, hm, hp, h10⟩
    exact ⟨rfl, rfl, hm, hp, h10⟩

end

end RV64.User.Env.SymExec
