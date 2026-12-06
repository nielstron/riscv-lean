import RISCV.User.Env.SymExec.Ecall
import RISCV.User.Env.SymExec.EntryRel

/-!
# The program-name loop of musl's start code

musl's `__init_libc` scans `argv[0]` for its last `/` (`program_invocation_short_name`):

```
loop: addi a1,a1,1      head: lbu  a5,-1(a1)
                              beqz a5,done
                              bne  a5,a4,loop      (a4 = '/')
                              sd   a1,0(a3)
                              j    loop
```

The loop runs once per byte of `argv[0]`, which is part of the input, so the executor cannot run
it out. `argv_loop` summarizes it. The loop head is a symbolic state `ssH` in which variable 6
(`J`) is the index of the next byte, `a1 = strBase + J + 1`, and variables 7 and 8 hold `a5` and
the word at `a3`. `argvLoopOk` checks by computation that one pass from `ssH` either leaves the
loop (`lpE`) or returns to a state that resets to `ssH` with `J + 1`; `argv_loop` concludes by
induction on the bytes left, since the byte at index `(argv0 wi).length` is the terminating NUL.
-/

namespace RV64.User.Env.SymExec

open RV64.User

def addF (ss : SState) (f : Fact) : SState := { ss with facts := f :: ss.facts }

/-- the address of byte `J` (variable 6) of the first argument -/
def strJ : Term := strBaseTerm.add (Term.ofRef (.var 6))

def jInc : Term := (Term.ofRef (.var 6)).addK 1

section
variable (P : Prog) (ssH : SState)

/-- after the load of the byte -/
def lp1 : SState := (symRun P 1 ssH).2.1
/-- `beqz a5` -/
def lpF0 (b : Bool) : Fact := ⟨.beq, (lp1 P ssH).reg 15, Term.const 0, b⟩
/-- the loop's exit -/
def lpE : SState := (symRun P 1 (addF (lp1 P ssH) (lpF0 P ssH true))).2.1
def lp2 : SState := (symRun P 1 (addF (lp1 P ssH) (lpF0 P ssH false))).2.1
/-- `bne a5, a4` -/
def lpF1 (b : Bool) : Fact := ⟨.bne, (lp2 P ssH).reg 15, (lp2 P ssH).reg 14, b⟩
/-- back at the head, without a `/` -/
def lpA : SState := (symRun P 2 (addF (lp2 P ssH) (lpF1 P ssH true))).2.1
/-- back at the head, after a `/` (stored the address) -/
def lpB : SState := (symRun P 4 (addF (lp2 P ssH) (lpF1 P ssH false))).2.1
def lpFA : List (Nat × Term) := [(6, jInc), (7, (lpA P ssH).reg 15), (8, Term.ofRef (.var 8))]
def lpFB : List (Nat × Term) :=
  [(6, jInc), (7, (lpB P ssH).reg 15), (8, ((lpB P ssH).mem.head?.map (·.val)).getD (Term.const 0))]

/-- the variables of the loop head -/
def argvVi : List VarInfo := entryVi ++ [⟨0, 2 ^ 21, 1⟩, ⟨0, 2 ^ 64 - 1, 1⟩, ⟨0, 2 ^ 64 - 1, 1⟩]

def argvLoopOk : Bool :=
  let r1 := symRun P 1 ssH
  let rE := symRun P 1 (addF (lp1 P ssH) (lpF0 P ssH true))
  let r2 := symRun P 1 (addF (lp1 P ssH) (lpF0 P ssH false))
  let rA := symRun P 2 (addF (lp2 P ssH) (lpF1 P ssH true))
  let rB := symRun P 4 (addF (lp2 P ssH) (lpF1 P ssH false))
  r1.1 == 1 && r1.2.2.isNone && rE.1 == 1 && rE.2.2.isNone && r2.1 == 1 && r2.2.2.isNone &&
  rA.1 == 2 && rA.2.2.isNone && rB.1 == 4 && rB.2.2.isNone &&
  (addF (lp1 P ssH) (lpF0 P ssH true)).wf && (addF (lp1 P ssH) (lpF0 P ssH false)).wf &&
  (addF (lp2 P ssH) (lpF1 P ssH true)).wf && (addF (lp2 P ssH) (lpF1 P ssH false)).wf &&
  resetOk (lpA P ssH) ssH (lpFA P ssH) && resetOk (lpB P ssH) ssH (lpFB P ssH) &&
  ssH.vi == argvVi && ssH.rf == [(strJ, stackTop - 2 ^ 22, stackTop - 1)] &&
  (lp1 P ssH).reg 15 == Term.ofRef (.atom ssH.defs.length) &&
  (lp1 P ssH).defs == ssH.defs ++ [Def.load 1 strJ]

end

theorem run_eq {r : Nat × SState × Option String} {k : Nat} (h1 : (r.1 == k) = true)
    (h2 : r.2.2.isNone = true) : r = (k, r.2.1, none) := by
  obtain ⟨a, b, c⟩ := r
  simp only [beq_iff_eq, Option.isNone_iff_eq_none] at h1 h2
  simp [h1, h2]

/-! ## Values -/

section
variable {cs : List Nat} {n : Nat} {L : Elf.Layout} {wi : WorldInput} {c : Choices}

/-- the address term, where variable 0 is `S` and variable 6 is `j` -/
theorem strJ_eval (hv : wi.Valid) {Γ : Ref → BitVec 64} (h0 : Γ (.var 0) = BitVec.ofNat 64 (Init.S wi))
    {j : Nat} (h6 : Γ (.var 6) = BitVec.ofNat 64 j) (hj : j ≤ Init.S wi) :
    strJ.eval Γ = BitVec.ofNat 64 (Init.strBase wi + j) := by
  have ⟨hS, _⟩ := Init.valid_bounds hv
  have hS' : Init.S wi < 2 ^ 64 := by omega
  have hstr : Init.strBase wi = stackTop - 16 - Init.S wi := rfl
  simp only [strJ, Term.eval_add, Term.eval_ofRef, strBaseTerm, tm_eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, h0, h6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS']
  rw [show ((stackTop : Int) - 16 + (-1 * (Init.S wi : Int) + 0)) = ((Init.strBase wi : Nat) : Int) by
    simp only [stackTop] at *; omega, BitVec.ofInt_natCast, BitVec.ofNat_add]

/-- The loop head's invariant at byte `j`. -/
def ArgvInv (cs : List Nat) (n : Nat) (L : Elf.Layout) (wi : WorldInput) (c : Choices) (P : Prog)
    (ssH : SState) (j : Nat) (s : State) (w : World) (M : Mem) : Prop :=
  j ≤ (argv0 wi).length ∧ ∃ ρ : Env, ρ.mem = (entryEnv (imgOf cs n L) wi c).mem ∧
    (∀ i < 6, ρ.var i = (entryEnv (imgOf cs n L) wi c).var i) ∧ ρ.var 6 = BitVec.ofNat 64 j ∧
    Sym P ρ ssH s w M

theorem entry_var0 (hv : wi.Valid) :
    (entryEnv (imgOf cs n L) wi c).var 0 = BitVec.ofNat 64 (Init.S wi) := rfl

/-- A reset to the loop head with variable 6 set to `j`. -/
theorem argv_reset (hv : wi.Valid) {P : Prog} {ssH ss : SState} {s : State} {w : World} {M : Mem}
    {ρ : Env} (hm : ρ.mem = (entryEnv (imgOf cs n L) wi c).mem)
    (hvar : ∀ i < 6, ρ.var i = (entryEnv (imgOf cs n L) wi c).var i)
    (h : Sym P ρ ss s w M) {u6 u7 u8 : Term} {j : Nat} (hj : j ≤ (argv0 wi).length)
    (hu : u6.eval (ss.Γ ρ) = BitVec.ofNat 64 j)
    (hok : resetOk ss ssH [(6, u6), (7, u7), (8, u8)] = true)
    (hvi : ssH.vi = argvVi) (hrf : ssH.rf = [(strJ, stackTop - 2 ^ 22, stackTop - 1)]) :
    ArgvInv cs n L wi c P ssH j s w M := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hS, _⟩ := Init.valid_bounds hv
  have hS0 := argv0_S wi
  have hstr : Init.strBase wi = stackTop - 16 - Init.S wi := rfl
  have lk : ∀ i, lookupF [(6, u6), (7, u7), (8, u8)] i =
      if i = 6 then some u6 else if i = 7 then some u7 else if i = 8 then some u8 else none := by
    intro i
    simp only [lookupF, List.lookup]
    by_cases h6 : i = 6
    · subst h6; simp
    by_cases h7 : i = 7
    · subst h7; simp
    by_cases h8 : i = 8
    · subst h8; simp
    have e6 : (i == 6) = false := by simp [h6]
    have e7 : (i == 7) = false := by simp [h7]
    have e8 : (i == 8) = false := by simp [h8]
    simp [e6, e7, e8, h6, h7, h8]
  have hρ0 : ∀ i, i ≠ 6 → i ≠ 7 → i ≠ 8 →
      (ρ.subst [(6, u6), (7, u7), (8, u8)] (ss.Γ ρ)).var i = ρ.var i := by
    intro i a b d; simp [Env.subst, lk, a, b, d]
  have hρ6 : (ρ.subst [(6, u6), (7, u7), (8, u8)] (ss.Γ ρ)).var 6 = BitVec.ofNat 64 j := by
    simp [Env.subst, lk, hu]
  refine ⟨hj, ρ.subst [(6, u6), (7, u7), (8, u8)] (ss.Γ ρ), hm, fun i hi => by rw [hρ0 i (by omega) (by omega) (by omega)]; exact hvar i hi, hρ6,
    hrs, hrel.reset hok ?_ ?_, hM⟩
  · intro i u v hl hv'
    rw [hvi] at hv'
    rw [lk] at hl
    by_cases h6 : i = 6
    · subst h6
      simp only [if_true, Option.some.injEq] at hl
      subst hl
      simp [argvVi, entryVi] at hv'
      subst hv'
      rw [hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.zero_le _, by show j ≤ 2 ^ 21; omega, Nat.mod_one _⟩
    by_cases h7 : i = 7
    · subst h7
      simp [argvVi, entryVi] at hv'
      subst hv'
      exact ⟨Nat.zero_le _, by show _ ≤ 2 ^ 64 - 1; have := (u.eval (ss.Γ ρ)).isLt; omega, Nat.mod_one _⟩
    by_cases h8 : i = 8
    · subst h8
      simp [argvVi, entryVi] at hv'
      subst hv'
      exact ⟨Nat.zero_le _, by show _ ≤ 2 ^ 64 - 1; have := (u.eval (ss.Γ ρ)).isLt; omega, Nat.mod_one _⟩
    simp [h6, h7, h8] at hl
  · intro f hf
    rw [hrf] at hf
    simp only [List.mem_singleton] at hf
    subst hf
    rw [Term.subst_eval]
    have g0 : substΓ [(6, u6), (7, u7), (8, u8)] (ss.Γ ρ) (.var 0) = BitVec.ofNat 64 (Init.S wi) := by
      simp only [substΓ, lk]
      simp only [show (0 : Nat) ≠ 6 from by decide, show (0 : Nat) ≠ 7 from by decide,
        show (0 : Nat) ≠ 8 from by decide, if_false]
      simp only [SState.Γ, gam]
      rw [hvar 0 (by decide)]; rfl
    have g6 : substΓ [(6, u6), (7, u7), (8, u8)] (ss.Γ ρ) (.var 6) = BitVec.ofNat 64 j := by
      simp only [substΓ, lk, if_true]; exact hu
    rw [strJ_eval hv g0 g6 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [stackTop] at *; omega)]
    simp only [stackTop] at *
    constructor <;> omega

/-- **The loop.** From the loop head at any byte, the machine reaches the loop's exit. -/
theorem argv_loop (hv : wi.Valid) {P : Prog} {ssH : SState} (hok : argvLoopOk P ssH = true) :
    ∀ m j s w pos M, (argv0 wi).length - j = m → ArgvInv cs n L wi c P ssH j s w M →
      Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ ∃ ρ', Sym P ρ' (lpE P ssH) s' w' M') := by
  have ⟨hS, _⟩ := Init.valid_bounds hv
  have hS0 := argv0_S wi
  simp only [argvLoopOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, hEa⟩, hEb⟩, h2a⟩, h2b⟩, hAa⟩, hAb⟩, hBa⟩, hBb⟩, wf0⟩, wf1⟩, wf2⟩, wf3⟩,
    okA⟩, okB⟩, hvi⟩, hrf⟩, hreg⟩, hdefs⟩ := hok
  have e1 : symRun P 1 ssH = (1, lp1 P ssH, none) := run_eq (by simpa using h1a) h1b
  have eE : symRun P 1 (addF (lp1 P ssH) (lpF0 P ssH true)) = (1, lpE P ssH, none) :=
    run_eq (by simpa using hEa) hEb
  have e2 : symRun P 1 (addF (lp1 P ssH) (lpF0 P ssH false)) = (1, lp2 P ssH, none) :=
    run_eq (by simpa using h2a) h2b
  have eA : symRun P 2 (addF (lp2 P ssH) (lpF1 P ssH true)) = (2, lpA P ssH, none) :=
    run_eq (by simpa using hAa) hAb
  have eB : symRun P 4 (addF (lp2 P ssH) (lpF1 P ssH false)) = (4, lpB P ssH, none) :=
    run_eq (by simpa using hBa) hBb
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro j s w pos M hm ⟨hj, ρ, hmem, hvar, h6, hsym⟩
  -- the load
  refine (Reaches.sym (c := c) (pos := pos) hsym e1).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, hs1⟩
  -- the byte
  have hB : ((lp1 P ssH).reg 15).eval ((lp1 P ssH).Γ ρ) =
      ((argv0 wi ++ [0])[j]'(by simp; omega)).toBitVec.setWidth 64 := by
    rw [hreg]
    simp only [Term.eval_ofRef, SState.Γ, gam, hdefs, vals_append]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [vals_length]; exact Nat.le_refl _)]
    simp only [vals_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Def.eval, readLE_one]
    have g0 : gam ρ (vals ρ ssH.defs) (.var 0) = BitVec.ofNat 64 (Init.S wi) := by
      simp only [gam]; rw [hvar 0 (by decide)]; rfl
    have g6 : gam ρ (vals ρ ssH.defs) (.var 6) = BitVec.ofNat 64 j := by simp only [gam]; exact h6
    rw [strJ_eval hv g0 g6 (by omega), hmem]
    show ((entryState (imgOf cs n L) wi c).mem _).setWidth 64 = _
    rw [stack_str c hv j (by omega)]
  -- `beqz`
  cases hb : evalBranch .beq (((lp1 P ssH).reg 15).eval ((lp1 P ssH).Γ ρ)) 0 with
  | true =>
    have hs1' : Sym P ρ (addF (lp1 P ssH) (lpF0 P ssH true)) s1 _ M1 :=
      ⟨hs1.1, hs1.2.1.addFact _ wf0 (by simpa [lpF0] using hb), hs1.2.2⟩
    exact (Reaches.sym hs1' eE).mono fun s' w' p' M' ⟨e1, e2, h⟩ => ⟨e1, e2, ρ, h⟩
  | false =>
    have hs1' : Sym P ρ (addF (lp1 P ssH) (lpF0 P ssH false)) s1 _ M1 :=
      ⟨hs1.1, hs1.2.1.addFact _ wf1 (by simpa [lpF0] using hb), hs1.2.2⟩
    -- not the terminating NUL
    have hjl : j < (argv0 wi).length := by
      rcases Nat.lt_or_ge j (argv0 wi).length with h' | h'
      · exact h'
      · exfalso
        have e : j = (argv0 wi).length := by omega
        subst e
        rw [hB] at hb
        simp [evalBranch] at hb
    refine (Reaches.sym hs1' e2).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, hs2⟩
    have hinc : ∀ ss : SState, jInc.eval (ss.Γ ρ) = BitVec.ofNat 64 (j + 1) := by
      intro ss
      simp only [jInc, Term.eval_addK, Term.eval_ofRef, SState.Γ, gam, h6, BitVec.ofNat_add]; rfl
    have next : ∀ (ss : SState) s' w' p' M' u7 u8, Sym P ρ ss s' w' M' →
        resetOk ss ssH [(6, jInc), (7, u7), (8, u8)] = true →
        Reaches c s' w' p' M' (fun s'' w'' pos' M'' => w'' = w' ∧ pos' = p' ∧
          ∃ ρ', Sym P ρ' (lpE P ssH) s'' w'' M'') := by
      intro ss s' w' p' M' u7 u8 hs hr
      exact ih ((argv0 wi).length - (j + 1)) (by omega) (j + 1) s' w' p' M' rfl
        (argv_reset hv hmem hvar hs (by omega) (hinc ss) hr hvi hrf)
    -- `bne`
    cases hb' : evalBranch .bne (((lp2 P ssH).reg 15).eval ((lp2 P ssH).Γ ρ))
        (((lp2 P ssH).reg 14).eval ((lp2 P ssH).Γ ρ)) with
    | true =>
      have hs2' : Sym P ρ (addF (lp2 P ssH) (lpF1 P ssH true)) s2 _ M2 :=
        ⟨hs2.1, hs2.2.1.addFact _ wf2 (by simpa [lpF1] using hb'), hs2.2.2⟩
      refine (Reaches.sym hs2' eA).trans ?_
      rintro s3 w3 p3 M3 ⟨rfl, rfl, hs3⟩
      exact next _ _ _ _ _ _ _ hs3 okA
    | false =>
      have hs2' : Sym P ρ (addF (lp2 P ssH) (lpF1 P ssH false)) s2 _ M2 :=
        ⟨hs2.1, hs2.2.1.addFact _ wf3 (by simpa [lpF1] using hb'), hs2.2.2⟩
      refine (Reaches.sym hs2' eB).trans ?_
      rintro s3 w3 p3 M3 ⟨rfl, rfl, hs3⟩
      exact next _ _ _ _ _ _ _ hs3 okB

end

end RV64.User.Env.SymExec
