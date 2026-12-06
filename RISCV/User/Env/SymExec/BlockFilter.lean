import RISCV.User.Env.SymExec.Filter
import RISCV.User.Env.SymExec.Exit

/-!
# Block filters from symbolic runs

`filter_correct` (`Filter.lean`) needs three facts about where runs go from three kinds of states.
This file derives them from checks on symbolic states, so that a proof for a particular program
only computes the checks.

* A **head** (`HeadAt`) is a symbolic state `H` at a `read(0, buf, count)`, at input position `ip`
  (the number of bytes of the current block already read): the outer loop head with `ip = 0`, and
  the inner one, part way through a block. `headOk` checks the three ways on from a head: end of
  input, then `exit_group(0)`; a short read, then the inner head; a read that completes the block,
  then the full state.
* The **full** state (`FullAt`) `FT` holds a block of 64 bytes, at input position 64. `fullOk`
  checks that its run writes 256 bytes, each a term over the 64 bytes of the block only
  (`closedOut`), and comes back to the outer head.

The output of a block is `outF ts d'`: the terms `ts` written, evaluated with the block as input.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-! ## The pending bytes -/

/-- the input bytes `0 .. p.length - 1` of `ρ` are `p` -/
def InBytes (ρ : Env) (p : List UInt8) : Prop :=
  ∀ j (h : j < p.length), (p[j]).toBitVec = inByte8 (gam ρ []) j

/-- an environment whose input is `p` -/
def inEnv (p : List UInt8) : Env where
  var i := if inBase ≤ i then ((p.getD (i - inBase) 0).toBitVec).setWidth 64 else 0
  mem _ := 0

theorem InBytes.inEnv (p : List UInt8) : InBytes (inEnv p) p := by
  intro j hj
  simp only [inByte8, gam, SymExec.inEnv, if_pos (Nat.le_add_right inBase j), Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := (p[j]).toBitVec.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## Terms over the block only -/

/-- `t` has no variables, and atoms below `N` only -/
def closedT (N : Nat) (t : Term) : Bool :=
  t.ts.all fun p => match p.1 with
    | .atom j => decide (j < N)
    | .var _ => false

/-- definition number `N`: no variables, no memory, input bytes at positions below 64 only -/
def closedD (N : Nat) : Def → Bool
  | .load _ _ => false
  | .inb a => a.ts.isEmpty && decide (a.k.toNat < 64)
  | d => d.args.all (closedT N)

/-- every definition and every written term is closed -/
def closedOut (ts : List Term) (d : List Def) : Bool :=
  ts.all (closedT d.length) && (List.range d.length).all fun i => match d[i]? with
    | some x => closedD i x
    | none => false

theorem closedT_eval {N : Nat} {t : Term} (h : closedT N t = true) {Γ Γ' : Ref → BitVec 64}
    (he : ∀ j, j < N → Γ (.atom j) = Γ' (.atom j)) : t.eval Γ = t.eval Γ' := by
  apply Term.eval_congr
  intro p hp
  have := List.all_eq_true.mp h p hp
  obtain ⟨r, c⟩ := p
  cases r with
  | var i => cases this
  | atom j => simp only [decide_eq_true_eq] at this; exact he j this

/-- the value of a closed definition depends on the input bytes below 64 only -/
theorem closedD_eval {N : Nat} {d : Def} (h : closedD N d = true) {ρ ρ' : Env} {vs : List (BitVec 64)}
    (hin : ∀ j, j < 64 → inByte8 (gam ρ []) j = inByte8 (gam ρ' []) j) :
    d.eval (gam ρ vs) ρ.mem = d.eval (gam ρ' vs) ρ'.mem := by
  have he : ∀ j, j < N → gam ρ vs (.atom j) = gam ρ' vs (.atom j) := fun _ _ => rfl
  have ha : ∀ t, closedT N t = true → t.eval (gam ρ vs) = t.eval (gam ρ' vs) :=
    fun t ht => closedT_eval ht he
  cases d with
  | load n a => cases h
  | inb a =>
    simp only [closedD, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨h0, hk⟩ := h
    have ea : ∀ Γ : Ref → BitVec 64, a.eval Γ = a.k := by
      intro Γ; obtain ⟨k, ts⟩ := a; dsimp only at h0; subst h0; simp [Term.eval, evalTs]
    simp only [Def.eval, ea, inByte]
    have : ∀ vs', inByte8 (gam ρ vs') a.k.toNat = inByte8 (gam ρ []) a.k.toNat := fun _ => rfl
    have : ∀ vs', inByte8 (gam ρ' vs') a.k.toNat = inByte8 (gam ρ' []) a.k.toNat := fun _ => rfl
    rw [show inByte8 (gam ρ vs) a.k.toNat = inByte8 (gam ρ' vs) a.k.toNat from hin _ hk]
  | op o a b =>
    simp only [closedD, Def.args, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    simp only [Def.eval, ha a h.1, ha b h.2]
  | opImm o imm a =>
    simp only [closedD, Def.args, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [Def.eval, ha a h]
  | sh o s a =>
    simp only [closedD, Def.args, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [Def.eval, ha a h]
  | shW o s a =>
    simp only [closedD, Def.args, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [Def.eval, ha a h]
  | un o a =>
    simp only [closedD, Def.args, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [Def.eval, ha a h]
  | extract off bits a =>
    simp only [closedD, Def.args, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [Def.eval, ha a h]
  | sext bits a =>
    simp only [closedD, Def.args, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [Def.eval, ha a h]

theorem closed_vals {ρ ρ' : Env} (hin : ∀ j, j < 64 → inByte8 (gam ρ []) j = inByte8 (gam ρ' []) j) :
    ∀ (ds : List Def) (vs : List (BitVec 64)),
      (∀ i (hi : i < ds.length), closedD (vs.length + i) ds[i] = true) →
      ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs =
        ds.foldl (fun vs d => vs ++ [d.eval (gam ρ' vs) ρ'.mem]) vs
  | [], _, _ => rfl
  | d :: ds, vs, h => by
    simp only [List.foldl_cons]
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [closedD_eval h0 hin]
    apply closed_vals hin ds
    intro i hi
    have := h (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at this ⊢
    rwa [show vs.length + 1 + i = vs.length + (i + 1) by omega]

/-- the output of a block: the terms `ts` with definitions `d`, on input `p` -/
def outF (ts : List Term) (d : List Def) (p : List UInt8) : List UInt8 :=
  ts.map fun t => (t.eval (gam (inEnv p) (vals (inEnv p) d))).toNat.toUInt8

theorem outF_eq {ts : List Term} {d : List Def} (h : closedOut ts d = true) {ρ : Env} {p : List UInt8}
    (hl : p.length = 64) (hp : InBytes ρ p) :
    ts.map (fun t => (t.eval (gam ρ (vals ρ d))).toNat.toUInt8) = outF ts d p := by
  simp only [closedOut, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hts, hd⟩ := h
  have hin : ∀ j, j < 64 → inByte8 (gam ρ []) j = inByte8 (gam (inEnv p) []) j := by
    intro j hj
    rw [← hp j (by omega), ← InBytes.inEnv p j (by omega)]
  have hv : vals ρ d = vals (inEnv p) d := by
    apply closed_vals hin d []
    intro i hi
    have := hd i hi
    rw [List.getElem?_eq_getElem hi] at this
    simpa using this
  unfold outF
  apply List.map_congr_left
  intro t ht
  rw [hv]
  have := closedT_eval (hts t ht) (Γ := gam ρ (vals (inEnv p) d))
    (Γ' := gam (inEnv p) (vals (inEnv p) d)) (fun _ _ => rfl)
  rw [this]

/-! ## Symbolic states with input: facts, resets -/

theorem SymIO.addFact {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State} {w : World}
    {M : Mem} (h : SymIO P ρ ss ipos s w M) (f : Fact) (hwf : (addF ss f).wf = true)
    (hf : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res) :
    SymIO P ρ (addF ss f) ipos s w M := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, hiw, hst⟩ := h
  exact ⟨⟨hrs, hrel.addFact f hwf hf, hM⟩, h0, h1, hiw, hst⟩

/-- a branch either way: one of `f` and its negation holds -/
theorem SymIO.split {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State} {w : World}
    {M : Mem} (h : SymIO P ρ ss ipos s w M) (f : Fact) (ht : (addF ss f).wf = true)
    (hf : (addF ss { f with res := !f.res }).wf = true) :
    SymIO P ρ (addF ss f) ipos s w M ∨ SymIO P ρ (addF ss { f with res := !f.res }) ipos s w M := by
  by_cases e : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res
  · exact Or.inl (h.addFact f ht e)
  · refine Or.inr (h.addFact _ hf ?_)
    dsimp only
    cases hb : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) <;>
      cases hr : f.res <;> simp_all

theorem inByte8_envSubst {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64}
    (hF : F.all (·.1 < inBase) = true) (j : Nat) :
    inByte8 (gam (ρ.subst F Γ) []) j = inByte8 (gam ρ []) j := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  simp only [inByte8, gam, Env.subst]
  rw [lookupF_none (fun p hp => by have := hF p hp; omega)]

/-- the pending bytes after a read of `n` bytes -/
theorem InBytes.read {ρ ρ' : Env} {p : List UInt8} {w : World} {ip : Term} {n : Nat}
    (hin : InBytes ρ p) (hst : StdinRel ρ ip w) (hlen : (ip.eval (gam ρ [])).toNat = p.length)
    (hn : n ≤ w.stdin.length) (h' : ∀ j, inByte8 (gam ρ' []) j = inByte8 (gam ρ []) j) :
    InBytes ρ' (p ++ w.stdin.take n) := by
  intro j hj
  rw [h']
  by_cases hjp : j < p.length
  · rw [List.getElem_append_left hjp]; exact hin j hjp
  · simp only [List.length_append, List.length_take] at hj
    rw [List.getElem_append_right (by omega), List.getElem_take]
    rw [hst (j - p.length) (by omega), hlen]
    congr 1; omega

/-! ## Heads -/

/-- a head: `H` at input position `ip`, the bytes of the block before it pending -/
def HeadAt (P : Prog) (H : SState) (ip : Term) (s : State) (w : World) (_pos : Nat) (M : Mem)
    (p : List UInt8) : Prop :=
  ∃ ρ, SymIO P ρ H ip s w M ∧ (ip.eval (gam ρ [])).toNat = p.length ∧ InBytes ρ p

/-- the full state: `FT` at input position 64, the block pending -/
def FullAt (P : Prog) (FT : SState) (s : State) (w : World) (_pos : Nat) (M : Mem)
    (p : List UInt8) : Prop :=
  ∃ ρ, SymIO P ρ FT (Term.const 64) s w M ∧ p.length = 64 ∧ InBytes ρ p

/-! ## Runs in segments -/

/-- `b` is reached from `a` by runs of the executor (a proof gives the states in between, so that
the kernel checks each run on its own) -/
inductive SymPath (P : Prog) : SState → SState → Prop
  | refl (a : SState) : SymPath P a a
  | step {a m b : SState} {k n : Nat} {why : Option String} (h : symRun P k a = (n, m, why))
      (rest : SymPath P m b) : SymPath P a b

theorem SymIO.path {c : Choices} {P : Prog} {ρ : Env} {a b : SState} {ipos : Term} {s : State}
    {w : World} {pos : Nat} {M : Mem} (h : SymIO P ρ a ipos s w M) (hp : SymPath P a b) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ SymIO P ρ b ipos s' w' M') := by
  induction hp generalizing s M with
  | refl => exact Reaches.refl ⟨rfl, rfl, h⟩
  | step hr _ ih =>
    refine (Reaches.symIO (c := c) (pos := pos) h hr).trans ?_
    rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
    exact ih h1

/-! ## Heads -/

/-- what a proof gives for a head: the fact that holds after a short read, the reset to the inner
head, the term the full branch fixes to 64, the reset to the full state, and the states reached at
the end of the input (`E`), after a read (`X`, at the branch on the bytes pending) and after a
short read (`C0`) -/
structure HeadCert where
  H : SState
  ip : Term
  br : Fact
  FC : List (Nat × Term)
  pinT : Term
  FF : List (Nat × Term)
  E : SState
  X : SState
  C0 : SState

namespace HeadCert
variable (h : HeadCert)
/-- the variable of the number of bytes read -/
def r : Nat := h.H.vi.length
/-- the input position after the read -/
def ip' : Term := h.ip.add (Term.ofRef (.var h.r))
def C : SState := h.C0.normMem
def Y : SState := addF h.X { h.br with res := !h.br.res }
def pin : Term := pinTerm h.pinT 64 h.r
def Fp : SState := (h.Y.substV [(h.r, h.pin)]).normMem
/-- the runs a proof shows -/
def Paths (Q : Prog) : Prop :=
  SymPath Q (h.H.afterCallIn 0 0) h.E ∧ SymPath Q (h.H.afterRead h.ip 64) h.X ∧
  SymPath Q (addF h.X h.br) h.C0
end HeadCert

/-- the checks for a head, with `HI` at `ipI` the inner head and `FT` the full state -/
def headOk (Q : Prog) (h : HeadCert) (HI : SState) (ipI : Term) (FT : SState) : Bool :=
  isEcall Q h.H && readOk Q h.H h.ip 64 && (h.H.afterRead h.ip 64).wf && h.H.afterCall.wf &&
  (match natRange h.H.vi h.H.defs h.ip with | some (_, hi) => decide (hi < 64) | none => false) &&
  -- end of input: exit_group(0)
  isEcall Q h.E && h.E.reg 17 == Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) &&
  h.E.reg 10 == Term.const 0 &&
  -- a short read: to the inner head
  (addF h.X h.br).wf && h.Y.wf && h.C.wf &&
  resetOk h.C HI h.FC && envFits h.C HI h.FC && rfFits h.C HI h.FC &&
  ipI.wf 0 && (ipI.subst h.FC).same h.ip' &&
  -- the block complete: to the full state
  h.pinT.same h.ip' && pinOk h.Y h.ip' h.r h.pinT 64 && h.Fp.wf &&
  resetOk h.Fp FT h.FF && envFits h.Fp FT h.FF && rfFits h.Fp FT h.FF &&
  ((Term.const 64).subst h.FF).same (h.ip'.subst [(h.r, h.pin)])

theorem toNat_add_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- **From a head**, a run exits at the end of the input, or reads and reaches the inner head or
the full state. -/
theorem head_moves {c : Choices} {Q : Prog} {h : HeadCert} {HI : SState} {ipI : Term} {FT : SState}
    (hok : headOk Q h HI ipI FT = true) (hp : h.Paths Q) {s : State} {w : World} {pos : Nat} {M : Mem}
    {p : List UInt8} (hh : HeadAt Q h.H h.ip s w pos M p) :
    Reaches c s w pos M (Moves c (HeadAt Q HI ipI) (FullAt Q FT) w p) := by
  simp only [headOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩, c22⟩, c23⟩ := hok
  obtain ⟨ρ, hs, hlen, hin⟩ := hh
  have hrel := hs.1.2.1
  have hiw := hs.2.2.2.1
  have hst := hs.2.2.2.2
  -- fewer than 64 bytes pending
  have hp64 : p.length < 64 := by
    revert c5; split
    · rename_i lo hi hr
      intro c5
      simp only [decide_eq_true_eq] at c5
      have := (natRange_sound (boundsOk ρ h.H.vi h.H.defs hrel.env) hr).2
      rw [Term.eval_wf0 hiw] at this
      omega
    · intro c5; cases c5
  refine (Reaches.readStdin (c := c) (pos := pos) hs (symStep_of_isEcall c1) c2 c3 c4).trans ?_
  rintro s1 w1 pos1 M1 ⟨hos, hout, herr, ⟨he, ρ1, hs1⟩ | ⟨hne, ρ1, hs1, hdrop, hr1, hrle, hrhi, hipe, hinb⟩⟩
  · -- end of input
    refine (hs1.path (c := c) (pos := pos1) hp.1).mono ?_
    rintro s2 w2 pos2 M2 ⟨rfl, rfl, hs2⟩
    refine ⟨hos, herr, hout, Or.inl ⟨?_, ?_⟩⟩
    · intro fuel
      have := exit_done (c := c) (pos := pos2) hs2.1 (symStep_of_isEcall c6) (eq_of_beq c7)
        (eq_of_beq c8) fuel
      simpa using this
    · rw [he, List.append_nil]; exact hp64
  · -- a read of `n` bytes
    generalize hn : (ρ1.var h.H.vi.length).toNat = n at *
    have hlt : w1.stdin.length < w.stdin.length := by
      rw [hdrop, List.length_drop]
      have := List.length_pos_iff.mpr hne
      omega
    have happ : (p ++ w.stdin.take n) ++ w1.stdin = p ++ w.stdin := by
      rw [hdrop, List.append_assoc, List.take_append_drop]
    have hlen' : (p ++ w.stdin.take n).length = p.length + n := by
      simp only [List.length_append, List.length_take]; omega
    -- the input position after the read, in any state of this run
    have hip' : ∀ (ss : SState), (h.ip'.eval (ss.Γ ρ1)).toNat = p.length + n := by
      intro ss
      simp only [HeadCert.ip', HeadCert.r, Term.eval_add, Term.eval_ofRef, SState.Γ, gam]
      rw [Term.eval_wf0 hiw ρ1, hipe]
      rw [toNat_add_small (by rw [hlen, hn]; omega), hlen, hn]
    refine (hs1.path (c := c) (pos := pos1) hp.2.1).trans ?_
    rintro s2 w2 pos2 M2 ⟨rfl, rfl, hs2⟩
    rcases hs2.split h.br c9 c10 with hsT | hsF
    · -- short: to the inner head
      refine (hsT.path (c := c) hp.2.2).mono ?_
      rintro s3 w3 pos3 M3 ⟨rfl, rfl, hs3⟩
      have hs4 := hs3.normMem c11
      have hs5 := hs4.reset c12 (Rel.envFits hs4.1.2.1 c13) (Rel.rfFits hs4.1.2.1 c14) c15 c16
      refine ⟨hos, herr, hout, Or.inr ⟨hlt, _, happ, Or.inl ⟨_, hs5, ?_, ?_⟩⟩⟩
      · rw [subst_eval_wf0 (fun _ => rfl) c15, Term.same_eval c16, hip', hlen']
      · exact hin.read hst hlen (by omega) (fun j => by
          rw [inByte8_envSubst (resetOk_inBase c12), hinb])
    · -- the block complete: to the full state
      have hP := hsF.pin c18
      have hN := hP.normMem c19
      have hR := hN.reset c20 (Rel.envFits hN.1.2.1 c21) (Rel.rfFits hN.1.2.1 c22)
        (by simp [Term.const, Term.wf]) c23
      refine Reaches.refl ⟨hos, herr, hout, Or.inr ⟨hlt, _, happ, Or.inr ⟨_, hR, ?_, ?_⟩⟩⟩
      · -- the facts fix the position to 64
        simp only [pinOk, Bool.and_eq_true, beq_iff_eq] at c18
        have hT := factRange_sound (boundsOk ρ1 _ _ hsF.1.2.1.env) hsF.1.2.1.facts c18.1.1
        have e : ∀ vs, (h.ip'.eval (gam ρ1 vs)).toNat = p.length + n := by
          intro vs
          simp only [HeadCert.ip', HeadCert.r, Term.eval_add, Term.eval_ofRef, gam]
          rw [Term.eval_wf0 hiw ρ1, hipe]
          rw [toNat_add_small (by rw [hlen, hn]; omega), hlen, hn]
        rw [Term.same_eval c17, e] at hT
        rw [hlen']
        have e64 : (64 : BitVec 64).toNat = 64 := rfl
        rw [e64] at hT; omega
      · exact hin.read hst hlen (by omega) (fun j => by
          rw [inByte8_envSubst (resetOk_inBase c20), hinb])

/-! ## The full state -/

theorem Prog.restrict_restrict (P : Prog) (ro : List (Nat × Nat)) :
    (P.restrict ro).restrict ro = P.restrict ro := by
  simp only [Prog.restrict]
  congr 1
  funext a
  split <;> simp_all

/-- what a proof gives for the full state: the states at the `write` and back at the `read`, and
the terms written with their definitions -/
structure FullCert where
  W : SState
  ts : List Term
  defs : List Def
  Z : SState

/-- the runs a proof shows -/
def FullCert.Paths (Q : Prog) (FT : SState) (f : FullCert) : Prop :=
  SymPath Q FT f.W ∧ SymPath Q (f.W.afterWrite 256 f.defs) f.Z

/-- the checks for the full state `FT`: its run writes the block's 256 bytes, closed terms, and
comes back to the head `HO` by the rebase `FZ` -/
def fullOk (Q : Prog) (ro : List (Nat × Nat)) (HO : SState) (f : FullCert) (FZ : List (Nat × Term)) :
    Bool :=
  isEcall Q f.W && writeOk Q f.W 256 &&
  decide (readOut Q f.W.vi f.W.mem (f.W.reg 11) 256 f.W.defs = some (f.ts, f.defs)) &&
  (f.W.afterWrite 256 f.defs).wf &&
  rebaseOk Q ro f.Z HO FZ && envFits f.Z HO FZ && rfFits f.Z HO FZ && closedOut f.ts f.defs

/-- **From the full state**, a run writes the output of the block and comes back to the outer
head, nothing pending. -/
theorem full_step {c : Choices} {P : Prog} {ro : List (Nat × Nat)} {HO FT : SState} {f : FullCert}
    {FZ : List (Nat × Term)} (hok : fullOk (P.restrict ro) ro HO f FZ = true)
    (hp : f.Paths (P.restrict ro) FT) {s : State}
    {w : World} {pos : Nat} {M : Mem} {p : List UInt8} (hf : FullAt (P.restrict ro) FT s w pos M p) :
    Reaches c s w pos M (fun s' w' pos' M' => w'.os = w.os ∧ w'.err = w.err ∧ w'.stdin = w.stdin ∧
      w'.out = w.out ++ outF f.ts f.defs p ∧
      p.length = 64 ∧ HeadAt (P.restrict ro) HO (Term.const 0) s' w' pos' M' []) := by
  simp only [fullOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hok
  obtain ⟨ρ, hs, hl, hin⟩ := hf
  generalize hQ : P.restrict ro = Q at *
  refine (hs.path (c := c) hp.1).trans ?_
  rintro s1 w1 pos1 M1 ⟨rfl, rfl, hs1⟩
  refine (Reaches.writeStdout (c := c) hs1 (symStep_of_isEcall c1) c2 c3 c4).trans ?_
  rintro s2 w2 pos2 M2 ⟨hos, herr, hin2, hout, hs2⟩
  refine (hs2.path (c := c) hp.2).mono ?_
  rintro s3 w3 pos3 M3 ⟨rfl, rfl, hs3⟩
  have hR := SymIO.rebase (k := 64) (ro := ro) hs3 (by decide) c5 (Rel.envFits hs3.1.2.1 c6)
    (Rel.rfFits hs3.1.2.1 c7)
  rw [← hQ, Prog.restrict_restrict, hQ] at hR
  refine ⟨hos, herr, hin2, ?_, hl, _, hR, by simp, fun j hj => by simp at hj⟩
  rw [hout, ← outF_eq c8 hl hin]
  rfl

/-! ## The whole loop -/

/-- **A block filter from symbolic checks.** With `hO` the outer head (at input position 0) and
`hI` the inner one, from the outer head with nothing pending a run exits, having written the
output of every full block of the input. -/
theorem block_filter {c : Choices} {P : Prog} {ro : List (Nat × Nat)} {hO hI : HeadCert}
    {FT : SState} {f : FullCert} {FZ : List (Nat × Term)}
    (h0 : hO.ip = Term.const 0)
    (ho : headOk (P.restrict ro) hO hI.H hI.ip FT = true) (po : hO.Paths (P.restrict ro))
    (hi : headOk (P.restrict ro) hI hI.H hI.ip FT = true) (pi : hI.Paths (P.restrict ro))
    (hf : fullOk (P.restrict ro) ro hO.H f FZ = true) (pf : f.Paths (P.restrict ro) FT)
    {s : State} {w : World} {pos : Nat} {M : Mem}
    (hs : HeadAt (P.restrict ro) hO.H (Term.const 0) s w pos M []) :
    Reaches c s w pos M (fun s' w' pos' M' => Exits c s' w' pos' M' ∧ w'.os = w.os ∧ w'.err = w.err ∧
      w'.out = w.out ++ blocksOut (outF f.ts f.defs) w.stdin) := by
  rw [← h0] at hs
  have hf' := fun s w pos M p (h : FullAt (P.restrict ro) FT s w pos M p) => full_step (c := c) hf pf h
  rw [← h0] at hf'
  exact filter_correct c _ (HeadAt (P.restrict ro) hO.H hO.ip) (HeadAt (P.restrict ro) hI.H hI.ip)
    (FullAt (P.restrict ro) FT) (fun _ _ _ _ _ h => head_moves ho po h)
    (fun _ _ _ _ _ h => head_moves hi pi h) hf' s w pos M hs

end RV64.User.Env.SymExec
