import RISCV.User.Env.SymExec.Exit
import RISCV.User.Env.Memory

/-!
# Standard input and output

A program that reads its standard input sees bytes it does not know. The executor names them:
input byte `i` is variable `inBase + i` (`inByte8`), and a `read` from standard input becomes an
input block, an entry of the memory that holds input bytes (`Wr.blk`).

`SymIO` adds to `Sym` what a run with input needs: standard input and output are still the
standard streams, and the bytes left on standard input are the input variables from position
`ipos` on. The input variables enter late: as long as nothing in a symbolic state names them,
the environment may be given any values for them (`Rel.withInput`), so they are set to the
world's standard input just before the first read (`SymIO.install`).
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-! ## Giving the input variables values -/

/-- `ρ` with input byte `i` equal to byte `i` of `bs` (0 past its end) -/
def Env.withInput (ρ : Env) (bs : List UInt8) : Env where
  var i := if inBase ≤ i then (bs.getD (i - inBase) 0).toBitVec.setWidth 64 else ρ.var i
  mem := ρ.mem

/-- the term names no input variable -/
def Term.lowVars (t : Term) : Bool := t.ts.all fun p => match p.1 with
  | .var i => decide (i < inBase)
  | .atom _ => true

def Def.lowVars (d : Def) : Bool := d.args.all (·.lowVars) && match d with
  | .inb _ => false
  | _ => true

/-- nothing in the state names an input variable -/
def SState.inputFree (ss : SState) : Bool :=
  ss.defs.all (·.lowVars) && ss.regs.all (·.lowVars) &&
  ss.mem.all (fun w => w.addr.lowVars && w.val.lowVars && w.blk.isNone) &&
  ss.facts.all (fun f => f.a.lowVars && f.b.lowVars) && ss.al.all (·.lowVars) &&
  ss.rf.all (·.1.lowVars) && decide (ss.vi.length ≤ inBase)

theorem Term.eval_withInput {ρ : Env} {bs : List UInt8} {t : Term} (h : t.lowVars = true)
    (vs : List (BitVec 64)) : t.eval (gam (ρ.withInput bs) vs) = t.eval (gam ρ vs) := by
  apply Term.eval_congr
  intro p hp
  simp only [Term.lowVars, List.all_eq_true] at h
  have := h p hp
  rcases p with ⟨r, c⟩
  cases r with
  | var i =>
    simp only [decide_eq_true_eq] at this
    simp only [gam, Env.withInput, if_neg (Nat.not_le.mpr this)]
  | atom j => rfl

theorem Def.eval_withInput {ρ : Env} {bs : List UInt8} {d : Def} (h : d.lowVars = true)
    (vs : List (BitVec 64)) : d.eval (gam (ρ.withInput bs) vs) (ρ.withInput bs).mem = d.eval (gam ρ vs) ρ.mem := by
  simp only [Def.lowVars, Bool.and_eq_true, List.all_eq_true] at h
  have h1 : ∀ t ∈ d.args, t.eval (gam (ρ.withInput bs) vs) = t.eval (gam ρ vs) :=
    fun t ht => Term.eval_withInput (h.1 t ht) vs
  have hm : (ρ.withInput bs).mem = ρ.mem := rfl
  rw [hm]
  cases d <;> simp only [Def.args, List.mem_cons, forall_eq_or_imp,
    forall_eq, List.not_mem_nil, or_false] at h1 <;> simp only [Def.eval] <;>
    (try rw [h1.1, h1.2]) <;> (try rw [h1])
  exact absurd h.2 (by simp)

theorem vals_withInput {ρ : Env} {bs : List UInt8} {defs : List Def}
    (h : defs.all (·.lowVars) = true) : vals (ρ.withInput bs) defs = vals ρ defs := by
  simp only [List.all_eq_true] at h
  have key : ∀ (ds : List Def), (∀ d ∈ ds, d.lowVars = true) → ∀ vs : List (BitVec 64),
      ds.foldl (fun vs d => vs ++ [d.eval (gam (ρ.withInput bs) vs) (ρ.withInput bs).mem]) vs =
        ds.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs := by
    intro ds
    induction ds with
    | nil => intro _ _; rfl
    | cons d ds ih =>
      intro hd vs
      simp only [List.foldl_cons]
      rw [Def.eval_withInput (hd d (List.mem_cons_self ..)) vs]
      exact ih (fun d' h' => hd d' (List.mem_cons_of_mem _ h')) _
  exact key defs h []

/-- **Input.** A state that names no input variable stays related when the input variables get
other values. -/
theorem Rel.withInput {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s)
    (hf : ss.inputFree = true) (bs : List UInt8) : Rel P (ρ.withInput bs) ss s := by
  simp only [SState.inputFree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨hd, hr⟩, hm⟩, hfa⟩, ha⟩, hrf⟩, hvi⟩ := hf
  have hd' : ss.defs.all (·.lowVars) = true := List.all_eq_true.mpr hd
  have ev : ∀ t : Term, t.lowVars = true →
      t.eval (ss.Γ (ρ.withInput bs)) = t.eval (ss.Γ ρ) := by
    intro t ht
    simp only [SState.Γ]
    rw [vals_withInput hd']
    exact Term.eval_withInput ht _
  refine ⟨h.wf, ?_, h.known, h.pc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    have hi : i < ss.vi.length := by
      rcases Nat.lt_or_ge i ss.vi.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hv; cases hv
    simp only [Env.withInput, if_neg (show ¬ inBase ≤ i by omega)]
    exact h.env i v hv
  · intro r
    rw [h.regs r]
    symm; apply ev
    simp only [SState.reg]
    split
    · rfl
    · rw [List.getD_eq_getElem?_getD]
      cases e : ss.regs[r.toNat]? with
      | none => rfl
      | some t => exact hr t (List.mem_of_getElem? e)
  · rw [h.mem]
    show _ = evalMem _ ρ.mem ss.mem
    have key : ∀ ws : List Wr, (∀ w ∈ ws, ((w.addr.lowVars = true ∧ w.val.lowVars = true) ∧
        w.blk.isNone = true)) →
        evalMem (ss.Γ (ρ.withInput bs)) ρ.mem ws = evalMem (ss.Γ ρ) ρ.mem ws := by
      intro ws
      induction ws with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hw
        have h1 := hw w (List.mem_cons_self ..)
        rw [evalMem_cons', evalMem_cons', ih (fun w' h' => hw w' (List.mem_cons_of_mem _ h'))]
        have hk : w.blk = none := by simpa using h1.2
        apply Wr.layer_eq (w := w) (w' := w) _ (ev _ h1.1.1) rfl (ev _ h1.1.2)
        · rw [hk]; trivial
        · intro hs; rw [hk] at hs; cases hs
    exact (key ss.mem hm).symm
  · intro f hf
    rw [ev _ (hfa f hf).1, ev _ (hfa f hf).2]
    exact h.facts f hf
  · intro t ht
    rw [ev _ (ha t ht)]
    exact h.al t ht
  · intro f hf
    rw [ev _ (hrf f hf)]
    exact h.rf f hf

/-! ## Runs with input -/

/-- The bytes left on standard input are the input variables of `ρ` from position `ipos` on. -/
def StdinRel (ρ : Env) (ipos : Term) (w : World) : Prop :=
  ∀ i (h : i < w.stdin.length),
    (w.stdin[i]).toBitVec = inByte8 (gam ρ []) ((ipos.eval (gam ρ [])).toNat + i)

/-- A symbolic state of a run with input: `ipos` (a term without atoms) is the position in the
input of the next byte to read. -/
def SymIO (P : Prog) (ρ : Env) (ss : SState) (ipos : Term) (s : State) (w : World) (M : Mem) : Prop :=
  Sym P ρ ss s w M ∧ w.isStream 0 = true ∧ w.isStream 1 = true ∧ ipos.wf 0 = true ∧ StdinRel ρ ipos w

theorem Term.eval_wf0 {t : Term} (h : t.wf 0 = true) (ρ : Env) (vs : List (BitVec 64)) :
    t.eval (gam ρ vs) = t.eval (gam ρ []) := by
  have := Term.eval_append ρ [] vs (t := t) (by simpa using h)
  simpa using this

/-- Before the first read: the input variables become the bytes of standard input. -/
theorem SymIO.install {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) (h0 : w.isStream 0 = true) (h1 : w.isStream 1 = true)
    (hf : ss.inputFree = true) : SymIO P (ρ.withInput w.stdin) ss (Term.const 0) s w M := by
  obtain ⟨hrs, hrel, hM⟩ := h
  refine ⟨⟨hrs, hrel.withInput hf _, hM⟩, h0, h1, by simp, ?_⟩
  intro i hi
  show _ = ((ρ.withInput w.stdin).var
    (inBase + (((Term.const 0).eval (gam (ρ.withInput w.stdin) [])).toNat + i))).setWidth 8
  rw [Term.eval_const, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.zero_add]
  simp only [Env.withInput, if_pos (Nat.le_add_right inBase i), Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have := (w.stdin[i]).toBitVec.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem Reaches.symIO {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State}
    {w : World} {pos : Nat} {M : Mem} (h : SymIO P ρ ss ipos s w M) {k n : Nat} {ss' : SState}
    {why : Option String} (hr : symRun P k ss = (n, ss', why)) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ SymIO P ρ ss' ipos s' w' M') := by
  obtain ⟨hs, h0, h1, hi, hst⟩ := h
  exact (Reaches.sym (c := c) (pos := pos) hs hr).mono fun s' w' pos' M' ⟨e1, e2, h'⟩ => by
    subst e1; exact ⟨rfl, e2, h', h0, h1, hi, hst⟩

/-! ## Changing a related state in place -/

theorem State.mem_setX (s : State) (r : BitVec 5) (v : BitVec 64) (X : BitVec 64 → BitVec 8) :
    { ({ s with mem := X } : State).setX r v with pc := s.pc + 4 } =
      { ({ s.setX r v with pc := s.pc + 4 } : State) with mem := X } := by
  unfold State.setX; split <;> rfl

theorem getX_mem (s : State) (X : BitVec 64 → BitVec 8) (r : BitVec 5) :
    ({ s with mem := X } : State).getX r = s.getX r := by
  unfold State.getX; split <;> rfl

theorem Rel.modify {P : Prog} {ρ : Env} {ss ss' : SState} {s : State} (h : Rel P ρ ss s)
    (hwf : ss'.wf = true) (henv : EnvOk ρ ss'.vi) (hd : ss'.defs = ss.defs) (hpc : ss'.pc = ss.pc)
    (hregs : ss'.regs = ss.regs) (hal : ss'.al = ss.al) (hrf : ss'.rf = ss.rf)
    (hfa : ∀ f ∈ ss'.facts, evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res)
    {X : BitVec 64 → BitVec 8} (hmem : X = evalMem (ss.Γ ρ) ρ.mem ss'.mem) :
    Rel P ρ ss' { s with mem := X } := by
  have hΓ : ss'.Γ ρ = ss.Γ ρ := by simp only [SState.Γ, hd]
  refine ⟨hwf, henv, h.known, by rw [hpc]; exact h.pc, ?_, by rw [hΓ]; exact hmem, ?_, ?_, ?_⟩
  · intro r; rw [getX_mem, h.regs r, hΓ]; simp only [SState.reg, hregs]
  · intro f hf; rw [hΓ]; exact hfa f hf
  · intro t ht; rw [hΓ]; rw [hal] at ht; exact h.al t ht
  · intro f hf; rw [hΓ]; rw [hrf] at hf; exact h.rf f hf

theorem inRegions_mono {rs : List Region} {perm : Region → Bool} {a n m : Nat}
    (h : SysM.inRegions rs perm a n = true) (hm : m ≤ n) : SysM.inRegions rs perm a m = true := by
  unfold SysM.inRegions at *
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at *
  rcases h with h | ⟨h1, h2⟩
  · left; omega
  · by_cases m0 : m = 0
    · left; exact m0
    right
    refine ⟨by omega, ?_⟩
    have key : ∀ fuel p, SysM.inRegions.go rs perm a n fuel p = true →
        SysM.inRegions.go rs perm a m fuel p = true := by
      intro fuel
      induction fuel with
      | zero => intro p h; simp [SysM.inRegions.go] at h
      | succ f ih =>
        intro p h
        unfold SysM.inRegions.go at h ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        rcases h with h | h
        · left; omega
        · right
          split at h
          · exact ih _ h
          · cases h
    exact key _ _ h2

/-- The memory table after a read of `bs` at `a`, byte by byte. -/
theorem writeAll_read (M : Mem) (a : BitVec 64) (bs : ByteSeq) (hl : bs.length ≤ 2 ^ 64) (b : BitVec 64) :
    (M.writeAll a.toNat bs).read b =
      if h : (b - a).toNat < bs.length then (bs[(b - a).toNat]'h).toBitVec else M.read b := by
  rw [writeAll_eq]
  split
  · rename_i h
    have e : b = BitVec.ofNat 64 (a.toNat + (b - a).toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_sub]
      have := a.isLt; have := b.isLt
      by_cases hab : a.toNat ≤ b.toNat
      · rw [show 2 ^ 64 - a.toNat + b.toNat = 2 ^ 64 + (b.toNat - a.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (a := 2 ^ 64 - a.toNat + b.toNat) (by omega)]
        rw [show a.toNat + (2 ^ 64 - a.toNat + b.toNat) = 2 ^ 64 + b.toNat by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    conv => lhs; rw [e]
    exact writeList_read_in bs hl M a.toNat _ h
  · rename_i h
    apply writeList_read_out
    intro i hi e
    apply h
    have : b - a = BitVec.ofNat 64 i := by rw [← e]; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi

/-! ## `read` from standard input -/

/-- the state after a system call that sets `a0` to a new variable in `[lo, hi]` -/
def SState.afterCallIn (ss : SState) (lo hi : Nat) : SState :=
  { ss.afterCall with vi := ss.vi ++ [⟨lo, hi, 1⟩] }

/-- the state after a `read` of the new variable `n` bytes at `a1` from position `ipos` of the
input: `n` is at most the count (`a2`), and the bytes read are an input block -/
def SState.afterRead (ss : SState) (ipos : Term) (hi : Nat) : SState :=
  let n := Term.ofRef (.var ss.vi.length)
  { ss.afterCallIn 1 hi with
    mem := ⟨ss.reg 11, 0, Term.const 0, some (n, ipos)⟩ :: ss.mem,
    facts := ⟨.bltu, ss.reg 12, n, false⟩ :: ss.facts }

/-- what `read(0, a1, a2)` needs of the state -/
def readOk (P : Prog) (ss : SState) (ipos : Term) (hi : Nat) : Bool :=
  ss.reg 17 == Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read) && ss.reg 10 == Term.const 0 &&
  (match natRange ss.vi ss.defs (ss.reg 12) with
    | some (lo, hi') => decide (1 ≤ lo ∧ hi' ≤ hi)
    | none => false) &&
  accessOk P ss.vi ss.defs ss.rf (·.w) (ss.reg 11) hi &&
  (match natRange ss.vi ss.defs ipos with
    | some (_, ihi) => decide (ihi + hi < 2 ^ 64)
    | none => false) &&
  decide (ss.vi.length < inBase) && ipos.avoids [(ss.vi.length, Term.const 0)] &&
  ss.avoids [(ss.vi.length, Term.const 0)]

theorem inByte8_subst {ρ : Env} {v : Nat} {x : BitVec 64} {Γ : Ref → BitVec 64} (hv : v < inBase)
    (vs vs' : List (BitVec 64)) (j : Nat) :
    inByte8 (gam (ρ.subst [(v, Term.const x)] Γ) vs) j = inByte8 (gam ρ vs') j := by
  simp only [inByte8, gam, Env.subst, lookupF_single]
  rw [if_neg (by omega)]

theorem Term.avoids_single (v : Nat) (u u' : Term) (t : Term) : t.avoids [(v, u)] = t.avoids [(v, u')] := by
  simp only [Term.avoids, lookupF_single_isNone]

theorem eval_subst_wf0 {ρ : Env} {v : Nat} {x : BitVec 64} {Γ : Ref → BitVec 64} {t : Term}
    (hw : t.wf 0 = true) (hav : t.avoids [(v, Term.const 0)] = true) (vs : List (BitVec 64)) :
    t.eval (gam (ρ.subst [(v, Term.const x)] Γ) vs) = t.eval (gam ρ []) := by
  rw [Term.eval_wf0 hw]
  exact Term.eval_avoids (by rw [Term.avoids_single v _ (Term.const 0)]; exact hav) []

theorem EnvOk.tighten {ρ : Env} {vs : List VarInfo} {a : VarInfo} {lo hi : Nat} (h : EnvOk ρ (vs ++ [a]))
    (h1 : lo ≤ (ρ.var vs.length).toNat) (h2 : (ρ.var vs.length).toNat ≤ hi) :
    EnvOk ρ (vs ++ [⟨lo, hi, 1⟩]) := by
  intro i v hv
  rcases Nat.lt_or_ge i vs.length with hi' | hi'
  · rw [List.getElem?_append_left hi'] at hv
    exact h i v (by rw [List.getElem?_append_left hi']; exact hv)
  · rw [List.getElem?_append_right hi'] at hv
    by_cases e : i = vs.length
    · subst e; simp at hv; subst hv; exact ⟨h1, h2, Nat.mod_one _⟩
    · rw [show i - vs.length = (i - vs.length - 1) + 1 by omega] at hv; simp at hv

theorem subst_var_self (ρ : Env) (v : Nat) (x : BitVec 64) (Γ : Ref → BitVec 64) :
    (ρ.subst [(v, Term.const x)] Γ).var v = x := by
  simp [Env.subst, lookupF_single]

theorem afterCall_reg (ss : SState) {r : BitVec 5} (hr : r ≠ 10) : ss.afterCall.reg r = ss.reg r := by
  unfold SState.afterCall
  simp only [SState.reg, SState.setReg, show ¬((10 : BitVec 5) = 0) from by decide, if_false]
  split
  · rfl
  · have : ¬ (10 = r.toNat) := fun e => hr (BitVec.eq_of_toNat_eq (by simpa using e.symm))
    simp [List.getD_eq_getElem?_getD, List.getElem?_set, this]

theorem setX_mem (s : State) (r : BitVec 5) (v : BitVec 64) :
    ({ s.setX r v with pc := s.pc + 4 } : State).mem = s.mem := by
  unfold State.setX; split <;> rfl

/-- **`read(0, a1, a2)`.** At the end of standard input it returns 0; otherwise it returns a new
variable `n` with `1 ≤ n ≤ a2`, and the `n` bytes at `a1` are the input from `ipos` on. -/
theorem Reaches.readStdin {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State}
    {w : World} {pos : Nat} {M : Mem} {hi : Nat} (h : SymIO P ρ ss ipos s w M)
    (hs : symStep P ss = .ecall) (hok : readOk P ss ipos hi = true)
    (hwf : (ss.afterRead ipos hi).wf = true) (hwf1 : ss.afterCall.wf = true) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧
      ((w.stdin = [] ∧ ∃ ρ', SymIO P ρ' (ss.afterCallIn 0 0) ipos s' w' M') ∨
       (w.stdin ≠ [] ∧ ∃ ρ', SymIO P ρ' (ss.afterRead ipos hi)
          (ipos.add (Term.ofRef (.var ss.vi.length))) s' w' M' ∧
          w'.stdin = w.stdin.drop (ρ'.var ss.vi.length).toNat ∧ 1 ≤ (ρ'.var ss.vi.length).toNat ∧
          (ρ'.var ss.vi.length).toNat ≤ w.stdin.length ∧ (ρ'.var ss.vi.length).toNat ≤ hi ∧
          ipos.eval (gam ρ' []) = ipos.eval (gam ρ []) ∧
          ∀ j, inByte8 (gam ρ' []) j = inByte8 (gam ρ []) j))) := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, hiw, hst⟩ := h
  simp only [readOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h17, h10⟩, hcnt⟩, hacc⟩, hip⟩, hv⟩, hipav⟩, hav⟩ := hok
  have ⟨hw, hst'⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_read := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = 0 := by rw [hrel.regs, h10, Term.eval_const]
  have hfd : ((s.getX 10).setWidth 32).toInt = 0 := by rw [e10]; rfl
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  -- the count and the input position
  cases hc : natRange ss.vi ss.defs (ss.reg 12) with
  | none => rw [hc] at hcnt; cases hcnt
  | some p =>
  obtain ⟨clo, chi⟩ := p
  rw [hc] at hcnt
  simp only [decide_eq_true_eq] at hcnt
  have hcr := natRange_sound hb hc
  have e12 : s.getX 12 = (ss.reg 12).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 12
  cases hpr : natRange ss.vi ss.defs ipos with
  | none => rw [hpr] at hip; cases hip
  | some p =>
  obtain ⟨ilo, ihi⟩ := p
  rw [hpr] at hip
  simp only [decide_eq_true_eq] at hip
  have hpv := natRange_sound hb hpr
  have hpv' : (ipos.eval (gam ρ [])).toNat ≤ ihi := by
    have := hpv.2; rwa [Term.eval_wf0 hiw] at this
  have hreg := accessOk_sound hb hrel.rf hacc
  have e11 : s.getX 11 = (ss.reg 11).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 11
  rw [← e11] at hreg
  by_cases he : w.stdin = []
  · -- end of input
    have hsys := doSyscall_read_stdin_eof (c := c) (pos := pos) (M := M) e17 hfd h0 he
    refine ⟨1, _, w, pos, M, fun fuel => runIO_ecall hw hst' hsys, rfl, rfl, rfl,
      Or.inl ⟨he, ρ.subst [(ss.vi.length, Term.const (BitVec.ofInt 64 0))] (ss.Γ ρ), ?_⟩⟩
    have hr1 := hrel.fresh (BitVec.ofInt 64 0)
      (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf1
    refine ⟨⟨hrs, ?_, by rw [setX_mem]; exact hM⟩, h0, h1, hiw, fun i hi' => by simp [he] at hi'⟩
    have := Rel.modify (ss' := ss.afterCallIn 0 0) (X := ({ s.setX 10 (BitVec.ofInt 64 0) with
        pc := s.pc + 4 } : State).mem) hr1 hwf1
      (EnvOk.tighten hr1.env (by rw [subst_var_self]; simp) (by rw [subst_var_self]; simp))
      rfl rfl rfl rfl rfl (fun f hf => hr1.facts f hf) hr1.mem
    exact this
  · -- `n` bytes
    have hlen : 0 < w.stdin.length := List.length_pos_iff.mpr he
    have hc0 : (s.getX 12).toNat ≠ 0 := by rw [e12]; omega
    have hmin : 0 < Nat.min (s.getX 12).toNat w.stdin.length := by
      simp only [Nat.min_def]; split <;> omega
    have hmod := Nat.mod_lt (c.next pos) hmin
    have hmin2 : Nat.min (s.getX 12).toNat w.stdin.length ≤ (s.getX 12).toNat ∧
        Nat.min (s.getX 12).toNat w.stdin.length ≤ w.stdin.length := by
      simp only [Nat.min_def]; split <;> omega
    generalize hn : c.next pos % Nat.min (s.getX 12).toNat w.stdin.length + 1 = n at *
    have hn1 : 1 ≤ n ∧ n ≤ (s.getX 12).toNat ∧ n ≤ w.stdin.length := by omega
    have hnhi : n ≤ hi := by rw [e12] at hn1; omega
    have hregion : SysM.inRegions w.regions (·.w) (s.getX 11).toNat
        (c.next pos % Nat.min (s.getX 12).toNat w.stdin.length + 1) = true := by
      rw [hn, hrs]; exact inRegions_mono hreg hnhi
    have hsys := doSyscall_read_stdin (c := c) (pos := pos) (M := M) e17 hfd h0 hc0 he hregion
    rw [hn] at hsys
    refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst' hsys, rfl, rfl, rfl,
      Or.inr ⟨he, ρ.subst [(ss.vi.length, Term.const (BitVec.ofInt 64 n))] (ss.Γ ρ), ?_⟩⟩
    have hr1 := hrel.fresh (BitVec.ofInt 64 n)
      (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf1
    have hn64 : n < 2 ^ 64 := by have := (s.getX 12).isLt; omega
    have hxn : (BitVec.ofInt 64 (n : Int)).toNat = n := by
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    generalize hρ' : ρ.subst [(ss.vi.length, Term.const (BitVec.ofInt 64 n))] (ss.Γ ρ) = ρ' at *
    have hvar : ρ'.var ss.vi.length = BitVec.ofInt 64 n := by rw [← hρ']; exact subst_var_self _ _ _ _
    have hin : ∀ (vs vs' : List (BitVec 64)) j, inByte8 (gam ρ' vs) j = inByte8 (gam ρ vs') j := by
      intro vs vs' j; rw [← hρ']; exact inByte8_subst hv vs vs' j
    have hpos : ∀ vs, ipos.eval (gam ρ' vs) = ipos.eval (gam ρ []) := by
      intro vs; rw [← hρ']; exact eval_subst_wf0 hiw hipav vs
    refine ⟨?_, by rw [hvar, hxn], by rw [hvar, hxn]; omega, by rw [hvar, hxn]; omega,
      by rw [hvar, hxn]; exact hnhi, hpos [], fun j => hin [] [] j⟩
    have hs1 := setX_mem s 10 (BitVec.ofInt 64 n)
    have hm1 : evalMem (ss.afterCall.Γ ρ') ρ.mem ss.mem = M.read := by
      have := hr1.mem; rw [hs1, hM] at this
      have e : ρ'.mem = ρ.mem := by rw [← hρ']; rfl
      rw [e] at this; exact this.symm
    have r11 : (ss.reg 11).eval (ss.afterCall.Γ ρ') = s.getX 11 := by
      have : (s.setX 10 (BitVec.ofInt 64 n)).getX 11 = _ := hr1.regs 11
      rw [State.getX_setX_ne _ _ _ _ (by decide), afterCall_reg _ (by decide)] at this
      exact this.symm
    have r12 : (ss.reg 12).eval (ss.afterCall.Γ ρ') = s.getX 12 := by
      have : (s.setX 10 (BitVec.ofInt 64 n)).getX 12 = _ := hr1.regs 12
      rw [State.getX_setX_ne _ _ _ _ (by decide), afterCall_reg _ (by decide)] at this
      exact this.symm
    rw [State.mem_setX]
    refine ⟨⟨hrs, ?_, rfl⟩, h0, h1, Term.wf_add hiw (by simp [Term.ofRef, Term.wf, Ref.wf]), ?_⟩
    · apply Rel.modify (ss' := ss.afterRead ipos hi) hr1 hwf
        (EnvOk.tighten hr1.env (by rw [hvar, hxn]; omega) (by rw [hvar, hxn]; exact hnhi))
        rfl rfl rfl rfl rfl
      · intro f hf
        simp only [SState.afterRead, SState.afterCallIn, List.mem_cons] at hf
        rcases hf with rfl | hf
        · simp only [r12, Term.eval_ofRef]
          show evalBranch .bltu _ ((ss.afterCall.Γ ρ') (.var ss.vi.length)) = false
          simp only [SState.Γ, gam, hvar, evalBranch, BitVec.ult, decide_eq_false_iff_not, hxn]
          omega
        · exact hr1.facts f hf
      · show _ = Wr.layer _ _ (evalMem _ _ ss.mem)
        have e : ρ'.mem = ρ.mem := by rw [← hρ']; rfl
        rw [e, hm1]
        funext b
        simp only [Wr.layer, r11, Term.eval_ofRef]
        rw [writeAll_read _ _ _ (by simp; omega)]
        have hl : (List.take n w.stdin).length = n := by simp; omega
        have hv' : ((ss.afterCall.Γ ρ') (.var ss.vi.length)).toNat = n := by
          simp only [SState.Γ, gam, hvar, hxn]
        simp only [hv', hl]
        split
        · rename_i hd
          rw [List.getElem_take, hst _ (by omega),
            show SState.Γ ρ' ss.afterCall = gam ρ' (vals ρ' ss.afterCall.defs) from rfl,
            hin _ [] _, hpos]
        · rfl
    · intro i hi'
      simp only [List.length_drop] at hi'
      simp only [List.getElem_drop]
      rw [hst _ (by omega), hin [] [] , Term.eval_add, hpos, Term.eval_ofRef]
      show _ = inByte8 (gam ρ []) ((ipos.eval (gam ρ []) + ρ'.var ss.vi.length).toNat + i)
      rw [hvar, BitVec.toNat_add, hxn, Nat.mod_eq_of_lt (by omega)]
      congr 1; omega

/-! ## `write` to standard output -/

/-- the `i` bytes at `a`, one term each -/
def readOut (P : Prog) (vi : List VarInfo) (ws : List Wr) (a : Term) :
    Nat → List Def → Option (List Term × List Def)
  | 0, defs => some ([], defs)
  | i + 1, defs => match readOut P vi ws a i defs with
    | some (ts, d1) => match readSym P vi ws (a.addK (BitVec.ofNat 64 i)) 1 d1 with
      | (some t, d2) => some (ts ++ [t], d2)
      | (none, _) => none
    | none => none

theorem readOut_sound {P : Prog} {vi : List VarInfo} {ρ : Env} (hk : Known P ρ.mem) (henv : EnvOk ρ vi)
    {ws : List Wr} {a : Term} {defs : List Def} (hws : ∀ w ∈ ws, w.wf defs.length)
    (ha : a.wf defs.length) :
    ∀ (i : Nat) (ts : List Term) (d' : List Def), readOut P vi ws a i defs = some (ts, d') →
      Grows defs d' ∧ ts.length = i ∧ (∀ t ∈ ts, t.wf d'.length) ∧
      ∀ j (hj : j < ts.length), (ts[j]).eval (gam ρ (vals ρ d')) =
        readLE (evalMem (gam ρ (vals ρ defs)) ρ.mem ws) (a.eval (gam ρ (vals ρ defs)) + BitVec.ofNat 64 j) 1
  | 0, ts, d', h => by
    simp only [readOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl _, rfl, by simp, fun j hj => by simp at hj⟩
  | i + 1, ts, d', h => by
    simp only [readOut] at h
    split at h
    · rename_i ts1 d1 h1
      split at h
      · rename_i t d2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨g1, l1, w1, e1⟩ := readOut_sound hk henv hws ha i ts1 d1 h1
        have hws1 : ∀ w ∈ ws, w.wf d1.length := fun w hw => Wr.wf_mono (hws w hw) g1.le
        have ha1 : (a.addK (BitVec.ofNat 64 i)).wf d1.length := Term.wf_mono ha g1.le
        obtain ⟨g2, w2, e2⟩ := readSym_sound hk henv ws _ 1 d1 d2 t hws1 ha1 h2
        refine ⟨g1.trans g2, by simp [l1], ?_, ?_⟩
        · intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact Term.wf_mono (w1 u hu) g2.le
          · exact w2
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hj' : j < ts1.length
          · rw [List.getElem_append_left hj', Term.eval_grows ρ g2 (w1 _ (List.getElem_mem hj')), e1 j hj']
          · have : j = ts1.length := by omega
            subst this
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            rw [e2, evalMem_grows ρ g1 ws hws, Term.eval_addK, Term.eval_grows ρ g1 ha, l1]
      · cases h
    · cases h

/-- what `write(1, a1, k)` needs of the state -/
def writeOk (P : Prog) (ss : SState) (k : Nat) : Bool :=
  ss.reg 17 == Term.const (BitVec.ofNat 64 LinuxAbi.SYS_write) && ss.reg 10 == Term.const 1 &&
  ss.reg 12 == Term.const (BitVec.ofNat 64 k) && decide (k < 2 ^ 64) &&
  accessOk P ss.vi ss.defs ss.rf (·.r) (ss.reg 11) k

/-- the state after `write(1, a1, k)` with new definitions `defs'` -/
def SState.afterWrite (ss : SState) (k : Nat) (defs' : List Def) : SState :=
  { ss.setReg 10 (Term.const (BitVec.ofNat 64 k)) with pc := ss.pc + 4, defs := defs' }

/-- **`write(1, a1, k)`.** Standard output gets the `k` bytes at `a1`, as terms. -/
theorem Reaches.writeStdout {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State}
    {w : World} {pos : Nat} {M : Mem} {k : Nat} {ts : List Term} {d' : List Def}
    (h : SymIO P ρ ss ipos s w M) (hs : symStep P ss = .ecall) (hok : writeOk P ss k = true)
    (hr : readOut P ss.vi ss.mem (ss.reg 11) k ss.defs = some (ts, d'))
    (hwf : (ss.afterWrite k d').wf = true) :
    Reaches c s w pos M (fun s' w' pos' M' => w'.os = w.os ∧ w'.err = w.err ∧ w'.stdin = w.stdin ∧
      w'.out = w.out ++ ts.map (fun t => (t.eval ((ss.afterWrite k d').Γ ρ)).toNat.toUInt8) ∧
      SymIO P ρ (ss.afterWrite k d') ipos s' w' M') := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, hiw, hst⟩ := h
  simp only [writeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨h17, h10⟩, h12⟩, hk⟩, hacc⟩ := hok
  have ⟨hw, hst'⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_write := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = 1 := by rw [hrel.regs, h10, Term.eval_const]
  have hfd : ((s.getX 10).setWidth 32).toInt = 1 := by rw [e10]; rfl
  have e12 : s.getX 12 = BitVec.ofNat 64 k := by rw [hrel.regs, h12, Term.eval_const]
  have hk12 : (s.getX 12).toNat = k := by rw [e12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  have hreg := accessOk_sound hb hrel.rf hacc
  have e11 : s.getX 11 = (ss.reg 11).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 11
  rw [← e11, ← hk12, ← hrs] at hreg
  have hsys := doSyscall_write_stdout (c := c) (pos := pos) e17 hfd h1 hreg hM
  have wp := SState.wf_parts hrel.wf
  obtain ⟨g, hl, hwt, he⟩ := readOut_sound hrel.known hrel.env wp.mem (SState.reg_wf hrel.wf 11) k ts d' hr
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst' hsys, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [hk12]
    congr 1
    apply List.ext_getElem (by simp [hl])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have := he j (by simpa using hj2)
    simp only [SState.afterWrite, SState.Γ]
    rw [this, readLE_one, ← hrel.mem', ← e11]
    have e : BitVec.ofNat 64 ((s.getX 11).toNat + j) = s.getX 11 + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [e, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (s.mem (s.getX 11 + BitVec.ofNat 64 j)).isLt; omega)]
  · refine ⟨⟨hrs, ?_, by rw [setX_mem]; exact hM⟩, h0, h1, hiw, hst⟩
    apply hrel.next hwf rfl g rfl rfl rfl (by show s.pc + 4 = ss.pc + 4; rw [hrel.pc])
    · intro r
      by_cases r10 : r = 10
      · subst r10
        show (s.setX 10 _).getX 10 = _
        rw [State.getX_setX_self _ _ _ (by decide)]
        simp only [SState.afterWrite, SState.reg, SState.setReg, show ¬((10 : BitVec 5) = 0) from by decide,
          if_false]
        have hl32 := wp.len
        simp [List.getD_eq_getElem?_getD, hl32, Term.eval_const]
        exact e12
      · show (s.setX 10 _).getX r = _
        rw [State.getX_setX_ne _ _ _ _ r10, hrel.regs r]
        have e : (ss.afterWrite k d').reg r = ss.reg r := by
          simp only [SState.afterWrite, SState.reg, SState.setReg,
            show ¬((10 : BitVec 5) = 0) from by decide, if_false]
          split
          · rfl
          · have : ¬ (10 = r.toNat) := fun e => r10 (BitVec.eq_of_toNat_eq (by simpa using e.symm))
            simp [List.getD_eq_getElem?_getD, List.getElem?_set, this]
        rw [e]
        exact (Term.eval_grows ρ g (SState.reg_wf hrel.wf r)).symm
    · rw [setX_mem, hrel.mem]
      exact (evalMem_grows ρ g ss.mem wp.mem).symm

end RV64.User.Env.SymExec
