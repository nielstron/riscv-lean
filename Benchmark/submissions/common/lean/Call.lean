import CommonWrite

/-!
# Calls with a summary (shared)

The symbolic executor runs straight-line code; a function called from several places (or from a
loop) is better proven once. This module lets a proof use such a *summary* of a callee.

* `Sym.ret`: the `ret` (`jalr x0, 0(ra)`) of a callee, to whatever address `ra` holds (the
  executor stops there: it only follows jumps to constant addresses).
* `CallPost saved D post s s'`: what a callee guarantees between the state `s` at its entry and
  the state `s'` after its `ret`: `s'` is at the return address, the registers `saved` (the
  callee-saved ones) are unchanged, the memory is unchanged outside the windows `D` (given
  relative to the registers at the entry, e.g. the stack below `sp`), and the entries `post`
  (constant addresses and values: the fields of a `FILE`, say) hold.
* `Rel.call`: the caller's side. If the caller's state at the entry of the callee is related to
  a state `K` without atoms (a fresh start, `Rel.rebase`), then after the callee the machine is
  related to `callState K …`: the return address, the saved registers as in `K`, a new variable
  for every other register, `K`'s memory entries (which must avoid `D`) and `post`. The
  environment's memory becomes the memory after the call.

`callOk` (decided by the kernel on the states of a proof) collects what `Rel.call` needs of `K`.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-! ## `ret` -/

theorem setX_zero (s : State) (v : BitVec 64) : s.setX 0 v = s := by
  simp [State.setX]

/-- **`ret`** to the address in `ra`, whatever term holds it. -/
theorem Sym.ret {c : Choices} {P : Prog} {ρ : Env} {X : SState} {s : State} {w : World} {pos : Nat}
    {M : Mem} (h : Sym P ρ X s w M) {len : BitVec 64}
    (hf : fetchSym P X = some (.jalr 0 1 0, len))
    (hx : (SysM.inRegions P.regions (·.x) X.pc.toNat 2 && SysM.inRegions P.regions (·.x) X.pc.toNat len.toNat) = true) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ M' = M ∧
      s' = { s with pc := s.getX 1 &&& ~~~1#64 }) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hf', hlen⟩ := fetchSym_sound hrel hf
  simp only [Bool.and_eq_true] at hx
  have hw : wild w.regions s = none := by
    rw [hrs]
    exact wild_none_of hf' hlen (by rw [hrel.pc]; exact hx.1) (by rw [hrel.pc]; exact hx.2)
      (by simp [dataAccesses])
  have hst : step s = .ok { s.setX 0 (s.pc + len) with pc := (s.getX 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1#64 } := by
    rw [RV64.User.step_of_fetch hf']; rfl
  refine ⟨1, _, w, pos, M, fun fuel =>
    (runIO_ok_noAccess (n := fuel) (c := c) (pos := pos) (M := M) hw hst hM hf' (by simp [dataAccesses])).1,
    rfl, rfl, rfl, ?_⟩
  rw [setX_zero]
  simp

/-! ## What a callee guarantees -/

/-- the bytes `[base + off, base + off + len)`, `base` the value of register `r` at the call
(`r = 0`: the address `off`) -/
structure Win where
  r : Nat
  off : BitVec 64
  len : Nat
  deriving DecidableEq, Repr

def Win.lo (s : State) (d : Win) : BitVec 64 := s.getX (BitVec.ofNat 5 d.r) + d.off

/-- `a` lies outside the windows `D` of the state `s` -/
def Win.Out (s : State) (D : List Win) (a : BitVec 64) : Prop := ∀ d ∈ D, d.len ≤ (a - d.lo s).toNat

/-- an entry with a constant address and value (it means the same under every `Γ`) -/
def Wr.isConst (w : Wr) : Bool := w.addr.ts.isEmpty && w.val.ts.isEmpty && w.blk.isNone && decide (w.n ≤ 8)

def Γ0 : Ref → BitVec 64 := fun _ => 0

/-- What a callee guarantees, from the state `s` at its entry to the state `s'` after its `ret`. -/
structure CallPost (saved : List Nat) (D : List Win) (post : List Wr) (s s' : State) : Prop where
  pc : s'.pc = s.getX 1 &&& ~~~1#64
  regs : ∀ r ∈ saved, s'.getX (BitVec.ofNat 5 r) = s.getX (BitVec.ofNat 5 r)
  mem : ∀ a, Win.Out s D a → s'.mem a = s.mem a
  post : ∀ w ∈ post, ∀ b, w.layer Γ0 s'.mem b = s'.mem b

/-- the callee-saved registers of the RISC-V calling convention, with `sp`, `gp` and `tp` -/
def calleeSaved : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-! ## The caller's state after the call -/

def fullVI : VarInfo := ⟨0, 2 ^ 64 - 1, 1⟩

/-- the registers a callee may change: a new variable for each -/
def freshRegs (saved : List Nat) : List Nat := ((List.range 31).map (· + 1)).filter (!saved.contains ·)

/-- the position of `x` in `l` -/
def posIn (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if y = x then some 0 else (posIn x ys).map (· + 1)

theorem posIn_get {x : Nat} : ∀ {l : List Nat} {j : Nat}, posIn x l = some j → l.getD j 0 = x ∧ j < l.length
  | [], _, h => by cases h
  | y :: ys, j, h => by
    simp only [posIn] at h
    split at h
    · cases h; simp_all
    · cases e : posIn x ys with
      | none => rw [e] at h; cases h
      | some k =>
        rw [e] at h; cases h
        have := posIn_get e
        simpa using this

theorem posIn_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → (posIn x l).isSome
  | [], h => by cases h
  | y :: ys, h => by
    simp only [posIn]
    split
    · rfl
    · rcases List.mem_cons.mp h with e | h'
      · exact absurd e.symm ‹_›
      · have := posIn_of_mem h'
        cases e : posIn x ys with
        | none => rw [e] at this; cases this
        | some _ => rfl

def callRegs (K : SState) (saved : List Nat) : List Term :=
  (List.range 32).map fun r =>
    if saved.contains r then K.reg (BitVec.ofNat 5 r)
    else match posIn r (freshRegs saved) with
      | some j => Term.ofRef (.var (K.vi.length + j))
      | none => Term.const 0

/-- the caller's state after the call: at `ret`, with the saved registers of `K`, new variables
for the others, the entries `post` and those of `K` -/
def callState (K : SState) (saved : List Nat) (post : List Wr) (ret : BitVec 64) : SState :=
  { pc := ret, regs := callRegs K saved, defs := [], mem := post ++ K.mem, facts := K.facts,
    vi := K.vi ++ (freshRegs saved).map (fun _ => fullVI), al := K.al, rf := K.rf }

/-- the environment after the call: the values of the changed registers, and the memory -/
def callEnv (ρ : Env) (n : Nat) (saved : List Nat) (s' : State) : Env where
  var i := if n ≤ i ∧ i < n + (freshRegs saved).length then
      s'.getX (BitVec.ofNat 5 ((freshRegs saved).getD (i - n) 0))
    else ρ.var i
  mem := s'.mem

/-! ## What the caller's state must satisfy -/

/-- `t` has no atoms and no variable in `[lo, hi)` -/
def Term.varsOut (t : Term) (lo hi : Nat) : Bool :=
  t.ts.all fun p => match p.1 with
    | .var i => !(decide (lo ≤ i) && decide (i < hi))
    | .atom _ => false

/-- the base of a window, as a term of `K` -/
def Win.term (K : SState) (d : Win) : Term := (K.reg (BitVec.ofNat 5 d.r)).addK d.off

def disjB (vi : List VarInfo) (a : Term) (n : Nat) (b : Term) (m : Nat) : Bool :=
  relOf vi [] a n b m == .disjoint

/-- pairwise disjoint entries -/
def pairDisj (vi : List VarInfo) : List Wr → Bool
  | [] => true
  | w :: ws => ws.all (fun w' => disjB vi w.addr w.n w'.addr w'.n) && pairDisj vi ws

/-- what `Rel.call` needs of `K` -/
def callOk (ro : List (Nat × Nat)) (K : SState) (saved : List Nat) (D : List Win) (post : List Wr)
    (ret : BitVec 64) : Bool :=
  let n := K.vi.length
  let hi := n + (freshRegs saved).length
  K.defs.isEmpty && decide (hi ≤ inBase) && (callState K saved post ret).wf &&
  K.regs.all (·.varsOut n hi) &&
  K.mem.all (fun w => w.addr.varsOut n hi && w.val.varsOut n hi && w.blk.isNone && decide (w.n ≤ 8)) &&
  K.facts.all (fun f => f.a.varsOut n hi && f.b.varsOut n hi) && K.al.all (·.varsOut n hi) &&
  K.rf.all (·.1.varsOut n hi) &&
  pairDisj K.vi K.mem &&
  K.mem.all (fun w => D.all fun d => disjB K.vi w.addr w.n (d.term K) d.len) &&
  K.mem.all (fun w => ro.all fun r => w.avoidsRange K.vi [] r.1 r.2) &&
  D.all (fun d => decide (d.r < 32) && ro.all fun r => decide (r.2 ≤ 2 ^ 64) &&
    disjB K.vi (Term.const (BitVec.ofNat 64 r.1)) (r.2 - r.1) (d.term K) d.len) &&
  post.all (·.isConst) && saved.all (· < 32)

/-! ## Evaluation in the environment after the call -/

theorem eval_varsOut {ρ ρ' : Env} {t : Term} {lo hi : Nat} (h : t.varsOut lo hi = true)
    (hv : ∀ i, ¬ (lo ≤ i ∧ i < hi) → ρ'.var i = ρ.var i) : t.eval (gam ρ' []) = t.eval (gam ρ []) := by
  apply Term.eval_congr
  intro p hp
  simp only [Term.varsOut, List.all_eq_true] at h
  have := h p hp
  rcases p with ⟨r, c⟩
  cases r with
  | var i =>
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
    simp only [gam]
    exact hv i (by omega)
  | atom j => simp at this

theorem Term.eval_isConst {t : Term} (h : t.ts.isEmpty = true) (Γ Γ' : Ref → BitVec 64) :
    t.eval Γ = t.eval Γ' := by
  apply Term.eval_congr
  intro p hp
  rw [List.isEmpty_iff] at h
  rw [h] at hp
  cases hp

theorem Wr.layer_isConst {w : Wr} (h : w.isConst = true) (Γ Γ' : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) :
    w.layer Γ m = w.layer Γ' m := by
  simp only [Wr.isConst, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨ha, hv⟩, hb⟩, _⟩ := h
  funext b
  simp only [Wr.layer, hb, Term.eval_isConst ha Γ Γ', Term.eval_isConst hv Γ Γ']

/-! ## Entries that hold on their own -/

/-- `w` (an entry without a block) covers `b` -/
def Wr.Covers (Γ : Ref → BitVec 64) (w : Wr) (b : BitVec 64) : Prop := (b - w.addr.eval Γ).toNat < w.n

theorem Wr.layer_of_not_covers {Γ : Ref → BitVec 64} {w : Wr} (hb : w.blk = none) {b : BitVec 64}
    (h : ¬ w.Covers Γ b) (m : BitVec 64 → BitVec 8) : w.layer Γ m b = m b := by
  simp only [Wr.layer, hb]
  exact if_neg h

theorem Wr.layer_covers {Γ : Ref → BitVec 64} {w : Wr} (hb : w.blk = none) {b : BitVec 64}
    (h : w.Covers Γ b) (m m' : BitVec 64 → BitVec 8) : w.layer Γ m b = w.layer Γ m' b := by
  simp only [Wr.layer, hb]
  rw [if_pos (show (b - w.addr.eval Γ).toNat < w.n from h), if_pos (show (b - w.addr.eval Γ).toNat < w.n from h)]

theorem Wr.layer_idem {Γ : Ref → BitVec 64} {w : Wr} (hb : w.blk = none) (m : BitVec 64 → BitVec 8) :
    w.layer Γ (w.layer Γ m) = w.layer Γ m := by
  funext b
  by_cases h : w.Covers Γ b
  · exact Wr.layer_covers hb h _ _
  · rw [Wr.layer_of_not_covers hb h, Wr.layer_of_not_covers hb h]

/-- entries that cover no common byte -/
def Wr.Disj (Γ : Ref → BitVec 64) (w w' : Wr) : Prop := ∀ b, w.Covers Γ b → ¬ w'.Covers Γ b

theorem disjB_sound {vi : List VarInfo} {Γ : Ref → BitVec 64} (hb : BoundsOk vi [] Γ) {a b : Term}
    {n m : Nat} (h : disjB vi a n b m = true) (x : BitVec 64) (hx : (x - a.eval Γ).toNat < n) :
    m ≤ (x - b.eval Γ).toNat := by
  simp only [disjB, beq_iff_eq] at h
  have ⟨h1, h2⟩ := relOf_disjoint hb h
  generalize a.eval Γ = A at *
  generalize b.eval Γ = B at *
  have := x.isLt
  bv_omega

theorem pairDisj_sound {vi : List VarInfo} {Γ : Ref → BitVec 64} (hb : BoundsOk vi [] Γ) :
    ∀ {ws : List Wr}, pairDisj vi ws = true → ws.Pairwise (Wr.Disj Γ)
  | [], _ => List.Pairwise.nil
  | w :: ws, h => by
    simp only [pairDisj, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons (fun w' hw' b hc hc' => ?_) (pairDisj_sound hb h.2)
    have := disjB_sound hb (h.1 w' hw') b hc
    exact absurd hc' (by unfold Wr.Covers; omega)

/-- in memory of pairwise disjoint entries without blocks, each entry holds on its own -/
theorem layer_fixed_of_pairwise {Γ : Ref → BitVec 64} (m : BitVec 64 → BitVec 8) :
    ∀ {ws : List Wr}, ws.Pairwise (Wr.Disj Γ) → (∀ w ∈ ws, w.blk = none) →
      ∀ w ∈ ws, w.layer Γ (evalMem Γ m ws) = evalMem Γ m ws
  | [], _, _, w, hw => by cases hw
  | w1 :: ws, hp, hb, w, hw => by
    rw [evalMem_cons']
    have hb1 := hb w1 (List.mem_cons_self ..)
    rcases List.mem_cons.mp hw with e | hw'
    · subst e; exact Wr.layer_idem hb1 _
    · have hbw := hb w (List.mem_cons_of_mem _ hw')
      have ih := layer_fixed_of_pairwise m (List.Pairwise.of_cons hp)
        (fun w' h' => hb w' (List.mem_cons_of_mem _ h')) w hw'
      have hd := List.rel_of_pairwise_cons hp hw'
      funext b
      by_cases hc : w.Covers Γ b
      · have hn1 : ¬ w1.Covers Γ b := fun h1 => hd b h1 hc
        rw [Wr.layer_of_not_covers hb1 hn1, Wr.layer_covers hbw hc _ (evalMem Γ m ws)]
        exact congrFun ih b
      · rw [Wr.layer_of_not_covers hbw hc]

/-! ## The caller's side -/

theorem freshRegs_lt {saved : List Nat} {r : Nat} (h : r ∈ freshRegs saved) : 1 ≤ r ∧ r < 32 := by
  simp only [freshRegs, List.mem_filter, List.mem_map, List.mem_range] at h
  omega

theorem mem_freshRegs {saved : List Nat} {r : Nat} (h1 : 1 ≤ r) (h2 : r < 32) (hs : saved.contains r = false) :
    r ∈ freshRegs saved := by
  simp only [freshRegs, List.mem_filter, List.mem_map, List.mem_range, hs, Bool.not_false, and_true]
  exact ⟨r - 1, by omega, by omega⟩

theorem callState_reg (K : SState) (saved : List Nat) (post : List Wr) (ret : BitVec 64) (r : BitVec 5) :
    (callState K saved post ret).reg r =
      if r = 0 then Term.const 0 else
      if saved.contains r.toNat then K.reg (BitVec.ofNat 5 r.toNat)
      else match posIn r.toNat (freshRegs saved) with
        | some j => Term.ofRef (.var (K.vi.length + j))
        | none => Term.const 0 := by
  simp only [SState.reg, callState, callRegs]
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt]
    rfl

/-- **The caller after a call**: from the caller's state `K` at the callee's entry and what the
callee guarantees, the state after the call is related to `callState K saved post ret`. -/
theorem Rel.call {P : Prog} {ro : List (Nat × Nat)} {ρ : Env} {K : SState} {s s' : State}
    (h : Rel (P.restrict ro) ρ K s) {saved : List Nat} {D : List Win} {post : List Wr} {ret : BitVec 64}
    (hok : callOk ro K saved D post ret = true) (hpost : CallPost saved D post s s')
    (hret : s.getX 1 &&& ~~~1#64 = ret) :
    Rel (P.restrict ro) (callEnv ρ K.vi.length saved s') (callState K saved post ret) s' := by
  simp only [callOk, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hin⟩, hwf⟩, hregs⟩, hmemv⟩, hfa⟩, hal⟩, hrf⟩, hpd⟩, hmD⟩, hmro⟩, hDro⟩, hpc⟩, hsv⟩ := hok
  have hv : ∀ i, ¬ (K.vi.length ≤ i ∧ i < K.vi.length + (freshRegs saved).length) → (callEnv ρ K.vi.length saved s').var i = ρ.var i := by
    intro i hi; simp only [callEnv]; rw [if_neg hi]
  have hΓ : K.Γ ρ = gam ρ [] := by simp only [SState.Γ, hd, vals, List.foldl_nil]
  have hΓ' : (callState K saved post ret).Γ (callEnv ρ K.vi.length saved s') = gam (callEnv ρ K.vi.length saved s') [] := by
    simp only [SState.Γ, callState, vals, List.foldl_nil]
  have hb : BoundsOk K.vi [] (gam ρ []) := by
    have := boundsOk ρ K.vi K.defs h.env; rwa [hd] at this
  -- the registers of `K` keep their values
  have eK : ∀ r, (K.reg r).eval (gam (callEnv ρ K.vi.length saved s') []) = s.getX r := by
    intro r
    have e := h.regs r
    rw [hΓ] at e
    rw [e]
    unfold SState.reg
    split
    · simp
    · rw [List.getD_eq_getElem?_getD]
      cases e2 : K.regs[r.toNat]? with
      | none => simp
      | some t => exact eval_varsOut (hregs t (List.mem_of_getElem? e2)) hv
  -- memory `s` at a byte outside the windows
  have hwin : ∀ w ∈ K.mem, ∀ b, w.Covers (gam ρ []) b → Win.Out s D b := by
    intro w hw b hc d hdD
    have := disjB_sound hb (hmD w hw d hdD) b hc
    simp only [Win.term, Term.eval_addK] at this
    rw [show (K.reg (BitVec.ofNat 5 d.r)).eval (gam ρ []) = s.getX (BitVec.ofNat 5 d.r) by
      rw [← hΓ]; exact (h.regs _).symm] at this
    exact this
  have hblk : ∀ w ∈ K.mem, w.blk = none := fun w hw => by
    have := hmemv w hw; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this; exact this.1.2
  have hfix := layer_fixed_of_pairwise ρ.mem (pairDisj_sound hb hpd) hblk
  have hsm : s.mem = evalMem (gam ρ []) ρ.mem K.mem := by rw [h.mem, hΓ]
  refine ⟨hwf, ?_, ?_, hpost.pc.trans hret, ?_, ?_, ?_, ?_, ?_⟩
  · -- the environment
    intro i v hvi
    simp only [callState, List.getElem?_append] at hvi
    split at hvi
    · rename_i hlt
      rw [hv i (by omega)]
      exact h.env i v hvi
    · rename_i hge
      simp only [List.getElem?_map] at hvi
      cases e : (freshRegs saved)[i - K.vi.length]? with
      | none => rw [e] at hvi; cases hvi
      | some _ =>
        rw [e] at hvi; cases hvi
        simp only [fullVI, Nat.mod_one, and_true]
        exact ⟨Nat.zero_le _, by have := ((callEnv ρ K.vi.length saved s').var i).isLt; omega⟩
  · -- the known bytes
    intro a v hv0
    simp only [Prog.restrict] at hv0
    split at hv0
    · rename_i hra
      show s'.mem a = _
      obtain ⟨r, hr, hra⟩ := List.any_eq_true.mp hra
      simp only [decide_eq_true_eq] at hra
      have hout : Win.Out s D a := by
        intro d hdD
        have hd' := (hDro d hdD).2 r hr
        have := disjB_sound hb hd'.2 a (by
          rw [Term.eval_const, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := a.isLt; omega)
        simp only [Win.term, Term.eval_addK] at this
        rw [show (K.reg (BitVec.ofNat 5 d.r)).eval (gam ρ []) = s.getX (BitVec.ofNat 5 d.r) by
          rw [← hΓ]; exact (h.regs _).symm] at this
        exact this
      rw [hpost.mem a hout, hsm, evalMem_avoids hb ρ.mem K.mem (fun w hw => List.all_eq_true.mpr (hmro w hw)) a
        (by simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨r, hr, hra⟩)]
      exact h.known a v (by simp only [Prog.restrict]; rw [if_pos (by
        simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨r, hr, hra⟩)]; exact hv0)
    · cases hv0
  · -- the registers
    intro r
    rw [hΓ', callState_reg]
    split
    · rename_i h0; subst h0; simp [State.getX]
    · rename_i h0
      have hr0 : r.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e))
      have hrr : BitVec.ofNat 5 r.toNat = r := by simp
      split
      · rename_i hs
        rw [hrr, eK r]
        have := hpost.regs r.toNat (List.contains_iff_mem.mp hs)
        rw [hrr] at this
        exact this
      · rename_i hs
        have hm := mem_freshRegs (by omega) r.isLt (by simpa using hs)
        have hp := posIn_of_mem hm
        cases e : posIn r.toNat (freshRegs saved) with
        | none => rw [e] at hp; cases hp
        | some j =>
          have ⟨hg, hj⟩ := posIn_get e
          simp only [Term.eval_ofRef, gam, callEnv]
          rw [if_pos (by omega), show K.vi.length + j - K.vi.length = j by omega, hg, hrr]
  · -- the memory
    show s'.mem = evalMem _ s'.mem (post ++ K.mem)
    rw [hΓ']
    refine (evalMem_fixed _ ?_).symm
    intro w hw b
    rcases List.mem_append.mp hw with hw | hw
    · rw [Wr.layer_isConst (hpc w hw) _ Γ0]; exact hpost.post w hw b
    · have hwv := hmemv w hw
      have hlay : w.layer (gam (callEnv ρ K.vi.length saved s') []) = w.layer (gam ρ []) := by
        funext m b
        simp only [Wr.layer, hblk w hw, eval_varsOut hwv.1.1.1 hv, eval_varsOut hwv.1.1.2 hv]
      rw [hlay]
      by_cases hc : w.Covers (gam ρ []) b
      · rw [Wr.layer_covers (hblk w hw) hc _ (evalMem (gam ρ []) ρ.mem K.mem), congrFun (hfix w hw) b,
          ← hsm, hpost.mem b (hwin w hw b hc)]
      · exact Wr.layer_of_not_covers (hblk w hw) hc _
  · -- the facts
    intro f hf
    have := h.facts f hf
    rw [hΓ] at this
    rw [hΓ', eval_varsOut (hfa f hf).1 hv, eval_varsOut (hfa f hf).2 hv]
    exact this
  · intro t ht
    have := h.al t ht
    rw [hΓ] at this
    rw [hΓ', eval_varsOut (hal t ht) hv]
    exact this
  · intro f hf
    have := h.rf f hf
    rw [hΓ] at this
    rw [hΓ', eval_varsOut (hrf f hf) hv]
    exact this

end RV64.User.Env.SymExec
