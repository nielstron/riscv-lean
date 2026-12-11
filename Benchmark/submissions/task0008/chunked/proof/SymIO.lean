import T8Sys
import RISCV.User.Env.SymExec.BlockFilter

/-!
# Symbolic states across the system calls of the two programs

* `Reaches.ecall`: an `ecall` whose system call returns a known state;
* `Sym.afterCallIn`: a call that sets `a0` to a value in `[lo, hi]` and changes nothing the
  executor holds: `a0` becomes a new variable with that range;
* `Sym.specialize`, `Sym.retK`: a variable whose value is known becomes a constant;
* `Sym.afterReadFile`: `read(3, buf, count)` that returned `bs` (`1 ≤ |bs| ≤ count`): an input block,
  whose bytes are `bs` (the input variables are set to them first: `Rel.withInput`);
* `Sym.addFact`, `Sym.memEq`: a fact that holds; two states with the same memory entries.
-/

namespace RV64.User.Env.SymExec

open RV64.User

theorem Reaches.ecall {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall) {σ : Sys}
    (hsys : ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ = (.ok (), σ)) :
    Reaches c s w pos M (fun s' w' pos' M' => s' = σ.m ∧ w' = σ.w ∧ pos' = σ.pos ∧ M' = σ.mem) := by
  obtain ⟨hrs, hrel, _⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  exact ⟨1, σ.m, σ.w, σ.pos, σ.mem, fun fuel => runIO_ecall hw hst hsys, rfl, rfl, rfl, rfl⟩

/-- an `ecall` that ends the run -/
theorem runIO_done_of {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall) {σ : Sys}
    {f : Finish} {why : String}
    (hsys : ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ = (.error (f, why), σ)) (fuel : Nat) :
    runIO (fuel + 1) s w c pos M = .done σ.w f why := by
  obtain ⟨hrs, hrel, _⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  exact runIO_ecall_done hw hst hsys

/-- `ρ'` keeps the memory and the variables below `n` of `ρ` -/
def Agree (ρ ρ' : Env) (n : Nat) : Prop := ρ'.mem = ρ.mem ∧ ∀ i < n, ρ'.var i = ρ.var i

theorem Agree.trans {ρ1 ρ2 ρ3 : Env} {n m : Nat} (h1 : Agree ρ1 ρ2 n) (h2 : Agree ρ2 ρ3 m) :
    Agree ρ1 ρ3 (Nat.min n m) :=
  ⟨h2.1.trans h1.1, fun i hi => by
    rw [h2.2 i (by simp only [Nat.min_def] at hi; split at hi <;> omega),
      h1.2 i (by simp only [Nat.min_def] at hi; split at hi <;> omega)]⟩

theorem Agree.mono {ρ ρ' : Env} {n m : Nat} (h : Agree ρ ρ' n) (hm : m ≤ n) : Agree ρ ρ' m :=
  ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem agree_subst1 (ρ : Env) (v : Nat) (x : BitVec 64) (Γ : Ref → BitVec 64) :
    Agree ρ (ρ.subst [(v, Term.const x)] Γ) v :=
  ⟨rfl, fun i hi => by simp [Env.subst, lookupF_single, show i ≠ v by omega]⟩

theorem Sym.afterCallIn {P : Prog} {ρ : Env} {ss : SState} {s : State} {w w' : World} {M : Mem}
    (h : Sym P ρ ss s w M) {lo hi : Nat} (hav : ss.avoids [(ss.vi.length, Term.const 0)] = true)
    (hwf1 : ss.afterCall.wf = true) (hwf : (ss.afterCallIn lo hi).wf = true) {x : BitVec 64}
    (hx : lo ≤ x.toNat ∧ x.toNat ≤ hi) (hreg : w'.regions = w.regions) :
    ∃ ρ', Sym P ρ' (ss.afterCallIn lo hi) { s.setX 10 x with pc := s.pc + 4 } w' M ∧
      ρ'.var ss.vi.length = x ∧ Agree ρ ρ' ss.vi.length := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have hr1 := hrel.fresh x (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf1
  refine ⟨ρ.subst [(ss.vi.length, Term.const x)] (ss.Γ ρ),
    ⟨by rw [hreg]; exact hrs, ?_, by rw [setX_mem]; exact hM⟩, subst_var_self _ _ _ _, agree_subst1 _ _ _ _⟩
  have := Rel.modify (ss' := ss.afterCallIn lo hi) (X := ({ s.setX 10 x with pc := s.pc + 4 } : State).mem)
    hr1 hwf (EnvOk.tighten hr1.env (by rw [subst_var_self]; exact hx.1) (by rw [subst_var_self]; exact hx.2))
    rfl rfl rfl rfl rfl (fun f hf => hr1.facts f hf) hr1.mem
  exact this

theorem Sym.specialize {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) {v : Nat} {u : Term} (hok : specOk ss v u = true)
    (hv : ρ.var v = u.eval (gam ρ [])) : Sym P ρ (ss.substV [(v, u)]) s w M :=
  ⟨h.1, h.2.1.specialize hok hv, h.2.2⟩

/-- the state after a call that returned the constant `x` -/
def SState.retK (ss : SState) (x : BitVec 64) : SState :=
  (ss.afterCallIn x.toNat x.toNat).substV [(ss.vi.length, Term.const x)]

/-- what `Sym.retK` needs of the state -/
def retOk (ss : SState) (x : BitVec 64) : Bool :=
  ss.avoids [(ss.vi.length, Term.const 0)] && ss.afterCall.wf && (ss.afterCallIn x.toNat x.toNat).wf &&
  specOk (ss.afterCallIn x.toNat x.toNat) ss.vi.length (Term.const x)

theorem Sym.retK {P : Prog} {ρ : Env} {ss : SState} {s : State} {w w' : World} {M : Mem}
    (h : Sym P ρ ss s w M) {x : BitVec 64} (hok : retOk ss x = true) (hreg : w'.regions = w.regions) :
    ∃ ρ', Sym P ρ' (ss.retK x) { s.setX 10 x with pc := s.pc + 4 } w' M ∧ Agree ρ ρ' ss.vi.length := by
  simp only [retOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hav, hwf1⟩, hwf⟩, hsp⟩ := hok
  obtain ⟨ρ', h', hv, hag⟩ := h.afterCallIn hav hwf1 hwf ⟨Nat.le_refl _, Nat.le_refl _⟩ hreg
  exact ⟨ρ', h'.specialize hsp (by rw [hv, Term.eval_const]), hag⟩

theorem Sym.addFact {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) (f : Fact) (hwf : (addF ss f).wf = true)
    (hf : evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res) : Sym P ρ (addF ss f) s w M :=
  ⟨h.1, h.2.1.addFact f hwf hf, h.2.2⟩

/-- two related states with the same memory entries, the second with more definitions, have the
same memory -/
theorem Sym.memEq {P : Prog} {ρ : Env} {a b : SState} {s s' : State} {w w' : World} {M M' : Mem}
    (ha : Sym P ρ a s w M) (hb : Sym P ρ b s' w' M') (hm : b.mem = a.mem)
    (hd : b.defs.take a.defs.length = a.defs) : s'.mem = s.mem := by
  rw [ha.2.1.mem, hb.2.1.mem, hm]
  have g : Grows a.defs b.defs := ⟨b.defs.drop a.defs.length, by
    conv => lhs; rw [← List.take_append_drop a.defs.length b.defs]
    rw [hd]⟩
  exact evalMem_grows ρ g a.mem (SState.wf_parts ha.2.1.wf).mem

/-! ## `read(3, buf, count)` -/

/-- what `read(3, a1, a2)` needs of the state -/
def fileReadOk (P : Prog) (ss : SState) (hi : Nat) : Bool :=
  ss.reg 17 == Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read) && ss.reg 10 == Term.const 3 &&
  (match natRange ss.vi ss.defs (ss.reg 12) with
    | some (lo, hi') => decide (1 ≤ lo ∧ hi' ≤ hi)
    | none => false) &&
  accessOk P ss.vi ss.defs ss.rf (·.w) (ss.reg 11) hi && decide (hi < 2 ^ 32) &&
  decide (ss.vi.length < inBase) && ss.avoids [(ss.vi.length, Term.const 0)] &&
  ss.inputFree && ss.afterCall.wf && (ss.afterRead (Term.const 0) hi).wf &&
  (ss.afterCallIn 0 0).wf

theorem fileReadOk_parts {P : Prog} {ss : SState} {hi : Nat} (h : fileReadOk P ss hi = true) :
    ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read) ∧ ss.reg 10 = Term.const 3 ∧
    (∃ lo hi', natRange ss.vi ss.defs (ss.reg 12) = some (lo, hi') ∧ 1 ≤ lo ∧ hi' ≤ hi) ∧
    accessOk P ss.vi ss.defs ss.rf (·.w) (ss.reg 11) hi = true ∧ hi < 2 ^ 32 ∧
    ss.vi.length < inBase ∧ ss.avoids [(ss.vi.length, Term.const 0)] = true ∧
    ss.inputFree = true ∧ ss.afterCall.wf = true ∧ (ss.afterRead (Term.const 0) hi).wf = true ∧
    (ss.afterCallIn 0 0).wf = true := by
  simp only [fileReadOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h17, h10⟩, hc⟩, hacc⟩, hhi⟩, hvl⟩, hav⟩, hif⟩, hw1⟩, hw2⟩, hw3⟩ := h
  refine ⟨h17, h10, ?_, hacc, hhi, hvl, hav, hif, hw1, hw2, hw3⟩
  revert hc
  cases natRange ss.vi ss.defs (ss.reg 12) with
  | none => intro hc; cases hc
  | some p => intro hc; simp only [decide_eq_true_eq] at hc; exact ⟨p.1, p.2, rfl, hc⟩

/-- the registers of a state related to `ss` at `read(3, …)` -/
theorem fileRead_regs {P : Prog} {ρ : Env} {ss : SState} {s : State} {hi : Nat} (hrel : Rel P ρ ss s)
    (hok : fileReadOk P ss hi = true) :
    (s.getX 17).toNat = LinuxAbi.SYS_read ∧ ((s.getX 10).setWidth 32).toInt = 3 ∧
    1 ≤ (s.getX 12).toNat ∧ (s.getX 12).toNat ≤ hi ∧
    SysM.inRegions P.regions (·.w) (s.getX 11).toNat hi = true := by
  obtain ⟨h17, h10, ⟨lo, hi', hc, hlo, hhi⟩, hacc, -⟩ := fileReadOk_parts hok
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  have hcr := natRange_sound hb hc
  have e12 : s.getX 12 = (ss.reg 12).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 12
  have e11 : s.getX 11 = (ss.reg 11).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 11
  refine ⟨by rw [hrel.regs, h17, Term.eval_const]; rfl, by rw [hrel.regs, h10, Term.eval_const]; rfl,
    by rw [e12]; omega, by rw [e12]; omega, ?_⟩
  rw [e11]; exact accessOk_sound hb hrel.rf hacc

/-- **`read(3, a1, a2)` that returned the bytes `bs`**, `1 ≤ |bs| ≤ a2`: the bytes are the input
block of `ss.afterRead 0 hi`, whose length is the new variable. -/
theorem Sym.afterReadFile {P : Prog} {ρ : Env} {ss : SState} {s : State} {w w' : World} {M : Mem}
    {hi : Nat} (h : Sym P ρ ss s w M) (hok : fileReadOk P ss hi = true) {bs : List UInt8}
    (h1 : 1 ≤ bs.length) (h2 : bs.length ≤ (s.getX 12).toNat) (hreg : w'.regions = w.regions) :
    let M' := M.writeAll (s.getX 11).toNat bs
    ∃ ρ', Sym P ρ' (ss.afterRead (Term.const 0) hi)
      { ({ s with mem := M'.read } : State).setX 10 (BitVec.ofInt 64 bs.length) with pc := s.pc + 4 } w' M' ∧
      (ρ'.var ss.vi.length).toNat = bs.length ∧
      (∀ j (hj : j < bs.length), inByte8 (gam ρ' []) j = (bs[j]).toBitVec) ∧ Agree ρ ρ' ss.vi.length := by
  intro M'
  obtain ⟨hrs, hrel0, hM⟩ := h
  obtain ⟨-, -, -, -, hhi, hv, hav, hif, hwf1, hwf, -⟩ := fileReadOk_parts hok
  obtain ⟨-, -, -, hc2, -⟩ := fileRead_regs hrel0 hok
  have hrel := hrel0.withInput hif bs
  generalize hρ0 : ρ.withInput bs = ρ0 at hrel
  have hin0 : ∀ j (hj : j < bs.length), inByte8 (gam ρ0 []) j = (bs[j]).toBitVec := by
    intro j hj
    rw [← hρ0]
    simp only [inByte8, gam, Env.withInput, if_pos (Nat.le_add_right inBase j), Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := (bs[j]).toBitVec.isLt
    omega
  have hn64 : (bs.length) < 2 ^ 64 := by omega
  have hxn : (BitVec.ofInt 64 ((bs.length) : Int)).toNat = (bs.length) := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hr1 := hrel.fresh (BitVec.ofInt 64 (bs.length))
    (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf1
  generalize hρ' : ρ0.subst [(ss.vi.length, Term.const (BitVec.ofInt 64 (bs.length)))] (ss.Γ ρ0) = ρ' at *
  have hvar : ρ'.var ss.vi.length = BitVec.ofInt 64 (bs.length) := by rw [← hρ']; exact subst_var_self _ _ _ _
  have hin : ∀ (vs vs' : List (BitVec 64)) j, inByte8 (gam ρ' vs) j = inByte8 (gam ρ0 vs') j := by
    intro vs vs' j; rw [← hρ']; exact inByte8_subst hv vs vs' j
  have hag : Agree ρ ρ' ss.vi.length := by
    rw [← hρ', ← hρ0]
    refine ⟨rfl, fun i hi => ?_⟩
    simp [Env.subst, lookupF_single, show i ≠ ss.vi.length by omega, Env.withInput,
      show ¬ inBase ≤ i by omega]
  refine ⟨ρ', ?_, by rw [hvar, hxn], fun j hj => by rw [hin [] []]; exact hin0 j hj, hag⟩
  have hs1 := setX_mem s 10 (BitVec.ofInt 64 (bs.length))
  have hm1 : evalMem (ss.afterCall.Γ ρ') ρ0.mem ss.mem = M.read := by
    have := hr1.mem; rw [hs1, hM] at this
    have e : ρ'.mem = ρ0.mem := by rw [← hρ']; rfl
    rw [e] at this; exact this.symm
  have r11 : (ss.reg 11).eval (ss.afterCall.Γ ρ') = s.getX 11 := by
    have : (s.setX 10 (BitVec.ofInt 64 (bs.length))).getX 11 = _ := hr1.regs 11
    rw [State.getX_setX_ne _ _ _ _ (by decide), afterCall_reg _ (by decide)] at this
    exact this.symm
  have r12 : (ss.reg 12).eval (ss.afterCall.Γ ρ') = s.getX 12 := by
    have : (s.setX 10 (BitVec.ofInt 64 (bs.length))).getX 12 = _ := hr1.regs 12
    rw [State.getX_setX_ne _ _ _ _ (by decide), afterCall_reg _ (by decide)] at this
    exact this.symm
  have hnhi : (bs.length) ≤ hi := by omega
  rw [State.mem_setX]
  refine ⟨by rw [hreg]; exact hrs, ?_, rfl⟩
  apply Rel.modify (ss' := ss.afterRead (Term.const 0) hi) hr1 hwf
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
    have e : ρ'.mem = ρ0.mem := by rw [← hρ']; rfl
    rw [e, hm1]
    funext b
    simp only [Wr.layer, r11, Term.eval_ofRef]
    rw [writeAll_read _ _ _ (by omega)]
    have hv' : ((ss.afterCall.Γ ρ') (.var ss.vi.length)).toNat = (bs.length) := by
      simp only [SState.Γ, gam, hvar, hxn]
    simp only [hv']
    split
    · rename_i hd
      rw [show SState.Γ ρ' ss.afterCall = gam ρ' (vals ρ' ss.afterCall.defs) from rfl, hin _ [],
        Term.eval_const]
      rw [show (BitVec.toNat (0 : BitVec 64)) + (b - s.getX 11).toNat = (b - s.getX 11).toNat by simp,
        hin0 _ hd]
    · rfl

/-- the byte at `a` of a related state, as the executor reads it -/
theorem Rel.readByte {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {a t : Term}
    {d' : List Def} (ha : a.wf ss.defs.length = true)
    (hr : readSym P ss.vi ss.mem a 1 ss.defs = (some t, d')) :
    (s.mem (a.eval (ss.Γ ρ))).setWidth 64 = t.eval (gam ρ (vals ρ d')) := by
  have := readSym_sound h.known h.env ss.mem a 1 ss.defs d' t (SState.wf_parts h.wf).mem ha hr
  rw [this.2.2, ← readLE_one]
  show _ = readLE (evalMem (ss.Γ ρ) ρ.mem ss.mem) (a.eval (ss.Γ ρ)) 1
  rw [← h.mem]

end RV64.User.Env.SymExec
