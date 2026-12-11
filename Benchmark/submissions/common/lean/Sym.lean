import CommonSys
import RISCV.User.Env.SymExec.BlockFilter

/-!
# Symbolic states across the system calls of the two programs

(Copied from task0009/chunked `proof/Sym.lean`, shared. Mostly task0008's `SymIO.lean` and `Calls.lean`, with the descriptor and the positions of the
choices made explicit; the `write` of a read block and the path calls are new.)

* `Reaches.ecall`: an `ecall` whose system call returns a known state;
* `Sym.afterCallIn`, `Sym.retK`, `Sym.retT`: a call that sets `a0` to a value in a range, to a
  constant, or to the value of a term;
* `Sym.afterReadFile`, `Sym.readFile`: `read(3, buf, count)` of a regular file: the bytes are the
  input block of `ss.afterRead 0 hi`;
* `Sym.readDir`, `Sym.close`: `read` of a directory, `close(fd)`;
* `Sym.writeFile`: `write(4, buf, n)` of the bytes of the read block (`writeFileOk`);
* `Sym.pathCall`: `openat` and `unlinkat` of a constant string.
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


/-! ## Calls (task0008's `Calls.lean`) -/

open Sibyl

open Benchmark.Common

theorem writeAll_nil (M : Mem) (a : Nat) : M.writeAll a [] = M := rfl

theorem readBytesOf_length (os : dh_os_state) (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref)
    (len : Nat) : (readBytesOf os fst i len).length ≤ len := by
  simp only [readBytesOf, readAt, List.length_take]; exact Nat.min_le_left _ _

theorem isStream3 (w : World) : w.isStream 3 = false := rfl
theorem isStream4 (w : World) : w.isStream 4 = false := rfl

/-- **`read(3, a1, cnt)` of the regular file open as fd 3** -/
theorem Sym.readFile {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {hi cnt : Nat} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (hok : fileReadOk P ss hi = true) (h12 : ss.reg 12 = Term.const (BitVec.ofNat 64 cnt))
    (hcnt : cnt < 2 ^ 64) (hr0 : retOk ss 0 = true)
    {pps fid fst i} (hof : OpenFile w.os pps 3 fid fst i) (hr : Readable fst) :
    Reaches c s w pos M (fun s' w' pos' M' => pos' = pos + 1 ∧ w' = { w with os := osRead w.os fid fst i cnt } ∧
      (readBytesOf w.os fst i cnt = [] → ∃ ρ', Sym P ρ' (ss.retK 0) s' w' M' ∧ Agree ρ ρ' ss.vi.length) ∧
      (readBytesOf w.os fst i cnt ≠ [] → ∃ ρ', Sym P ρ' (ss.afterRead (Term.const 0) hi) s' w' M' ∧
        (ρ'.var ss.vi.length).toNat = (readBytesOf w.os fst i cnt).length ∧
        (∀ j (hj : j < (readBytesOf w.os fst i cnt).length),
          inByte8 (gam ρ' []) j = ((readBytesOf w.os fst i cnt)[j]).toBitVec) ∧
        Agree ρ ρ' ss.vi.length)) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  obtain ⟨e17, hfd, _, hc2, hreg⟩ := fileRead_regs hrel hok
  have e12 : (s.getX 12).toNat = cnt := by
    rw [hrel.regs, h12, Term.eval_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt]
  have hfd' : ((s.getX 10).setWidth 32).toInt = ((3 : Nat) : Int) := hfd
  have hwr : SysM.inRegions w.regions (·.w) (s.getX 11).toNat
      (readBytesOf w.os fst i (s.getX 12).toNat).length = true := by
    rw [hrs]; exact inRegions_mono hreg (by have := readBytesOf_length w.os fst i (s.getX 12).toNat; omega)
  have hsys := doSyscall_read_file (c := c) (pos := pos) (M := M) e17 hfd' (isStream3 w) hof hr hwr
  simp only [e12] at hsys
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, rfl, fun he => ?_, fun hne => ?_⟩
  · simp only [he, writeAll_nil, List.length_nil]
    have := Sym.retK (w' := { w with os := osRead w.os fid fst i cnt }) ⟨hrs, hrel, hM⟩ hr0 rfl
    obtain ⟨ρ', h', hag⟩ := this
    refine ⟨ρ', ?_, hag⟩
    have e0 : BitVec.ofInt 64 ((0 : Nat) : Int) = (0 : BitVec 64) := rfl
    rw [e0]
    have : ({ s with mem := M.read } : State) = s := by rw [← hM]
    rw [this]
    exact h'
  · have h1 : 1 ≤ (readBytesOf w.os fst i cnt).length := by
      rcases hl : readBytesOf w.os fst i cnt with _ | ⟨_, _⟩
      · exact absurd hl hne
      · simp
    have h2 : (readBytesOf w.os fst i cnt).length ≤ (s.getX 12).toNat := by
      rw [e12]; exact readBytesOf_length _ _ _ _
    exact Sym.afterReadFile (w' := { w with os := osRead w.os fid fst i cnt }) ⟨hrs, hrel, hM⟩ hok h1 h2 rfl

/-- **`read(3, …)` of a directory** -/
theorem Sym.readDir {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read)) (h10 : ss.reg 10 = Term.const 3)
    (hr0 : retOk ss (BitVec.ofInt 64 (-21)) = true)
    {pps : PPS} {fds : fd_state} {fst : FST}
    {d : dh_dir_ref} (hsolo : Solo w.os pps) (harch : w.os.oss_env.env_arch = .ARCH_LINUX)
    (hl : fmap_lookup pps.pps_fd_table (.FD 3) = some fds)
    (hfid : fmap_lookup w.os.oss_fid_table fds.fds_fid = some fst)
    (hent : fst.fids_entry = .Dir_ref_entry d) (hr : Readable' fst) :
    Reaches c s w pos M (fun s' w' pos' M' => pos' = pos + 1 ∧ w' = w ∧
      ∃ ρ', Sym P ρ' (ss.retK (BitVec.ofInt 64 (-21))) s' w' M' ∧ Agree ρ ρ' ss.vi.length) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_read := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : ((s.getX 10).setWidth 32).toInt = ((3 : Nat) : Int) := by rw [hrel.regs, h10, Term.eval_const]; rfl
  have hsys := doSyscall_read_dir (c := c) (pos := pos) (M := M) e17 e10 (isStream3 w) hsolo harch hl hfid hent hr
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, rfl, ?_⟩
  exact Sym.retK (w' := w) ⟨hrs, hrel, hM⟩ hr0 rfl

/-- **`close(fd)`** -/
theorem Sym.close {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {fd : Nat} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close))
    (h10 : ss.reg 10 = Term.const (BitVec.ofNat 64 fd)) (hfd : fd < 2 ^ 31)
    (hr0 : retOk ss 0 = true)
    {pps : PPS} {fds : fd_state} (hsolo : Solo w.os pps)
    (hl : fmap_lookup pps.pps_fd_table (.FD fd) = some fds) (hdirs : w.dirs = []) :
    Reaches c s w pos M (fun s' w' pos' M' => pos' = pos + 1 ∧
      w' = { w with os := closeOs w.os pps fd } ∧
      ∃ ρ', Sym P ρ' (ss.retK 0) s' w' M' ∧ Agree ρ ρ' ss.vi.length) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_close := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : ((s.getX 10).setWidth 32).toInt = fd := by
    rw [hrel.regs, h10, Term.eval_const]
    rw [BitVec.toInt_eq_toNat_of_msb]
    · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · simp only [BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp; omega
  have hsys := doSyscall_close (c := c) (pos := pos) (M := M) e17 e10 hsolo hl hdirs
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, rfl, ?_⟩
  exact Sym.retK ⟨hrs, hrel, hM⟩ hr0 rfl

/-! ## `a0` the value of a term -/

/-- the state after a call that returned the value of `t` -/
def SState.retT (ss : SState) (t : Term) : SState :=
  match natRange ss.vi ss.defs t with
  | some (lo, hi) => (ss.afterCallIn lo hi).substV [(ss.vi.length, t)]
  | none => ss.afterCallIn 0 0

/-- the term names only variables below `n`, and no atoms -/
def varsBelow (t : Term) (n : Nat) : Bool :=
  t.ts.all fun p => match p.1 with | .var i => decide (i < n) | .atom _ => false

theorem eval_varsBelow {t : Term} {n : Nat} (h : varsBelow t n = true) {ρ ρ' : Env}
    (hv : ∀ i < n, ρ'.var i = ρ.var i) (vs vs' : List (BitVec 64)) :
    t.eval (gam ρ' vs) = t.eval (gam ρ vs') := by
  apply Term.eval_congr
  intro p hp
  have := List.all_eq_true.mp h p hp
  revert this
  rcases p with ⟨r, k⟩
  cases r with
  | var i => intro hi; simp only [decide_eq_true_eq] at hi; simp only [gam]; exact hv i hi
  | atom j => intro hj; cases hj

/-- what `Sym.retT` needs of the state -/
def retTOk (ss : SState) (t : Term) : Bool :=
  match natRange ss.vi ss.defs t with
  | some (lo, hi) =>
    ss.avoids [(ss.vi.length, Term.const 0)] && ss.afterCall.wf && (ss.afterCallIn lo hi).wf &&
    specOk (ss.afterCallIn lo hi) ss.vi.length t && varsBelow t ss.vi.length
  | none => false

theorem Sym.retT {P : Prog} {ρ : Env} {ss : SState} {s : State} {w w' : World} {M : Mem}
    (h : Sym P ρ ss s w M) {t : Term} (hok : retTOk ss t = true) (hreg : w'.regions = w.regions) :
    ∃ ρ', Sym P ρ' (ss.retT t) { s.setX 10 (t.eval (ss.Γ ρ)) with pc := s.pc + 4 } w' M ∧
      Agree ρ ρ' ss.vi.length := by
  unfold retTOk at hok
  unfold SState.retT
  split at hok
  · rename_i lo hi hr
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨hav, hwf1⟩, hwf⟩, hsp⟩, hvb⟩ := hok
    have hx := natRange_sound (boundsOk ρ ss.vi ss.defs h.2.1.env) hr
    obtain ⟨ρ', h', hv, hag⟩ := h.afterCallIn hav hwf1 hwf hx hreg
    refine ⟨ρ', h'.specialize hsp ?_, hag⟩
    rw [hv]
    exact (eval_varsBelow hvb hag.2 [] _).symm
  · cases hok

/-! ## `write(fd, buf, n)` of the bytes of the read block -/

/-- the length and the start of the first input block of the memory -/
def blkOf : List Wr → Option (Term × Term)
  | [] => none
  | w :: ws => match w.blk with
    | some b => some b
    | none => blkOf ws

/-- the `hi` bytes at `a` are those of the first input block, which starts at `a`, with input
byte 0, and has length `len`: the entries above it are disjoint from them -/
def bufOk (vi : List VarInfo) (defs : List Def) (a : Term) (hi : Nat) (len : Term) : List Wr → Bool
  | [] => false
  | w :: ws => match w.blk with
    | none => relOf vi defs a hi w.addr w.n == .disjoint && bufOk vi defs a hi len ws
    | some (l, off) => w.addr == a && l == len && off == Term.const 0

theorem bufOk_sound {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {a : Term} {hi : Nat} {len : Term} (m : BitVec 64 → BitVec 8) :
    ∀ ws : List Wr, bufOk vi defs a hi len ws = true → ∀ j, j < hi → j < (len.eval Γ).toNat →
      evalMem Γ m ws (a.eval Γ + BitVec.ofNat 64 j) = inByte8 Γ j := by
  intro ws
  induction ws with
  | nil => intro h; cases h
  | cons w ws ih =>
    intro h j hj hl
    simp only [bufOk] at h
    simp only [evalMem]
    cases hw : w.blk with
    | none =>
      rw [hw] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hd := relOf_disjoint hb h.1
      simp only [Wr.layer, hw]
      have e : (a.eval Γ + BitVec.ofNat 64 j - w.addr.eval Γ).toNat = (a.eval Γ - w.addr.eval Γ).toNat + j := by
        rw [show a.eval Γ + BitVec.ofNat 64 j - w.addr.eval Γ = (a.eval Γ - w.addr.eval Γ) + BitVec.ofNat 64 j by
          bv_omega]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e, if_neg (by omega)]
      exact ih h.2 j hj hl
    | some b =>
      rw [hw] at h
      obtain ⟨l, off⟩ := b
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hl'⟩, hoff⟩ := h
      subst ha hl' hoff
      simp only [Wr.layer, hw]
      have e : (w.addr.eval Γ + BitVec.ofNat 64 j - w.addr.eval Γ).toNat = j := by
        rw [show w.addr.eval Γ + BitVec.ofNat 64 j - w.addr.eval Γ = BitVec.ofNat 64 j by bv_omega,
          BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := (l.eval Γ).isLt; omega)
      rw [e, if_pos hl, Term.eval_const]
      simp

/-- the count register is the length of the block -/
def cntEq (ss : SState) (l : Term) : Bool :=
  ss.reg 12 == l || match natRange ss.vi ss.defs l with
    | some (k, k') => k == k' && ss.reg 12 == Term.const (BitVec.ofNat 64 k)
    | none => false

/-- what `write(fd, a1, a2)` of the read block needs of the state -/
def writeFileOk (P : Prog) (ss : SState) (fd hi : Nat) : Bool :=
  ss.reg 17 == Term.const (BitVec.ofNat 64 LinuxAbi.SYS_write) &&
  ss.reg 10 == Term.const (BitVec.ofNat 64 fd) && decide (fd < 2 ^ 31) && decide (hi < 2 ^ 63) &&
  accessOk P ss.vi ss.defs ss.rf (·.r) (ss.reg 11) hi &&
  (match natRange ss.vi ss.defs (ss.reg 12) with | some (_, h') => decide (h' ≤ hi) | none => false) &&
  match blkOf ss.mem with
  | some (l, _) => bufOk ss.vi ss.defs (ss.reg 11) hi l ss.mem && cntEq ss l
  | none => false

theorem fd_toInt {x : BitVec 64} {fd : Nat} (hx : x = BitVec.ofNat 64 fd) (hfd : fd < 2 ^ 31) :
    (x.setWidth 32).toInt = fd := by
  subst hx
  rw [BitVec.toInt_eq_toNat_of_msb]
  · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · simp only [BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp; omega

/-- **`write(fd, a1, a2)` of the read block**: the bytes written are the input bytes `0 … n-1`,
`n` the block's length, and the call returns `a2` -/
theorem Sym.writeFile {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {fd hi : Nat} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (hok : writeFileOk P ss fd hi = true) (hrt : retTOk ss (ss.reg 12) = true)
    {l off : Term} (hbl : blkOf ss.mem = some (l, off))
    {pps fid fst j} (hof : OpenFile w.os pps fd fid fst j) (hwr : Writable fst) (hst : w.isStream fd = false) :
    let bs := (List.range (l.eval (ss.Γ ρ)).toNat).map fun k => (inByte8 (ss.Γ ρ) k).toNat.toUInt8
    Reaches c s w pos M (fun s' w' pos' M' => pos' = pos + 1 ∧ w' = { w with os := osWrite w.os fid fst j bs } ∧
      ∃ ρ', Sym P ρ' (ss.retT (ss.reg 12)) s' w' M' ∧ Agree ρ ρ' ss.vi.length) := by
  have hrt' := Sym.retT h hrt (w' := { w with os := (osWrite w.os fid fst j
    ((List.range (l.eval (ss.Γ ρ)).toNat).map fun k => (inByte8 (ss.Γ ρ) k).toNat.toUInt8)) }) rfl
  simp only [SState.Γ] at hrt' ⊢
  generalize hbs : List.map (fun k => (inByte8 (gam ρ (vals ρ ss.defs)) k).toNat.toUInt8)
    (List.range (Term.eval (gam ρ (vals ρ ss.defs)) l).toNat) = bs at hrt' ⊢
  obtain ⟨hrs, hrel, hM⟩ := h
  have hregs : ∀ r, s.getX r = (ss.reg r).eval (gam ρ (vals ρ ss.defs)) := hrel.regs
  have hmem : s.mem = evalMem (gam ρ (vals ρ ss.defs)) ρ.mem ss.mem := hrel.mem
  have ⟨hw, hst'⟩ := symStep_ecall hrel hrs hs
  simp only [writeFileOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hbl] at hok
  obtain ⟨⟨⟨⟨⟨⟨h17, h10⟩, hfd⟩, hhi⟩, hacc⟩, hcr⟩, hbuf, hce⟩ := hok
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_write := by rw [hregs, h17, Term.eval_const]; rfl
  have e10 : ((s.getX 10).setWidth 32).toInt = fd := fd_toInt (by rw [hregs, h10, Term.eval_const]) hfd
  -- the count is the block's length
  have hn : (s.getX 12).toNat = (l.eval (gam ρ (vals ρ ss.defs))).toNat := by
    rw [hregs]
    simp only [cntEq, Bool.or_eq_true, beq_iff_eq] at hce
    rcases hce with e | hce
    · rw [e]
    · split at hce
      · rename_i k k' hr
        simp only [Bool.and_eq_true, beq_iff_eq] at hce
        obtain ⟨rfl, e⟩ := hce
        have := natRange_sound hb hr
        rw [e, Term.eval_const, BitVec.toNat_ofNat]
        have hk : k < 2 ^ 64 := by have := (l.eval (gam ρ (vals ρ ss.defs))).isLt; omega
        rw [Nat.mod_eq_of_lt hk]; omega
      · cases hce
  have hnhi : (s.getX 12).toNat ≤ hi := by
    split at hcr
    · rename_i lo h' hr
      have := natRange_sound hb hr
      rw [hregs]; simp only [decide_eq_true_eq] at hcr; omega
    · cases hcr
  have hreg : SysM.inRegions w.regions (·.r) (s.getX 11).toNat (s.getX 12).toNat = true := by
    rw [hrs, hregs]
    exact inRegions_mono (accessOk_sound hb hrel.rf hacc) hnhi
  have hsys := doSyscall_write_file (c := c) (pos := pos) (M := M) e17 e10 hst hof hwr hreg
  -- the bytes
  have hbytes : ((List.range (s.getX 12).toNat).map fun k =>
      (M.read (BitVec.ofNat 64 ((s.getX 11).toNat + k))).toNat.toUInt8) = bs := by
    rw [← hbs, hn]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    have e : BitVec.ofNat 64 ((s.getX 11).toNat + k) = (ss.reg 11).eval (gam ρ (vals ρ ss.defs)) + BitVec.ofNat 64 k := by
      rw [← hregs]; apply BitVec.eq_of_toNat_eq; simp
    rw [e, ← hM, hmem, bufOk_sound hb ρ.mem ss.mem hbuf k (by omega) hk]
  dsimp only at hsys
  rw [hbytes] at hsys
  have hlen : (BitVec.ofInt 64 (bs.length : Int)) = (ss.reg 12).eval (gam ρ (vals ρ ss.defs)) := by
    rw [← hbs, List.length_map, List.length_range]
    rw [← hn, ← hregs, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hlen] at hsys
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst' hsys, rfl, rfl, ?_⟩
  exact hrt'

end RV64.User.Env.SymExec
