import CommonSym

/-!
# The steps every run of the two programs takes

(Copied from task0009/chunked `proof/Start.lean`, shared. The start-up and `exit_group` parts follow task0008's `Start.lean`; the positions of the choices
are kept here, and the path calls are general.)

* `to_open`: the start-up of a static musl program, to the `openat` of `in`, at position 17;
* `Sym.cstr`: a constant string in memory, which the executor reads (`strOk`);
* `Sym.pathCall`: `openat` or `unlinkat` of such a string: it ends the run (unsupported), or
  returns the value `callR` gives;
* `err_fact`: the branches on a failed call's result that the executor leaves open;
* `exit_doneT`, `Ends`: `exit_group`, and the end of a run.
-/

namespace RV64.User.Env.SymExec

open RV64.User Sibyl Benchmark.Common

/-! ## Start-up -/

theorem Reaches.tidP {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address)) (hp : w.pid = none)
    (hav : ss.avoids [(ss.vi.length, Term.const 0)] = true) (hwf : ss.afterCall.wf = true) :
    Reaches c s w pos M (fun s' w' pos' M' => w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧
      w'.dirs = w.dirs ∧ pos' = pos + 1 ∧ ∃ ρ', Sym P ρ' ss.afterCall s' w' M') := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  have hsys := Benchmark.Common.doSyscall_tid (c := c) (pos := pos) (M := M) e17 hp
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, rfl, rfl, rfl, rfl, _, hrs,
    hrel.fresh (BitVec.ofInt 64 ((1 + c.next pos % (2 ^ 31 - 1) : Nat) : Int))
      (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf, by rw [setX_mem]; exact hM⟩

/-- runs of the executor chained -/
theorem Sym.path {c : Choices} {P : Prog} {ρ : Env} {a b : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ a s w M) (hp : SymPath P a b) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ Sym P ρ b s' w' M') := by
  induction hp generalizing s M with
  | refl => exact Reaches.refl ⟨rfl, rfl, h⟩
  | step hr _ ih =>
    refine (Reaches.sym (c := c) (pos := pos) h hr).trans ?_
    rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
    exact ih h1

/-- the initial state of the runs, whatever the image -/
def os0 (wi : WorldInput) : dh_os_state :=
  { dh_init_state .ARCH_LINUX true with
    oss_fs_state := buildTree wi.initTree (dh_init_state .ARCH_LINUX true).oss_fs_state }

theorem initWorld_os (img : Image) (wi : WorldInput) : (initWorld img wi).os = os0 wi := rfl
theorem os0_init (wi : WorldInput) : InitTables (os0 wi) := ⟨rfl, rfl, rfl⟩

/-- **Start-up**: from the entry to the state `OP` (the `openat` of `in`), at position 17 -/
theorem to_open {cs : List Nat} {n : Nat} {L : Elf.Layout} {aLast ssH B0 bLast OP : SState}
    (hlay : Elf.layout ⟨chunkByte cs n, n⟩ = .ok L) (hseg : SegsOk n L = true)
    (hwf0 : (entrySState L).wf = true)
    (pA : SymPath (Prog.ofLayout cs n L) (entrySState L) aLast)
    {u7 u8 : Term} (hreset : resetOk aLast ssH [(6, Term.const 0), (7, u7), (8, u8)] = true)
    (hloop : argvLoopOk (Prog.ofLayout cs n L) ssH = true) (hvi : ssH.vi = argvVi)
    (hrf : ssH.rf = [(strJ, stackTop - 2 ^ 22, stackTop - 1)])
    (hE : lpE (Prog.ofLayout cs n L) ssH = B0)
    (pB : SymPath (Prog.ofLayout cs n L) B0 bLast) (tT : isEcall (Prog.ofLayout cs n L) bLast = true)
    (t17 : bLast.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address))
    (tav : bLast.avoids [(bLast.vi.length, Term.const 0)] = true) (twf : bLast.afterCall.wf = true)
    (pC : SymPath (Prog.ofLayout cs n L) bLast.afterCall OP)
    {wi : WorldInput} (hv : wi.Valid) (c : Choices) :
    Reaches c (entryState (Image.ofElfChunks cs n) wi c) (initWorld (Image.ofElfChunks cs n) wi)
      entryChoices (startMem (Image.ofElfChunks cs n) wi c)
      (fun s w pos M => w.os = os0 wi ∧ w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧ pos = 17 ∧
        ∃ ρ, Sym (Prog.ofLayout cs n L) ρ OP s w M) := by
  rw [image_ofElfChunks hlay]
  have h := start_sym (cs := cs) (n := n) (L := L) (c := c) hseg hwf0 hv
  refine (Sym.path h pA).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  have hinv := argv_reset (u6 := Term.const 0) (u7 := u7) (u8 := u8) (j := 0) hv rfl (fun _ _ => rfl) h
    (Nat.zero_le _) (by simp) hreset hvi hrf
  refine (argv_loop hv hloop _ 0 _ _ _ _ rfl hinv).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, _, h⟩
  rw [hE] at h
  refine (Sym.path h pB).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  refine (Reaches.tidP h (symStep_of_isEcall tT) t17 rfl tav twf).trans ?_
  rintro _ _ _ _ ⟨hos, hout, herr, hd, hpos, _, h⟩
  refine (Sym.path h pC).mono ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  exact ⟨hos, hout, herr, hd, hpos, _, h⟩

/-! ## `exit_group` -/

/-- `exit_group` with the status the executor holds in `a0`, whatever term it is. -/
theorem exit_doneT {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)) (fuel : Nat) :
    runIO (fuel + 1) s w c pos M =
      .done w (.exit (((ss.reg 10).eval (ss.Γ ρ)).toNat % 256).toUInt8) "exit_group" := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_exit_group := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = (ss.reg 10).eval (ss.Γ ρ) := hrel.regs 10
  rw [runIO_ecall_done hw hst (doSyscall_exit_group (c := c) (pos := pos) (w := w) (M := M) e17), e10]

/-- `exit_group(k)` -/
theorem exit_const {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)) {k : Nat} (hk : k < 256)
    (h10 : ss.reg 10 = Term.const (BitVec.ofNat 64 k)) (fuel : Nat) :
    runIO (fuel + 1) s w c pos M = .done w (.exit k.toUInt8) "exit_group" := by
  rw [exit_doneT h hs h17, h10, Term.eval_const, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]

/-- The value of atom `j` is the value of its definition. -/
theorem gam_atom (ρ : Env) {defs : List Def} {j : Nat} {d : Def} (hd : defs[j]? = some d)
    (hw : d.wf j = true) : gam ρ (vals ρ defs) (.atom j) = d.eval (gam ρ (vals ρ defs)) ρ.mem := by
  have hj : j < defs.length := by
    rcases Nat.lt_or_ge j defs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hd; cases hd
  have hg : Grows (defs.take (j + 1)) defs := ⟨defs.drop (j + 1), (List.take_append_drop _ _).symm⟩
  obtain ⟨zs, hz⟩ := vals_grows ρ hg
  have ht : defs.take (j + 1) = defs.take j ++ [d] := by
    rw [List.take_succ, hd]; rfl
  rw [ht, vals_append] at hz
  have hl : (vals ρ (defs.take j)).length = j := by
    rw [vals_length, List.length_take]; omega
  show (vals ρ defs).getD j 0 = _
  rw [hz, List.append_assoc, Def.eval_append ρ _ _ (by rw [hl]; exact hw)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hl]

/-! ## Heads with variables the executor cannot bound (task0008's `Start.lean`) -/

/-- `envFits`, except for the variables `skip` (the proof bounds them) and variables of full range -/
def envFitsX (ss ssT : SState) (F : List (Nat × Term)) (skip : List Nat) : Bool :=
  F.all fun p => skip.contains p.1 || match ssT.vi[p.1]? with
    | some v => (v.lo == 0 && v.hi == 2 ^ 64 - 1 && v.al == 1) || match factRange ss.vi ss.defs ss.facts p.2 with
      | some (lo, hi) => decide (v.lo ≤ lo) && decide (hi ≤ v.hi) && v.al == 1
      | none => false
    | none => true

theorem Rel.envFitsX {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {ssT : SState}
    {F : List (Nat × Term)} {skip : List Nat} (hok : envFitsX ss ssT F skip = true)
    (hskip : ∀ i ∈ skip, ∀ u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0) :
    ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0 := by
  intro i u v hl hv
  have := List.all_eq_true.mp hok _ (lookupF_mem hl)
  simp only [Bool.or_eq_true] at this
  rcases this with hs | this
  · exact hskip i (by simpa using hs) u v hl hv
  rw [hv] at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with ⟨⟨h1, h2⟩, h3⟩ | this
  · have := (u.eval (ss.Γ ρ)).isLt
    refine ⟨by omega, by omega, by rw [h3]; exact Nat.mod_one _⟩
  split at this
  · rename_i lo hi hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    have hr' : lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ hi :=
      factRange_sound (boundsOk ρ ss.vi ss.defs h.env) h.facts hr
    refine ⟨by omega, by omega, ?_⟩
    rw [this.2]; exact Nat.mod_one _
  · cases this

/-! ## A run's end -/

/-- the run from here ends with the observation `o` -/
def Ends (c : Choices) (o : Observation) (s : State) (w : World) (pos : Nat) (M : Mem) : Prop :=
  ∃ w' f why, (∀ fuel, runIO (fuel + 1) s w c pos M = .done w' f why) ∧
    (⟨view w'.os, w'.out, w'.err, f⟩ : Observation) = o

theorem Reaches.ends {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem} {o : Observation}
    (h : Reaches c s w pos M (Ends c o)) : ∃ n, Observe (runIO n s w c pos M) = some o := by
  obtain ⟨n, s', w', p', M', e, w'', f, why, hd, ho⟩ := h
  refine ⟨0 + 1 + n, ?_⟩
  rw [e, hd 0]
  simp only [Observe, ho]

/-! ## Constant strings -/

theorem Rel.constByte {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {a : BitVec 64}
    {k : BitVec 64} (hr : (readSym P ss.vi ss.mem (Term.const a) 1 ss.defs).1 = some (Term.const k)) :
    (s.mem a).toNat = k.toNat := by
  rcases hr' : readSym P ss.vi ss.mem (Term.const a) 1 ss.defs with ⟨t0, d'⟩
  rw [hr'] at hr
  simp only at hr
  subst hr
  have e := h.readByte (by simp [Term.const, Term.wf]) hr'
  rw [Term.eval_const, Term.eval_const] at e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_setWidth] at this
  rwa [Nat.mod_eq_of_lt (by have := (s.mem a).isLt; omega)] at this

/-- the executor reads the string `p` and a zero at `a` -/
def strOk (P : Prog) (ss : SState) (a : Nat) (p : ByteSeq) : Bool :=
  decide (a + p.length + 1 < 2 ^ 64) &&
  (List.range (p.length + 1)).all fun i =>
    (readSym P ss.vi ss.mem (Term.const (BitVec.ofNat 64 (a + i))) 1 ss.defs).1 ==
      some (Term.const (BitVec.ofNat 64 ((p ++ [0]).getD i 0).toNat)) &&
    accessOk P ss.vi ss.defs ss.rf (·.r) (Term.const (BitVec.ofNat 64 (a + i))) 1

theorem Sym.cstr {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) {a : Nat} {p : ByteSeq} (hok : strOk P ss a p = true)
    (hz : ∀ b ∈ p, b ≠ 0) (hlen : p.length < LinuxAbi.PATH_MAX) : CStr w M a p := by
  obtain ⟨hrs, hrel, hM⟩ := h
  simp only [strOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hok
  obtain ⟨ha, hall⟩ := hok
  refine ⟨hz, hlen, fun i hi => ?_⟩
  obtain ⟨hr, hacc⟩ := hall i hi
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  have e : (BitVec.ofNat 64 (a + i)).toNat = a + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · have := accessOk_sound hb hrel.rf hacc
    rw [Term.eval_const, e] at this
    rw [hrs]; exact this
  · have := hrel.constByte hr
    rw [hM] at this
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ((p ++ [0]).getD i 0).toNat_lt; omega)]
    simp

/-! ## Path calls -/

/-- what a path call does: end the run, or return -/
def CallEnd (c : Choices) (s : State) (w : World) (pos : Nat) (M : Mem) (nr : Nat) : CallR → Prop
  | .stop os' => ∃ w' why, (∀ fuel, runIO (fuel + 1) s w c pos M = .done w' (.unsupported nr) why) ∧
      w'.os = os' ∧ w'.out = w.out ∧ w'.err = w.err
  | .ret v os' => ∃ pk, Reaches c s w pos M (fun s' w' pos' M' =>
      s' = { s.setX 10 (BitVec.ofInt 64 v) with pc := s.pc + 4 } ∧ w' = { w with os := os', picks := pk } ∧
      pos' = pos + 1 ∧ M' = M)

/-- **A path call**, from the state of the machine: it ends the run, or returns -/
theorem Sym.callStep {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall) {nr : Nat} {r : CallR}
    (hsys : CallStep nr s w pos M r (((doSyscall.run c).run).run ⟨s, w, pos, M⟩)) :
    CallEnd c s w pos M nr (r) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  cases r with
  | stop os' =>
    obtain ⟨why, σ', e, hos, hout, herr⟩ := hsys
    exact ⟨σ'.w, why, fun fuel => runIO_ecall_done hw hst e, hos, hout, herr⟩
  | ret v os' =>
    obtain ⟨pk, e⟩ := hsys
    exact ⟨pk, 1, _, _, _, _, fun fuel => runIO_ecall hw hst e, rfl, rfl, rfl, rfl⟩

/-- the facts about the state at an `openat` or `unlinkat` of the string at `a` -/
structure PathFacts (P : Prog) (ss : SState) (nr a : Nat) (p : ByteSeq) : Prop where
  ecall : symStep P ss = .ecall
  r17 : ss.reg 17 = Term.const (BitVec.ofNat 64 nr)
  r10 : ss.reg 10 = Term.const 0xffffffffffffff9c#64
  r11 : ss.reg 11 = Term.const (BitVec.ofNat 64 a)
  a64 : a < 2 ^ 64
  str : strOk P ss a p = true

theorem PathFacts.regs {P : Prog} {ρ : Env} {ss : SState} {s : State} {nr a : Nat} {p : ByteSeq}
    (hf : PathFacts P ss nr a p) (hrel : Rel P ρ ss s) (hnr : nr < 2 ^ 64) :
    (s.getX 17).toNat = nr ∧ ((s.getX 10).setWidth 32).toInt = -100 ∧ (s.getX 11).toNat = a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hrel.regs, hf.r17, Term.eval_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnr]
  · rw [hrel.regs, hf.r10, Term.eval_const]; rfl
  · rw [hrel.regs, hf.r11, Term.eval_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf.a64]

theorem Sym.openat {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) {a fl0 : Nat} {p : ByteSeq} {fl : UInt32}
    {mode : Option file_perm} (hf : PathFacts P ss LinuxAbi.SYS_openat a p)
    (h12 : ss.reg 12 = Term.const (BitVec.ofNat 64 fl0)) (hfl : fl0 < 2 ^ 64)
    (ha : OpenArgs fl0 (s.getX 13).toNat fl mode)
    (hz : ∀ b ∈ p, b ≠ 0) (hlen : p.length < LinuxAbi.PATH_MAX) (hl : longName p = false) :
    CallEnd c s w pos M LinuxAbi.SYS_openat (callR w.os (.OS_OPEN (.CS_Some p) fl mode) p (c.next pos)) := by
  obtain ⟨e17, e10, e11⟩ := hf.regs h.2.1 (by decide)
  have e12 : (s.getX 12).toNat = fl0 := by
    rw [h.2.1.regs, h12, Term.eval_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfl]
  exact Sym.callStep h hf.ecall
    (doSyscall_openat (c := c) (pos := pos) e17 e10 e11 e12 rfl (h.cstr hf.str hz hlen) hl ha)

theorem Sym.unlinkat {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) {a : Nat} {p : ByteSeq}
    (hf : PathFacts P ss LinuxAbi.SYS_unlinkat a p) (h12 : ss.reg 12 = Term.const 0)
    (hz : ∀ b ∈ p, b ≠ 0) (hlen : p.length < LinuxAbi.PATH_MAX) (hl : longName p = false) :
    CallEnd c s w pos M LinuxAbi.SYS_unlinkat (callR w.os (.OS_UNLINK (.CS_Some p)) p (c.next pos)) := by
  obtain ⟨e17, e10, e11⟩ := hf.regs h.2.1 (by decide)
  have e12 : (s.getX 12).toNat = 0 := by
    rw [h.2.1.regs, h12, Term.eval_const]; rfl
  exact Sym.callStep h hf.ecall
    (doSyscall_unlinkat (c := c) (pos := pos) e17 e10 e11 e12 (h.cstr hf.str hz hlen) hl)

/-! ## Failed calls -/

def errLo : Nat := 2 ^ 64 - 4095
def errHi : Nat := 2 ^ 64 - 1

/-- `sext.w` of a failed call's result is the result -/
theorem err_le {x : BitVec 64} (h : errLo ≤ x.toNat) : (0xfffffffffffff001#64 : BitVec 64) ≤ x := by
  rw [BitVec.le_def]; unfold errLo at h; simpa using h

theorem addiw_err (x : BitVec 64) (h : errLo ≤ x.toNat) : RV64.addiw 0 x = x := by
  have h' := err_le h
  unfold RV64.addiw
  bv_decide

theorem blt_err (x : BitVec 64) (h : errLo ≤ x.toNat) : evalBranch .blt x 0 = true := by
  have h' := err_le h
  unfold evalBranch
  simp only
  bv_decide

theorem bltu_err (x : BitVec 64) (h : errLo ≤ x.toNat) :
    evalBranch .bltu 0xfffffffffffff000#64 x = true := by
  have h' := err_le h
  unfold evalBranch
  simp only
  bv_decide

/-- the value `retEv` gives a failed call -/
theorem err_range {v : Int} (h1 : v < 0) (h2 : -4095 ≤ v) :
    errLo ≤ (BitVec.ofInt 64 v).toNat ∧ (BitVec.ofInt 64 v).toNat ≤ errHi := by
  unfold errLo errHi
  rw [BitVec.toNat_ofInt]
  omega

end RV64.User.Env.SymExec
