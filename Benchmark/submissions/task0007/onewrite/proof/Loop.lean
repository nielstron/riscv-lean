import T7Front
import T7Arith

/-!
# One pass of the baseline's loop

`for (unsigned i = 0; i < n; i++) write(fd, "*", 1);` The loop head `Hd` (generated) has a variable
`iv` for the word `i`; from it a pass reaches the branch `i >= n` (`X`). Taken, the run closes the
file (`XC`) and exits with 0 (`XE`); not taken, it writes one star (`XW`) and comes back to the head
(`CT`), which resets to the head `Ht` with `i + 1` in variable `iv'` (`F`). `PassOk` is what the
generated runs check; `pass` is the step of the loop's induction.
-/

namespace Benchmark.Task0007
open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SymExec SysM

/-- a word loaded with `lw`: `extract` then `sext` -/
theorem lw_atoms {ρ : Env} {ss : SState} {j v : Nat}
    (h1 : ss.defs[j]? = some (.extract 0 32 (Term.ofRef (.var v))))
    (h2 : ss.defs[j + 1]? = some (.sext 32 (Term.ofRef (.atom j)))) :
    ss.Γ ρ (.atom (j + 1)) = lw (ρ.var v) := by
  rw [SState.Γ, gam_atom ρ h2 (by simp [Def.wf, Def.args, Term.wf, Term.ofRef, Ref.wf])]
  simp only [Def.eval, Term.eval_ofRef]
  rw [gam_atom ρ h1 (by simp [Def.wf, Def.args, Term.wf, Term.ofRef, Ref.wf])]
  simp only [Def.eval, Term.eval_ofRef, gam, lw]

/-- the byte `n`, loaded with `lbu` from input variable 0 -/
theorem lbu_atom {ρ : Env} {ss : SState} {j : Nat} {b : UInt8}
    (h : ss.defs[j]? = some (.extract 0 8 (Term.ofRef (.var inBase))))
    (hb : (ρ.var inBase).setWidth 8 = b.toBitVec) :
    ss.Γ ρ (.atom j) = b.toBitVec.setWidth 64 := by
  rw [SState.Γ, gam_atom ρ h (by simp [Def.wf, Def.args, Term.wf, Term.ofRef, Ref.wf])]
  simp only [Def.eval, Term.eval_ofRef, gam, BitVec.ushiftRight_zero, hb]

theorem inBase_subst {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64}
    (hF : F.all (·.1 < inBase) = true) : (ρ.subst F Γ).var inBase = ρ.var inBase := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  simp only [Env.subst]
  rw [lookupF_none (fun p hp => by have := hF p hp; omega)]

/-- a run that first goes to `s'` -/
theorem reaches_pre {c : Choices} {s s' : State} {w w' : World} {pos pos' : Nat} {M M' : Mem} {n : Nat}
    {Q : State → World → Nat → Mem → Prop} (e : ∀ fuel, runIO (fuel + n) s w c pos M = runIO fuel s' w' c pos' M')
    (h : Reaches c s' w' pos' M' Q) : Reaches c s w pos M Q := by
  obtain ⟨m, s2, w2, p2, M2, e2, hq⟩ := h
  exact ⟨m + n, s2, w2, p2, M2, fun fuel => by rw [← Nat.add_assoc, e, e2], hq⟩

theorem subst_var {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {i : Nat} {u : Term}
    (h : lookupF F i = some u) : (ρ.subst F Γ).var i = u.eval Γ := by
  simp only [Env.subst, h]

structure PassOk (P : Prog) (X XC XE XW CT Ht : SState) (F : List (Nat × Term)) (iv iv' ja jn jc : Nat) :
    Prop where
  x10 : X.reg 10 = Term.ofRef (.atom (ja + 1))
  xa : X.defs[ja]? = some (.extract 0 32 (Term.ofRef (.var iv)))
  xb : X.defs[ja + 1]? = some (.sext 32 (Term.ofRef (.atom ja)))
  x11 : X.reg 11 = Term.ofRef (.atom jn)
  xn : X.defs[jn]? = some (.extract 0 8 (Term.ofRef (.var inBase)))
  wT : (addF X ⟨.bgeu, X.reg 10, X.reg 11, true⟩).wf = true
  wF : (addF X ⟨.bgeu, X.reg 10, X.reg 11, false⟩).wf = true
  cT : isEcall P XC = true
  cOk : CloseOk XC 11
  eT : isEcall P XE = true
  e17 : XE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)
  e10 : XE.reg 10 = Term.const 0
  wE : isEcall P XW = true
  wOk : WriteOk P XW 1 11
  w12 : XW.reg 12 = Term.const 1
  wlen : XW.vi.length < inBase
  ivlt : iv < XW.vi.length
  r : resetOk CT Ht F = true
  en : envFits CT Ht F = true
  rf : rfFits CT Ht F = true
  lk : lookupF F iv' = some (Term.ofRef (.atom (jc + 2)))
  c1 : CT.defs[jc]? = some (.extract 0 32 (Term.ofRef (.var iv)))
  c2 : CT.defs[jc + 1]? = some (.sext 32 (Term.ofRef (.atom jc)))
  c3 : CT.defs[jc + 2]? = some (.opImm .addiw 1 (Term.ofRef (.atom (jc + 1))))

/-- the end of the run: `close`, then `exit_group(0)` -/
theorem finish {c : Choices} {P : Prog} {ρ : Env} {XC XE : SState} {s : State} {w : World} {pos : Nat}
    {M : Mem} (h : Sym P ρ XC s w M) (cT : isEcall P XC = true) (cOk : CloseOk XC 11)
    (pE : SymPath P (XC.afterCallIn 0 0) XE) (eT : isEcall P XE = true)
    (e17 : XE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)) (e10 : XE.reg 10 = Term.const 0)
    {pps : PPS} {fid : ty_fid} {fst : FST} {i : dh_file_ref} (hf : OpenFile w.os pps 3 fid fst i)
    (hd : w.dirs = []) (hout : w.out = []) (herr : w.err = []) :
    ∃ n, Observe (runIO n s w c pos M) = some ⟨view w.os, [], [], .exit 0⟩ := by
  refine ends_of_reaches (Reaches.close3 (c := c) (pos := pos) h (symStep_of_isEcall cT) cOk hf
    (by rw [hd]; rfl)) ?_
  rintro s1 w1 p1 M1 ⟨hfs, ho, he, ρ1, h1⟩
  obtain ⟨n, s2, w2, p2, M2, e, hw2, hp2, h2⟩ := Sym.path (c := c) (pos := p1) h1 pE
  subst w2 p2
  refine ⟨1 + n, ?_⟩
  rw [e, exit_doneT h2 (symStep_of_isEcall eT) e17 0, e10, Term.eval_const]
  simp only [Observe, ho, he, hout, herr, view_fs hfs]
  rfl

/-- **One pass.** From the head at `i = k ≤ n`, with `k` stars written: if `n ≤ k`, the run ends
with `n` stars in the file and status 0; otherwise it reaches the head `Ht` with `i = k + 1`. -/
theorem pass {c : Choices} {P : Prog} {Hd X XC XE XW CT Ht : SState} {F : List (Nat × Term)}
    {iv iv' ja jn jc : Nat}
    (pX : SymPath P Hd X) (pT : SymPath P (addF X ⟨.bgeu, X.reg 10, X.reg 11, true⟩) XC)
    (pE : SymPath P (XC.afterCallIn 0 0) XE) (pF : SymPath P (addF X ⟨.bgeu, X.reg 10, X.reg 11, false⟩) XW)
    (pB : SymPath P (XW.afterCallIn 0 1) CT) (hk : PassOk P X XC XE XW CT Ht F iv iv' ja jn jc)
    {w1 : World} {os1 : dh_os_state} {i : dh_file_ref} (hO : Opened1 w1 os1 i) (b : UInt8) (k : Nat)
    {ρ : Env} {s : State} {pos : Nat} {M : Mem} (h : Sym P ρ Hd s (wk w1 k) M)
    (hb : (ρ.var inBase).setWidth 8 = b.toBitVec) (hi : lo32 (ρ.var iv) = k) (hkb : k ≤ b.toNat) :
    (b.toNat ≤ k → ∃ n, Observe (runIO n s (wk w1 k) c pos M) =
        some ⟨view { os1 with oss_fs_state := fin os1 b.toNat }, [], [], .exit 0⟩) ∧
    (k < b.toNat → Reaches c s (wk w1 k) pos M (fun s' w' _ M' => w' = wk w1 (k + 1) ∧
        ∃ ρ', Sym P ρ' Ht s' w' M' ∧ (ρ'.var inBase).setWidth 8 = b.toBitVec ∧ lo32 (ρ'.var iv') = k + 1)) := by
  have hb8 := b.toNat_lt
  obtain ⟨n1, s1, w1', p1, M1, e1, hw1, hp1, h1⟩ := Sym.path (c := c) (pos := pos) h pX
  subst w1' p1
  have hbr : evalBranch .bgeu ((X.reg 10).eval (X.Γ ρ)) ((X.reg 11).eval (X.Γ ρ)) =
      decide (b.toNat ≤ k) := by
    rw [hk.x10, hk.x11, Term.eval_ofRef, Term.eval_ofRef, lw_atoms hk.xa hk.xb, lbu_atom hk.xn hb,
      bgeu_lw _ _ (by omega), hi]
    rfl
  obtain ⟨hfs, hout, herr, hdirs, pps, fid, fst, i', hof⟩ := hO.wkEq k
  constructor
  · intro hle
    have h1' : Sym P ρ (addF X ⟨.bgeu, X.reg 10, X.reg 11, true⟩) s1 (wk w1 k) M1 :=
      ⟨h1.1, h1.2.1.addFact _ hk.wT (by rw [hbr]; simpa using hle), h1.2.2⟩
    obtain ⟨n2, s2, w2, p2, M2, e2, hw2, hp2, h2⟩ := Sym.path (c := c) (pos := pos) h1' pT
    subst w2 p2
    obtain ⟨n3, hn3⟩ := finish (c := c) (pos := pos) h2 hk.cT hk.cOk pE hk.eT hk.e17 hk.e10 hof hdirs hout herr
    refine ⟨n3 + n2 + n1, ?_⟩
    rw [e1, e2, hn3, view_fs (os' := { os1 with oss_fs_state := fin os1 b.toNat }) (by
      rw [hfs, show k = b.toNat by omega])]
  · intro hlt
    have h1' : Sym P ρ (addF X ⟨.bgeu, X.reg 10, X.reg 11, false⟩) s1 (wk w1 k) M1 :=
      ⟨h1.1, h1.2.1.addFact _ hk.wF (by rw [hbr]; simpa using hlt), h1.2.2⟩
    obtain ⟨n2, s2, w2, p2, M2, e2, hw2, hp2, h2⟩ := Sym.path (c := c) (pos := pos) h1' pF
    subst w2 p2
    have hW := Reaches.writeFile (c := c) (pos := pos) h2 (symStep_of_isEcall hk.wE) hk.wOk
      (wk_target hO.target k) (by rw [hk.w12, Term.eval_const]; decide)
    rw [hk.w12, Term.eval_const, show BitVec.toNat (1 : BitVec 64) = 1 from rfl, wk_succ hO.target] at hW
    refine reaches_pre (n := n2 + n1) (fun fuel => by rw [← Nat.add_assoc, e1, e2]) (hW.trans ?_)
    rintro s4 w4 p4 M4 ⟨rfl, ρ4, h4, hρ4⟩
    obtain ⟨n5, s5, w5, p5, M5, e5, hw5, hp5, h5⟩ := Sym.path (c := c) (pos := p4) h4 pB
    subst w5 p5
    have hR := h5.2.1.reset hk.r (Rel.envFits h5.2.1 hk.en) (Rel.rfFits h5.2.1 hk.rf)
    refine ⟨n5, s5, _, p4, M5, e5, rfl, _, ⟨h5.1, hR, h5.2.2⟩, ?_, ?_⟩
    · rw [inBase_subst (resetOk_inBase hk.r), hρ4 _ (by have := hk.wlen; omega)]
      exact hb
    · have hv := hρ4 iv (by have := hk.ivlt; omega)
      rw [subst_var hk.lk, Term.eval_ofRef]
      have e : CT.Γ ρ4 (.atom (jc + 2)) = evalOpImm .addiw 1 (lw (ρ4.var iv)) := by
        rw [SState.Γ, gam_atom ρ4 hk.c3 (by simp [Def.wf, Def.args, Term.wf, Term.ofRef, Ref.wf])]
        simp only [Def.eval, Term.eval_ofRef]
        rw [← SState.Γ, lw_atoms hk.c1 hk.c2]
      rw [e, lo32_addiw, hv, hi]
      exact Nat.mod_eq_of_lt (by omega)

end Benchmark.Task0007
