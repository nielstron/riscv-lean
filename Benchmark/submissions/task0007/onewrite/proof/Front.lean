import T7Spec

/-!
# From the entry to `openat`, and the failing `openat`

`front`: from the entry, through `read(0, &n, 1)` (either way), to the `openat`, where the
executor holds the state `mkN OPY a` (`merge_Z`, `merge_Y`) and input variable 0 holds `n`.
`failRun`: after an `openat` that failed, the run exits with 1; the executor needs two facts on the
way, that the result is negative and an error number (`fail_fact`).
-/

namespace Benchmark.Task0007
open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SymExec SysM

theorem front {cs : List Nat} {n : Nat} {L : Elf.Layout} {aLast ssH B0 bLast RD OPZ OPY : SState}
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
    (pC : SymPath (Prog.ofLayout cs n L) bLast.afterCall RD)
    (rF : RD.inputFree = true) (rT : isEcall (Prog.ofLayout cs n L) RD = true)
    (rOk : readOk (Prog.ofLayout cs n L) RD (Term.const 0) 1 = true)
    (rwf : (RD.afterRead (Term.const 0) 1).wf = true) (rwf1 : RD.afterCall.wf = true)
    (pZ : SymPath (Prog.ofLayout cs n L) (RD.afterCallIn 0 0) OPZ)
    (pY : SymPath (Prog.ofLayout cs n L) (RD.afterRead (Term.const 0) 1) OPY)
    {a : Term} {k : Nat} (hm : MergeOk (Prog.ofLayout cs n L) OPZ OPY a k)
    {wi : WorldInput} (hv : wi.Valid) (c : Choices) :
    Reaches c (entryState (Image.ofElfChunks cs n) wi c) (initWorld (Image.ofElfChunks cs n) wi)
      entryChoices (startMem (Image.ofElfChunks cs n) wi c)
      (fun s w _ M => w.os = os0 (T0 wi) ∧ w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧
        ∃ ρ, Sym (Prog.ofLayout cs n L) ρ (mkN OPY a) s w M ∧
          (ρ.var inBase).setWidth 8 = (wi.stdin.head?.getD 0).toBitVec) := by
  refine (to_read hlay hseg hwf0 pA hreset hloop hvi hrf hE pB tT t17 tav twf pC hv c).trans ?_
  rintro s w p M ⟨hos, hout, herr, hin, hd, ρ, h⟩
  have h0 : w.isStream 0 = true := by rw [isStream_of_os hos]; exact initWorld_stream0 _ _
  have h1 : w.isStream 1 = true := by rw [isStream_of_os hos]; exact initWorld_stream1 _ _
  refine (read_byte (c := c) (pos := p) h h0 h1 rF rT rOk rwf rwf1).trans ?_
  rintro s1 w1 p1 M1 ⟨hos1, hout1, herr1, hd1, ⟨he, ρ1, h1⟩ | ⟨b, rest, hbr, ρ1, h1, hb⟩⟩
  · refine (Sym.path h1.1 pZ).mono ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    obtain ⟨ρ', hN, h0'⟩ := merge_Z hm h2
    refine ⟨hos1.trans hos, hout1.trans hout, herr1.trans herr, hd1.trans hd, ρ', hN, ?_⟩
    rw [h0', ← hin, he]; rfl
  · refine (Sym.path h1.1 pY).mono ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine ⟨hos1.trans hos, hout1.trans hout, herr1.trans herr, hd1.trans hd, ρ1, merge_Y hm h2, ?_⟩
    rw [← hin, hbr]
    exact hb

/-! ## A failed `openat` -/

theorem sext_neg (x : BitVec 64) (h : 2 ^ 64 - 4095 ≤ x.toNat) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.signExtend 64 (0 : BitVec 12) + x)) = x := by
  have h0 : BitVec.signExtend 64 (0 : BitVec 12) = 0 := by decide
  rw [h0, show (0 : BitVec 64) + x = x from by simp]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  simp only [BitVec.toNat_setWidth, BitVec.msb_eq_decide]
  have hx := x.isLt
  simp
  rw [if_pos (by omega)]
  omega

/-- the two facts the executor needs after a failed `openat`, on `a1 = sext32 x` -/
theorem fail_fact {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {j v : Nat}
    (hd : ss.defs[j]? = some (.opImm .addiw 0 (Term.ofRef (.var v))))
    (hv : ss.vi[v]? = some ⟨2 ^ 64 - 4095, 2 ^ 64 - 1, 1⟩) {f : Fact}
    (hf : f = ⟨.blt, Term.ofRef (.atom j), Term.const 0, true⟩ ∨
      f = ⟨.bltu, Term.const (0 - 4096), Term.ofRef (.atom j), true⟩) :
    evalBranch f.op (f.a.eval (ss.Γ ρ)) (f.b.eval (ss.Γ ρ)) = f.res := by
  have hr := h.env v _ hv
  dsimp only at hr
  have e : (Term.ofRef (.atom j)).eval (ss.Γ ρ) = ρ.var v := by
    rw [Term.eval_ofRef, SState.Γ, gam_atom ρ hd (by simp [Def.wf, Def.args, Term.wf, Term.ofRef, Ref.wf])]
    simp only [Def.eval, Term.eval_ofRef, gam, evalOpImm, RV64.addiw]
    exact sext_neg _ hr.1
  rcases hf with rfl | rfl
  · simp only [e, Term.eval_const, evalBranch]
    rw [BitVec.slt_eq_decide]; simp [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]; omega
  · simp only [e, Term.eval_const, evalBranch]
    rw [BitVec.ult_eq_decide]; simp; omega

/-- what the generated run after a failed `openat` checks -/
structure FailOk (P : Prog) (G1 G2 GE : SState) (f1 f2 : Fact) (j v : Nat) : Prop where
  d1 : G1.defs[j]? = some (.opImm .addiw 0 (Term.ofRef (.var v)))
  v1 : G1.vi[v]? = some ⟨2 ^ 64 - 4095, 2 ^ 64 - 1, 1⟩
  d2 : G2.defs[j]? = some (.opImm .addiw 0 (Term.ofRef (.var v)))
  v2 : G2.vi[v]? = some ⟨2 ^ 64 - 4095, 2 ^ 64 - 1, 1⟩
  hf1 : f1 = ⟨.blt, Term.ofRef (.atom j), Term.const 0, true⟩ ∨
      f1 = ⟨.bltu, Term.const (0 - 4096), Term.ofRef (.atom j), true⟩
  hf2 : f2 = ⟨.blt, Term.ofRef (.atom j), Term.const 0, true⟩ ∨
      f2 = ⟨.bltu, Term.const (0 - 4096), Term.ofRef (.atom j), true⟩
  w1 : (addF G1 f1).wf = true
  w2 : (addF G2 f2).wf = true
  eT : isEcall P GE = true
  e17 : GE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)
  e10 : GE.reg 10 = Term.const 1

theorem failRun {c : Choices} {P : Prog} {ρ : Env} {G0 G1 G2 GE : SState} {f1 f2 : Fact} {j v : Nat}
    {s : State} {w : World} {pos : Nat} {M : Mem} (h : Sym P ρ G0 s w M)
    (p1 : SymPath P G0 G1) (p2 : SymPath P (addF G1 f1) G2) (p3 : SymPath P (addF G2 f2) GE)
    (hk : FailOk P G1 G2 GE f1 f2 j v) :
    ∃ n, runIO n s w c pos M = .done w (.exit 1) "exit_group" := by
  obtain ⟨n1, s1, w1, q1, M1, e1, hw1, hq1, h1⟩ := Sym.path (c := c) (pos := pos) h p1
  subst w1 q1
  have h1' : Sym P ρ (addF G1 f1) s1 w M1 :=
    ⟨h1.1, h1.2.1.addFact f1 hk.w1 (fail_fact h1.2.1 hk.d1 hk.v1 hk.hf1), h1.2.2⟩
  obtain ⟨n2, s2, w2, q2, M2, e2, hw2, hq2, h2⟩ := Sym.path (c := c) (pos := pos) h1' p2
  subst w2 q2
  have h2' : Sym P ρ (addF G2 f2) s2 w M2 :=
    ⟨h2.1, h2.2.1.addFact f2 hk.w2 (fail_fact h2.2.1 hk.d2 hk.v2 hk.hf2), h2.2.2⟩
  obtain ⟨n3, s3, w3, q3, M3, e3, hw3, hq3, h3⟩ := Sym.path (c := c) (pos := pos) h2' p3
  subst w3 q3
  refine ⟨1 + n3 + n2 + n1, ?_⟩
  rw [e1, e2, e3, exit_doneT h3 (symStep_of_isEcall hk.eT) hk.e17 0, hk.e10, Term.eval_const]
  rfl

/-! ## The whole run -/

/-- A program that reaches its `openat` in a state the executor holds as `N`, with `n` in input
variable 0, exits with 1 when `openat` fails, and writes `n` stars and exits with 0 when it
succeeds, runs as `G`. -/
theorem runsAs_of {img : Image} {P : Prog} {N : SState}
    (hfront : ∀ wi, wi.Valid → ∀ c, Reaches c (entryState img wi c) (initWorld img wi) entryChoices
      (startMem img wi c) (fun s w _ M => w.os = os0 (T0 wi) ∧ w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧
        ∃ ρ, Sym P ρ N s w M ∧ (ρ.var inBase).setWidth 8 = (wi.stdin.head?.getD 0).toBitVec))
    (hT : isEcall P N = true) (hk : OpenOk P N)
    (hfail : ∀ c ρ s w pos M, Sym P ρ (N.afterCallIn (2 ^ 64 - 4095) (2 ^ 64 - 1)) s w M →
      ∃ n, runIO n s w c pos M = .done w (.exit 1) "exit_group")
    (hok : ∀ (b : UInt8) c ρ s w pos M os1 i, Opened1 w os1 i → Sym P ρ (N.afterCallIn 3 3) s w M →
      (ρ.var inBase).setWidth 8 = b.toBitVec →
      ∃ n, Observe (runIO n s w c pos M) = some ⟨view { os1 with oss_fs_state := fin os1 b.toNat }, [], [], .exit 0⟩) :
    RunsAs img := by
  intro wi hv c
  obtain ⟨n0, s, w, p, M, e, hos, hout, herr, hd, ρ, hN, hb⟩ := hfront wi hv c
  have hr := Reaches.openN (c := c) (pos := p) hN (symStep_of_isEcall hT) hk hos
  rw [hos] at hr
  refine ⟨p, ?_⟩
  suffices hs : ∃ n, Observe (runIO n s w c p M) = some (G wi (c.next p)) by
    obtain ⟨n, hn⟩ := hs
    exact ⟨n + n0, by rw [runImage_eq, e n]; exact hn⟩
  unfold G
  generalize openRes (os0 (T0 wi)) (c.next p) = r at hr ⊢
  cases r with
  | unsup os' =>
    obtain ⟨w', why, e', hos', hout', herr'⟩ := hr 0
    exact ⟨0 + 1, by rw [e']; simp only [Observe, hos', hout', herr', hout, herr]⟩
  | err n os1 =>
    refine ends_of_reaches hr ?_
    rintro s' w' p' M' ⟨⟨pk, rfl⟩, ρ', h', -⟩
    obtain ⟨m, hm⟩ := hfail c ρ' s' _ p' M' h'
    exact ⟨m, by rw [hm]; simp only [Observe, hout, herr]⟩
  | ok os1 =>
    obtain ⟨⟨i, hof⟩, hr⟩ := hr
    refine ends_of_reaches hr ?_
    rintro s' w' p' M' ⟨⟨pk, rfl⟩, ρ', h', hρ⟩
    exact hok (wi.stdin.head?.getD 0) c ρ' s' _ p' M' os1 i ⟨rfl, hout, herr, hd, hof⟩ h' (by rw [hρ]; exact hb)

end Benchmark.Task0007
