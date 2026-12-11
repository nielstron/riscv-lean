import T6Read
import T6Spec
import T6Arith
import T6BaseRun

/-!
# The baseline writes `starsOut stdin` and exits with 0

After its `read(0, &n, 1)` the baseline, at the end of input, writes the newline and exits with 0.
After reading `n` it runs the loop `for (i = 0; i < n; i++) write(1, "*", 1)`, then writes the
newline and exits with 0.

The loop head `H` (generated, `emit.lean`) has a variable for the word `i` (variable 15), and for
the registers and the stack word that differ from pass to pass. From the head a pass reaches the
branch `i >= n` (`X`). Taken, the run writes the newline (`WN`) and goes to `exit_group(0)` (`XE`);
not taken, it writes a star (`WS`) and comes back to the head (`CT`), which resets to `H` with
`i + 1` (`F1`). The kernel checks these runs and resets by computation; the invariant
`lo32 i = k ≤ n`, the induction on `n - k` and the output (`w.out` grows by one star per pass) are
proved here.
-/

namespace Benchmark.Task0006.BaseRun
open RV64.User RV64.User.Env RV64.User.Env.SymExec

/-! ## The runs, checked by computation -/

theorem hlay : Elf.layout ⟨chunkByte cs csSize, csSize⟩ = .ok L := hL ▸ layout_eq (by decide +kernel)
theorem hseg : SegsOk csSize L = true := by decide +kernel
theorem hwf0 : (entrySState L).wf = true := by decide +kernel
theorem hreset : resetOk aLast ssH [(6, Term.const 0), (7, aLast.reg 15),
    (8, ((dedup aLast.mem).head?.map (·.val)).getD (Term.const 0))] = true := by decide +kernel
theorem hloop : argvLoopOk P ssH = true := by decide +kernel
theorem hvi : ssH.vi = argvVi := by decide +kernel
theorem hrf : ssH.rf = [(strJ, stackTop - 2 ^ 22, stackTop - 1)] := by decide +kernel
theorem tT : isEcall P bLast = true := by decide +kernel
theorem t17 : bLast.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address) := by decide +kernel
theorem tav : bLast.avoids [(bLast.vi.length, Term.const 0)] = true := by decide +kernel
theorem twf : bLast.afterCall.wf = true := by decide +kernel
-- the read
theorem rF : RD.inputFree = true := by decide +kernel
theorem rT : isEcall P RD = true := by decide +kernel
theorem rOk : readOk P RD (Term.const 0) 1 = true := by decide +kernel
theorem rwf : (RD.afterRead (Term.const 0) 1).wf = true := by decide +kernel
theorem rwf1 : RD.afterCall.wf = true := by decide +kernel
-- the end of input: write(1, "\n", 1), exit_group(0)
theorem zwT : isEcall P ZW = true := by decide +kernel
theorem zwOk : writeOk P ZW 1 = true := by decide +kernel
theorem zwR : readOut P ZW.vi ZW.mem (ZW.reg 11) 1 ZW.defs = some (tsZ, dZ) := by decide +kernel
theorem zwwf : (ZW.afterWrite 1 dZ).wf = true := by decide +kernel
theorem zT : isEcall P ZE = true := by decide +kernel
theorem z17 : ZE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem z10 : ZE.reg 10 = Term.const 0 := by decide +kernel

/-- the input position after the read -/
def ip : Term := (Term.const 0).add (Term.ofRef (.var RD.vi.length))
theorem ipw : ip.wf 0 = true := by decide +kernel

-- into the loop: `i = 0`
theorem r0 : resetOk S1 H F0 = true := by decide +kernel
theorem en0 : envFits S1 H F0 = true := by decide +kernel
theorem rf0 : rfFits S1 H F0 = true := by decide +kernel
theorem ip0 : (ip.subst F0).same ip = true := by decide +kernel
theorem lk0 : lookupF F0 15 = some (Term.const 0) := by decide +kernel
-- the head to the branch: `bgeu i, n`
theorem x10 : X.reg 10 = Term.ofRef (.atom 2) := by decide +kernel
theorem x11 : X.reg 11 = Term.ofRef (.atom 3) := by decide +kernel
theorem xd1 : X.defs[1]? = some (.extract 0 32 (Term.ofRef (.var 15))) := by decide +kernel
theorem xd2 : X.defs[2]? = some (.sext 32 (Term.ofRef (.atom 1))) := by decide +kernel
theorem xd3 : X.defs[3]? = some (.inb (Term.const 0)) := by decide +kernel
theorem wfT : (addF X fT).wf = true := by decide +kernel
theorem wfF : (addF X fF).wf = true := by decide +kernel
-- taken: write(1, "\n", 1), exit_group(0)
theorem wnT : isEcall P WN = true := by decide +kernel
theorem wnOk : writeOk P WN 1 = true := by decide +kernel
theorem wnR : readOut P WN.vi WN.mem (WN.reg 11) 1 WN.defs = some (tsN, dN) := by decide +kernel
theorem wnwf : (WN.afterWrite 1 dN).wf = true := by decide +kernel
theorem eT : isEcall P XE = true := by decide +kernel
theorem e17 : XE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem e10 : XE.reg 10 = Term.const 0 := by decide +kernel
-- not taken: write(1, "*", 1), back to the head with `i + 1` (atom 6)
theorem wsT : isEcall P WS = true := by decide +kernel
theorem wsOk : writeOk P WS 1 = true := by decide +kernel
theorem wsR : readOut P WS.vi WS.mem (WS.reg 11) 1 WS.defs = some (tsS, dS) := by decide +kernel
theorem wswf : (WS.afterWrite 1 dS).wf = true := by decide +kernel
theorem r1 : resetOk CT H F1 = true := by decide +kernel
theorem en1 : envFits CT H F1 = true := by decide +kernel
theorem rf1 : rfFits CT H F1 = true := by decide +kernel
theorem ip1 : (ip.subst F1).same ip = true := by decide +kernel
theorem lk1 : lookupF F1 15 = some (Term.ofRef (.atom 6)) := by decide +kernel
theorem cd4 : CT.defs[4]? = some (.extract 0 32 (Term.ofRef (.var 15))) := by decide +kernel
theorem cd5 : CT.defs[5]? = some (.sext 32 (Term.ofRef (.atom 4))) := by decide +kernel
theorem cd6 : CT.defs[6]? = some (.opImm .addiw 1 (Term.ofRef (.atom 5))) := by decide +kernel

/-! ## Values -/

/-- a word loaded with `lw`: `extract` then `sext` -/
theorem lw_atoms {ρ : Env} {ss : SState} {j v : Nat}
    (h1 : ss.defs[j]? = some (.extract 0 32 (Term.ofRef (.var v))))
    (h2 : ss.defs[j + 1]? = some (.sext 32 (Term.ofRef (.atom j)))) :
    ss.Γ ρ (.atom (j + 1)) = lw (ρ.var v) := by
  rw [SState.Γ, gam_atom ρ h2 (by simp [Def.wf, Def.args, Term.wf, Term.ofRef, Ref.wf])]
  simp only [Def.eval, Term.eval_ofRef]
  rw [gam_atom ρ h1 (by simp [Def.wf, Def.args, Term.wf, Term.ofRef, Ref.wf])]
  simp only [Def.eval, Term.eval_ofRef, gam, lw]

theorem subst_var {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {i : Nat} {u : Term}
    (h : lookupF F i = some u) : (ρ.subst F Γ).var i = u.eval Γ := by
  simp only [Env.subst, h]

theorem replicate_succ' (n : Nat) (x : UInt8) :
    List.replicate (n + 1) x = [x] ++ List.replicate n x := rfl

/-! ## The loop -/

/-- the loop head at pass `k`: `i = k ≤ n`, input byte 0 is `n` -/
def Inv (b : UInt8) (k : Nat) (s : State) (w : World) (M : Mem) : Prop :=
  ∃ ρ, SymIO P ρ H ip s w M ∧ inByte8 (gam ρ []) 0 = b.toBitVec ∧ lo32 (ρ.var 15) = k ∧ k ≤ b.toNat

/-- **The loop.** From the head at pass `k`, the run writes `n - k` stars and the newline and
exits with 0. -/
theorem loop (b : UInt8) (c : Choices) : ∀ m k s w pos M, b.toNat - k = m → Inv b k s w M →
    Reaches c s w pos M (fun s' w' p' M' => w'.os = w.os ∧ w'.err = w.err ∧
      w'.out = w.out ++ (List.replicate (b.toNat - k) 42 ++ [10]) ∧
      ∀ fuel, runIO (fuel + 1) s' w' c p' M' = .done w' (.exit 0) "exit_group") := by
  have hb8 : b.toNat < 256 := b.toNat_lt
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro k s w pos M hm ⟨ρ, hs, hb, hk, hk2⟩
  refine (hs.path (c := c) (pos := pos) pathX).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, hX⟩
  -- the branch `bgeu i, n`
  have va : (X.reg 11).eval (X.Γ ρ) = b.toBitVec.setWidth 64 := by
    rw [x11, Term.eval_ofRef, SState.Γ, gam_atom ρ xd3 (by decide)]
    simp only [Def.eval, Term.eval_const, inByte]
    rw [← hb]; rfl
  have vi : (X.reg 10).eval (X.Γ ρ) = lw (ρ.var 15) := by
    rw [x10, Term.eval_ofRef]; exact lw_atoms xd1 xd2
  have hbr := bgeu_lw b.toBitVec (ρ.var 15) (by rw [hk]; omega)
  rw [← va, ← vi, hk] at hbr
  have hbn : b.toBitVec.toNat = b.toNat := rfl
  rw [hbn] at hbr
  by_cases hle : b.toNat ≤ k
  · -- taken: the newline, exit_group(0), and `k = n`
    have hf : evalBranch fT.op (fT.a.eval (X.Γ ρ)) (fT.b.eval (X.Γ ρ)) = fT.res := by
      show evalBranch .bgeu ((X.reg 10).eval (X.Γ ρ)) ((X.reg 11).eval (X.Γ ρ)) = true
      rw [hbr]; simpa using hle
    have hT := hX.addFact fT wfT hf
    refine (hT.path pathXT).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine (Reaches.writeStdout (c := c) (pos := p2) h2 (symStep_of_isEcall wnT) wnOk wnR wnwf).trans ?_
    rintro s3 w3 p3 M3 ⟨hos, herr, _, hout, h3⟩
    refine (h3.path pathXN).mono ?_
    rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
    refine ⟨hos, herr, ?_, fun fuel => ?_⟩
    · rw [hout, show b.toNat - k = 0 by omega]; rfl
    · exact exit_done h4.1 (symStep_of_isEcall eT) e17 e10 fuel
  · -- not taken: a star, back to the head with `i + 1`
    have hf : evalBranch fF.op (fF.a.eval (X.Γ ρ)) (fF.b.eval (X.Γ ρ)) = fF.res := by
      show evalBranch .bgeu ((X.reg 10).eval (X.Γ ρ)) ((X.reg 11).eval (X.Γ ρ)) = false
      rw [hbr]; simpa using hle
    have hF := hX.addFact fF wfF hf
    refine (hF.path pathXF).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine (Reaches.writeStdout (c := c) (pos := p2) h2 (symStep_of_isEcall wsT) wsOk wsR wswf).trans ?_
    rintro s3 w3 p3 M3 ⟨hos, herr, _, hout, h3⟩
    refine (h3.path pathXS).trans ?_
    rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
    have h4 : SymIO P ρ CT ip s4 _ M4 := h4
    have hR := h4.reset r1 (Rel.envFits h4.1.2.1 en1) (Rel.rfFits h4.1.2.1 rf1) ipw ip1
    have vi' : CT.Γ ρ (.atom 6) = evalOpImm .addiw 1 (lw (ρ.var 15)) := by
      rw [SState.Γ, gam_atom ρ cd6 (by decide)]
      simp only [Def.eval, Term.eval_ofRef]
      rw [← SState.Γ, lw_atoms cd4 cd5]
    refine (ih (b.toNat - (k + 1)) (by omega) (k + 1) s4 _ _ M4 rfl
      ⟨_, hR, ?_, ?_, by omega⟩).mono ?_
    · rw [inByte8_envSubst (resetOk_inBase r1)]; exact hb
    · rw [subst_var lk1, Term.eval_ofRef, vi', lo32_addiw, hk]
      exact Nat.mod_eq_of_lt (by omega)
    · rintro s5 w5 p5 M5 ⟨hos5, herr5, hout5, hd⟩
      refine ⟨hos5.trans hos, herr5.trans herr, ?_, hd⟩
      rw [hout5, hout, show b.toNat - k = b.toNat - (k + 1) + 1 by omega, replicate_succ']
      simp [tsS]; rfl

/-! ## The whole run -/

theorem exits : ExitsWith (Image.ofElfChunks cs csSize) Benchmark.Task0006.starsOut
    Benchmark.Task0006.status0 := by
  intro wi hv c
  have R := to_read hlay hseg hwf0 pathA hreset hloop hvi hrf hE pathB tT t17 tav twf pathC hv c
  suffices R' : Reaches c (entryState (Image.ofElfChunks cs csSize) wi c)
      (initWorld (Image.ofElfChunks cs csSize) wi) entryChoices (startMem (Image.ofElfChunks cs csSize) wi c)
      (fun s w p M => (∀ fuel, runIO (fuel + 1) s w c p M = .done w (.exit 0) "exit_group") ∧
        w.os = (initWorld (Image.ofElfChunks cs csSize) wi).os ∧
        w.out = Benchmark.Task0006.starsOut wi.stdin ∧ w.err = []) by
    obtain ⟨n, s', w', p', M', e, hd, hos, hout, herr⟩ := R'
    exact ⟨1 + n, w', by rw [runImage_eq, e 1, hd 0]; rfl, hos, hout, herr⟩
  refine R.trans ?_
  rintro s w p M ⟨hos, hout, herr, hin, ρ, h⟩
  have h0 : w.isStream 0 = true := by rw [isStream_of_os hos]; exact initWorld_stream0 _ _
  have h1 : w.isStream 1 = true := by rw [isStream_of_os hos]; exact initWorld_stream1 _ _
  refine (read_byte (c := c) (pos := p) h h0 h1 rF rT rOk rwf rwf1).trans ?_
  rintro s1 w1 p1 M1 ⟨hos1, hout1, herr1, ⟨he, ρ1, h1⟩ | ⟨b, rest, hbr, ρ1, h1, hb⟩⟩
  · -- end of input
    refine (h1.path pathZ).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine (Reaches.writeStdout (c := c) (pos := p2) h2 (symStep_of_isEcall zwT) zwOk zwR zwwf).trans ?_
    rintro s3 w3 p3 M3 ⟨hos3, herr3, _, hout3, h3⟩
    refine (h3.path pathZE).mono ?_
    rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
    refine ⟨fun fuel => exit_done h4.1 (symStep_of_isEcall zT) z17 z10 fuel,
      hos3.trans (hos1.trans hos), ?_, herr3.trans (herr1.trans herr)⟩
    rw [hout3, hout1, hout, ← hin, he]
    rfl
  · have h1' : SymIO P ρ1 Y0 ip s1 _ M1 := h1
    refine (h1'.path pathY).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h3 : SymIO P ρ1 S1 ip s2 _ M2 := h2
    have hR := h3.reset r0 (Rel.envFits h3.1.2.1 en0) (Rel.rfFits h3.1.2.1 rf0) ipw ip0
    refine (loop b c _ 0 s2 _ p2 M2 rfl ⟨_, hR, ?_, ?_, Nat.zero_le _⟩).mono ?_
    · rw [inByte8_envSubst (resetOk_inBase r0)]; exact hb
    · rw [subst_var lk0, Term.eval_const]; rfl
    rintro s3 w3 p3 M3 ⟨hos3, herr3, hout3, hx⟩
    refine ⟨hx, hos3.trans (hos1.trans hos), ?_, herr3.trans (herr1.trans herr)⟩
    rw [hout3, hout1, hout, ← hin, hbr]
    simp [Benchmark.Task0006.starsOut]

end Benchmark.Task0006.BaseRun
