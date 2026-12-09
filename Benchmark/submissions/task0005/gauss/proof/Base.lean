import T5Read
import T5Arith
import T5BaseRun

/-!
# The baseline exits with `sumSpec stdin`

After its `read(0, &n, 1)` the baseline exits with status 0 at the end of input; after reading
`n` it runs the loop `for (i = 1; i <= n; i++) s += i` and exits with `s`.

The loop head `H` (generated, `emit.lean`) has variables for the words `i` (variable 13) and `s`
(variable 14), and for `a0` and `a1`. From the head, a pass reaches the branch `n < i` (`X`); taken,
the run goes to `exit_group(s)` (`ET`); not taken, it comes back to the head (`CT`), which resets
to `H` with `i + 1` and `s + i` (`F1`). The kernel checks these runs and resets by computation;
the invariant `lo32 i = k`, `lo32 s = tri (k - 1)`, `1 ≤ k ≤ n + 1` and the induction on
`n + 1 - k` are proved here.
-/

namespace Benchmark.Task0005.BaseRun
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
-- the end of input: exit_group(0)
theorem zT : isEcall P ZE = true := by decide +kernel
theorem z17 : ZE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem z10 : ZE.reg 10 = Term.const 0 := by decide +kernel

/-- the input position after the read -/
def ip : Term := (Term.const 0).add (Term.ofRef (.var RD.vi.length))
theorem ipw : ip.wf 0 = true := by decide +kernel

-- into the loop: `i = 1`, `s = 0`
theorem r0 : resetOk S1 H F0 = true := by decide +kernel
theorem en0 : envFits S1 H F0 = true := by decide +kernel
theorem rf0 : rfFits S1 H F0 = true := by decide +kernel
theorem ip0 : (ip.subst F0).same ip = true := by decide +kernel
theorem lk0i : lookupF F0 13 = some (Term.const 1) := by decide +kernel
theorem lk0s : lookupF F0 14 = some (Term.const 0) := by decide +kernel
-- the head to the branch: `bltu n, i`
theorem x10 : X.reg 10 = Term.ofRef (.atom 3) := by decide +kernel
theorem x11 : X.reg 11 = Term.ofRef (.atom 2) := by decide +kernel
theorem xd1 : X.defs[1]? = some (.extract 0 32 (Term.ofRef (.var 13))) := by decide +kernel
theorem xd2 : X.defs[2]? = some (.sext 32 (Term.ofRef (.atom 1))) := by decide +kernel
theorem xd3 : X.defs[3]? = some (.inb (Term.const 0)) := by decide +kernel
theorem wfT : (addF X fT).wf = true := by decide +kernel
theorem wfF : (addF X fF).wf = true := by decide +kernel
-- the branch taken: exit_group(s)
theorem eT : isEcall P ET = true := by decide +kernel
theorem e17 : ET.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem e10 : ET.reg 10 = Term.ofRef (.atom 5) := by decide +kernel
theorem ed4 : ET.defs[4]? = some (.extract 0 32 (Term.ofRef (.var 14))) := by decide +kernel
theorem ed5 : ET.defs[5]? = some (.sext 32 (Term.ofRef (.atom 4))) := by decide +kernel
-- not taken: back to the head with `i + 1` (atom 11) and `s + i` (atom 8)
theorem r1 : resetOk CT H F1 = true := by decide +kernel
theorem en1 : envFits CT H F1 = true := by decide +kernel
theorem rf1 : rfFits CT H F1 = true := by decide +kernel
theorem ip1 : (ip.subst F1).same ip = true := by decide +kernel
theorem lk1i : lookupF F1 13 = some (Term.ofRef (.atom 11)) := by decide +kernel
theorem lk1s : lookupF F1 14 = some (Term.ofRef (.atom 8)) := by decide +kernel
theorem cd4 : CT.defs[4]? = some (.extract 0 32 (Term.ofRef (.var 13))) := by decide +kernel
theorem cd5 : CT.defs[5]? = some (.sext 32 (Term.ofRef (.atom 4))) := by decide +kernel
theorem cd6 : CT.defs[6]? = some (.extract 0 32 (Term.ofRef (.var 14))) := by decide +kernel
theorem cd7 : CT.defs[7]? = some (.sext 32 (Term.ofRef (.atom 6))) := by decide +kernel
theorem cd8 : CT.defs[8]? = some (.op .addw (Term.ofRef (.atom 7)) (Term.ofRef (.atom 5))) := by
  decide +kernel
theorem cd9 : CT.defs[9]? = some (.extract 0 32 (Term.ofRef (.var 13))) := by decide +kernel
theorem cd10 : CT.defs[10]? = some (.sext 32 (Term.ofRef (.atom 9))) := by decide +kernel
theorem cd11 : CT.defs[11]? = some (.opImm .addiw 1 (Term.ofRef (.atom 10))) := by decide +kernel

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

/-! ## The loop -/

/-- the loop head at pass `k`: `i = k`, `s = 1 + ⋯ + (k - 1)`, input byte 0 is `b` -/
def Inv (b : UInt8) (k : Nat) (s : State) (w : World) (M : Mem) : Prop :=
  ∃ ρ, SymIO P ρ H ip s w M ∧ inByte8 (gam ρ []) 0 = b.toBitVec ∧ lo32 (ρ.var 13) = k ∧
    lo32 (ρ.var 14) = tri (k - 1) ∧ 1 ≤ k ∧ k ≤ b.toNat + 1

/-- **The loop.** From the head at any pass, the run exits with `1 + ⋯ + b`. -/
theorem loop (b : UInt8) (c : Choices) : ∀ m k s w pos M, b.toNat + 1 - k = m → Inv b k s w M →
    Reaches c s w pos M (fun s' w' p' M' => w' = w ∧
      ∀ fuel, runIO (fuel + 1) s' w' c p' M' = .done w' (.exit (tri b.toNat % 256).toUInt8) "exit_group") := by
  have hb8 : b.toNat < 256 := b.toNat_lt
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro k s w pos M hm ⟨ρ, hs, hb, hk, hsum, hk1, hk2⟩
  refine (hs.path (c := c) (pos := pos) pathX).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, hX⟩
  have hX' : SymIO P ρ X ip s1 _ M1 := hX
  -- the branch `bltu n, i`
  have va : (X.reg 10).eval (X.Γ ρ) = b.toBitVec.setWidth 64 := by
    rw [x10, Term.eval_ofRef, SState.Γ, gam_atom ρ xd3 (by decide)]
    simp only [Def.eval, Term.eval_const, inByte]
    rw [← hb]; rfl
  have vi : (X.reg 11).eval (X.Γ ρ) = lw (ρ.var 13) := by
    rw [x11, Term.eval_ofRef]; exact lw_atoms xd1 xd2
  have hbr := bltu_lw b.toBitVec (ρ.var 13) (by rw [hk]; omega)
  rw [← va, ← vi, hk] at hbr
  have hbn : b.toBitVec.toNat = b.toNat := rfl
  rw [hbn] at hbr
  by_cases hlt : b.toNat < k
  · -- taken: exit_group(s), and `k = b + 1`
    have hf : evalBranch fT.op (fT.a.eval (X.Γ ρ)) (fT.b.eval (X.Γ ρ)) = fT.res := by
      show evalBranch .bltu ((X.reg 10).eval (X.Γ ρ)) ((X.reg 11).eval (X.Γ ρ)) = true
      rw [hbr]; simpa using hlt
    have hT := hX'.addFact fT wfT hf
    refine (hT.path pathXT).mono ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h3 : Sym P ρ ET s2 _ M2 := h2.1
    refine ⟨rfl, fun fuel => ?_⟩
    rw [exit_doneT h3 (symStep_of_isEcall eT) e17 fuel, e10, Term.eval_ofRef,
      show ET.Γ ρ (.atom 5) = lw (ρ.var 14) from lw_atoms ed4 ed5, lw_status, hsum,
      show k - 1 = b.toNat by omega]
  · -- not taken: back to the head with `i + 1`, `s + i`
    have hf : evalBranch fF.op (fF.a.eval (X.Γ ρ)) (fF.b.eval (X.Γ ρ)) = fF.res := by
      show evalBranch .bltu ((X.reg 10).eval (X.Γ ρ)) ((X.reg 11).eval (X.Γ ρ)) = false
      rw [hbr]; simpa using hlt
    have hF := hX'.addFact fF wfF hf
    refine (hF.path pathXF).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h3 : SymIO P ρ CT ip s2 _ M2 := h2
    have hR := h3.reset r1 (Rel.envFits h3.1.2.1 en1) (Rel.rfFits h3.1.2.1 rf1) ipw ip1
    have vi' : CT.Γ ρ (.atom 11) = evalOpImm .addiw 1 (lw (ρ.var 13)) := by
      rw [SState.Γ, gam_atom ρ cd11 (by decide)]
      simp only [Def.eval, Term.eval_ofRef]
      rw [← SState.Γ, lw_atoms cd9 cd10]
    have vs' : CT.Γ ρ (.atom 8) = evalOp .addw (lw (ρ.var 14)) (lw (ρ.var 13)) := by
      rw [SState.Γ, gam_atom ρ cd8 (by decide)]
      simp only [Def.eval, Term.eval_ofRef]
      rw [← SState.Γ, lw_atoms cd6 cd7, lw_atoms cd4 cd5]
    have hts := tri_succ (k - 1)
    have htl := tri_le (k - 1) (by omega)
    refine (ih (b.toNat + 1 - (k + 1)) (by omega) (k + 1) s2 _ p2 M2 rfl
      ⟨_, hR, ?_, ?_, ?_, by omega, by omega⟩).mono fun _ _ _ _ h => h
    · rw [inByte8_envSubst (resetOk_inBase r1)]; exact hb
    · rw [subst_var lk1i, Term.eval_ofRef, vi', lo32_addiw, hk]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [subst_var lk1s, Term.eval_ofRef, vs', lo32_addw, hk, hsum, show k + 1 - 1 = k - 1 + 1 by omega, hts,
        show k - 1 + 1 = k by omega]
      exact Nat.mod_eq_of_lt (by omega)

/-! ## The whole run -/

theorem exits : ExitsWith (Image.ofElfChunks cs csSize) sumSpec := by
  intro wi hv c
  have R := to_read hlay hseg hwf0 pathA hreset hloop hvi hrf hE pathB tT t17 tav twf pathC hv c
  suffices R' : Reaches c (entryState (Image.ofElfChunks cs csSize) wi c)
      (initWorld (Image.ofElfChunks cs csSize) wi) entryChoices (startMem (Image.ofElfChunks cs csSize) wi c)
      (fun s w p M => (∀ fuel, runIO (fuel + 1) s w c p M = .done w (.exit (sumSpec wi.stdin)) "exit_group") ∧
        w.os = (initWorld (Image.ofElfChunks cs csSize) wi).os ∧ w.out = [] ∧ w.err = []) by
    obtain ⟨n, s', w', p', M', e, hd, hos, hout, herr⟩ := R'
    exact ⟨1 + n, w', by rw [runImage_eq, e 1, hd 0], hos, hout, herr⟩
  refine R.trans ?_
  rintro s w p M ⟨hos, hout, herr, hin, ρ, h⟩
  have h0 : w.isStream 0 = true := by rw [isStream_of_os hos]; exact initWorld_stream0 _ _
  have h1 : w.isStream 1 = true := by rw [isStream_of_os hos]; exact initWorld_stream1 _ _
  refine (read_byte (c := c) (pos := p) h h0 h1 rF rT rOk rwf rwf1).trans ?_
  rintro s1 w1 p1 M1 ⟨hos1, hout1, herr1, ⟨he, ρ1, h1⟩ | ⟨b, rest, hbr, ρ1, h1, hb⟩⟩
  · refine (h1.path pathZ).mono ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h3 : Sym P ρ1 ZE s2 _ M2 := h2.1
    refine ⟨fun fuel => ?_, hos1.trans hos, hout1.trans hout, herr1.trans herr⟩
    rw [exit_doneT h3 (symStep_of_isEcall zT) z17 fuel, z10, ← hin, he]
    rfl
  · have h1' : SymIO P ρ1 Y0 ip s1 _ M1 := h1
    refine (h1'.path pathY).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h3 : SymIO P ρ1 S1 ip s2 _ M2 := h2
    have hR := h3.reset r0 (Rel.envFits h3.1.2.1 en0) (Rel.rfFits h3.1.2.1 rf0) ipw ip0
    refine (loop b c _ 1 s2 _ p2 M2 rfl ⟨_, hR, ?_, ?_, ?_, Nat.le_refl _, by omega⟩).mono ?_
    · rw [inByte8_envSubst (resetOk_inBase r0)]; exact hb
    · rw [subst_var lk0i, Term.eval_const]; rfl
    · rw [subst_var lk0s, Term.eval_const]; rfl
    rintro s3 w3 p3 M3 ⟨rfl, hx⟩
    refine ⟨fun fuel => ?_, hos1.trans hos, hout1.trans hout, herr1.trans herr⟩
    rw [hx fuel, ← hin, hbr]
    rfl

end Benchmark.Task0005.BaseRun
