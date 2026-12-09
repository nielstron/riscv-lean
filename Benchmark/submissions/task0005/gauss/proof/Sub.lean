import T5Read
import T5Arith
import T5SubRun

/-!
# The submission exits with `sumSpec stdin`

After its `read(0, &n, 1)`, the submission runs straight to `exit_group`: with status 0 at the end
of input, and with `(n + 1) * n >> 1` (atom 3) after reading `n`.
-/

namespace Benchmark.Task0005.SubRun
open RV64.User RV64.User.Env RV64.User.Env.SymExec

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
-- one byte: exit_group((n + 1) * n >> 1)
theorem yT : isEcall P YE = true := by decide +kernel
theorem y17 : YE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem y10 : YE.reg 10 = Term.ofRef (.atom 3) := by decide +kernel
theorem yd3 : YE.defs[3]? = some (.sh .srli 1 (Term.ofRef (.atom 2))) := by decide +kernel
theorem yd2 : YE.defs[2]? = some (.op .mul ⟨1, [(.atom 1, 1)]⟩ (Term.ofRef (.atom 1))) := by
  decide +kernel
theorem yd1 : YE.defs[1]? = some (.inb (Term.const 0)) := by decide +kernel

/-- the status after reading `n`: `(n + 1) * n >> 1`, low 8 bits -/
theorem status_byte (ρ : Env) (b : UInt8) (hb : inByte8 (gam ρ []) 0 = b.toBitVec) :
    (((YE.reg 10).eval (YE.Γ ρ)).toNat % 256).toUInt8 = (tri b.toNat % 256).toUInt8 := by
  have e1 : YE.Γ ρ (.atom 1) = b.toBitVec.setWidth 64 := by
    rw [SState.Γ, gam_atom ρ yd1 (by decide)]
    simp only [Def.eval, Term.eval_const, inByte]
    rw [← hb]; rfl
  have e2 : YE.Γ ρ (.atom 2) = evalOp .mul (b.toBitVec.setWidth 64 + 1) (b.toBitVec.setWidth 64) := by
    rw [SState.Γ, gam_atom ρ yd2 (by decide)]
    simp only [Def.eval, Term.eval_ofRef]
    rw [← SState.Γ, e1]
    congr 1
    simp only [Term.eval, evalTs, e1]
    generalize BitVec.setWidth 64 b.toBitVec = x
    bv_omega
  have e3 : YE.Γ ρ (.atom 3) = evalShift .srli 1 (evalOp .mul (b.toBitVec.setWidth 64 + 1) (b.toBitVec.setWidth 64)) := by
    rw [SState.Γ, gam_atom ρ yd3 (by decide)]
    simp only [Def.eval, Term.eval_ofRef]
    rw [← SState.Γ, e2]
  rw [y10, Term.eval_ofRef, e3, gauss_status]
  rfl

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
  · refine (h1.path pathY).mono ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h3 : Sym P ρ1 YE s2 _ M2 := h2.1
    refine ⟨fun fuel => ?_, hos1.trans hos, hout1.trans hout, herr1.trans herr⟩
    rw [exit_doneT h3 (symStep_of_isEcall yT) y17 fuel, status_byte ρ1 b hb, ← hin, hbr]
    rfl

end Benchmark.Task0005.SubRun
