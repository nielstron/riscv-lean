import T7Loop
import T7SubRun

/-!
# The submission runs as `G`

After `openat` returned 3 the submission writes the first `n` of the 255 stars of its buffer in
one `write`, closes the file and exits with 0.
-/

namespace Benchmark.Task0007.SubRun
open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SymExec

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
theorem rF : RD.inputFree = true := by decide +kernel
theorem rT : isEcall P RD = true := by decide +kernel
theorem rOk : readOk P RD (Term.const 0) 1 = true := by decide +kernel
theorem rwf : (RD.afterRead (Term.const 0) 1).wf = true := by decide +kernel
theorem rwf1 : RD.afterCall.wf = true := by decide +kernel
theorem merge : MergeOk P OPZ OPY nA kM := by constructor <;> decide +kernel
theorem nT : isEcall P N = true := by decide +kernel
theorem openOk : OpenOk P N := by constructor <;> decide +kernel
theorem failOk : FailOk P G1 G2 GE g1 g2 1 11 := by constructor <;> decide +kernel
-- the write, close and exit
theorem oT : isEcall P OW = true := by decide +kernel
theorem wOk : WriteOk P OW 255 11 := by constructor <;> decide +kernel
theorem w12 : OW.reg 12 = Term.ofRef (.atom 1) := by decide +kernel
theorem wd1 : OW.defs[1]? = some (.extract 0 8 (Term.ofRef (.var inBase))) := by decide +kernel
theorem cT : isEcall P OC = true := by decide +kernel
theorem cOk : CloseOk OC 11 := by constructor <;> decide +kernel
theorem eT : isEcall P OE = true := by decide +kernel
theorem e17 : OE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem e10 : OE.reg 10 = Term.const 0 := by decide +kernel

theorem okRun (b : UInt8) (c : Choices) (ρ : Env) (s : State) (w : World) (pos : Nat) (M : Mem)
    (os1 : dh_os_state) (i : dh_file_ref) (hO : Opened1 w os1 i) (h : Sym P ρ (N.afterCallIn 3 3) s w M)
    (hb : (ρ.var inBase).setWidth 8 = b.toBitVec) :
    ∃ n, Observe (runIO n s w c pos M) =
      some ⟨view { os1 with oss_fs_state := fin os1 b.toNat }, [], [], .exit 0⟩ := by
  obtain ⟨n1, s1, w', p1, M1, e1, hw1, hp1, h1⟩ := Sym.path (c := c) (pos := pos) h pathO
  subst w' p1
  replace h1 : Sym P ρ OW s1 w M1 := h1
  have hcnt : ((OW.reg 12).eval (OW.Γ ρ)).toNat = b.toNat := by
    rw [w12, Term.eval_ofRef, lbu_atom wd1 hb]
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)
  have hW := Reaches.writeFile (c := c) (pos := pos) h1 (symStep_of_isEcall oT) wOk hO.target
    (by rw [hcnt]; have := b.toNat_lt; omega)
  rw [hcnt, hO.write] at hW
  suffices hs : ∃ n, Observe (runIO n s1 w c pos M1) =
      some ⟨view { os1 with oss_fs_state := fin os1 b.toNat }, [], [], .exit 0⟩ by
    obtain ⟨n, hn⟩ := hs
    exact ⟨n + n1, by rw [e1]; exact hn⟩
  refine ends_of_reaches hW ?_
  rintro s2 w2 p2 M2 ⟨rfl, ρ2, h2, -⟩
  obtain ⟨n3, s3, w3, p3, M3, e3, hw3, hp3, h3⟩ := Sym.path (c := c) (pos := p2) h2 pathW
  subst w3 p3
  obtain ⟨n4, hn4⟩ := finish (c := c) (pos := p2) h3 cT cOk pathE eT e17 e10 (hO.opn.write _) hO.dirs hO.out hO.err
  refine ⟨n4 + n3, ?_⟩
  rw [e3, hn4, view_fs (os' := { os1 with oss_fs_state := fin os1 b.toNat }) (by rw [hO.finEq])]

/-- **The submission runs as `G`.** -/
theorem runs : RunsAs (Image.ofElfChunks cs csSize) :=
  runsAs_of (fun wi hv c => front hlay hseg hwf0 pathA hreset hloop hvi hrf hE pathB tT t17 tav twf pathC
      rF rT rOk rwf rwf1 pathZ pathY merge hv c) nT openOk
    (fun c _ _ _ _ _ h => failRun h pathFA pathFB pathFC failOk) okRun

end Benchmark.Task0007.SubRun
