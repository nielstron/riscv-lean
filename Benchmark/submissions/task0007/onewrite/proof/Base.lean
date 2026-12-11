import T7Loop
import T7BaseRun

/-!
# The baseline runs as `G`

After `openat` returned 3 the baseline reaches its loop head (`S1`), resets to the first head `H0`
(`i = 0`), and runs the loop: the first pass from `H0`, the later ones from `H1` (the executor's
memory lists the stack slots in another order after a pass, so the first pass has its own head).
-/

namespace Benchmark.Task0007.BaseRun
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
-- the loop
theorem r0 : resetOk S1 H0 R0 = true := by decide +kernel
theorem en0 : envFits S1 H0 R0 = true := by decide +kernel
theorem rf0 : rfFits S1 H0 R0 = true := by decide +kernel
theorem lk0 : lookupF R0 12 = some (Term.const 0) := by decide +kernel
theorem passP : PassOk P PX PXC PXE PXW PCT H1 PR 12 16 1 3 4 := by
  constructor <;> first | decide +kernel | (constructor <;> decide +kernel)
theorem passQ : PassOk P QX QXC QXE QXW QCT H1 QR 16 16 7 9 10 := by
  constructor <;> first | decide +kernel | (constructor <;> decide +kernel)

/-! ## The loop -/

theorem loop {w1 : World} {os1 : dh_os_state} {i : dh_file_ref} (hO : Opened1 w1 os1 i) (b : UInt8)
    (c : Choices) : ∀ m k ρ s pos M, b.toNat - k = m → Sym P ρ H1 s (wk w1 k) M →
      (ρ.var inBase).setWidth 8 = b.toBitVec → lo32 (ρ.var 16) = k → k ≤ b.toNat →
      ∃ n, Observe (runIO n s (wk w1 k) c pos M) =
        some ⟨view { os1 with oss_fs_state := fin os1 b.toNat }, [], [], .exit 0⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro k ρ s pos M hm h hb hi hkb
  have hp := pass (c := c) (pos := pos) pathQX pathQT pathQE pathQF pathQB passQ hO b k h hb hi hkb
  by_cases hle : b.toNat ≤ k
  · exact hp.1 hle
  · refine ends_of_reaches (hp.2 (by omega)) ?_
    rintro s' w' p' M' ⟨rfl, ρ', h', hb', hi'⟩
    exact ih (b.toNat - (k + 1)) (by omega) (k + 1) ρ' s' p' M' rfl h' hb' hi' (by omega)

theorem okRun (b : UInt8) (c : Choices) (ρ : Env) (s : State) (w : World) (pos : Nat) (M : Mem)
    (os1 : dh_os_state) (i : dh_file_ref) (hO : Opened1 w os1 i) (h : Sym P ρ (N.afterCallIn 3 3) s w M)
    (hb : (ρ.var inBase).setWidth 8 = b.toBitVec) :
    ∃ n, Observe (runIO n s w c pos M) =
      some ⟨view { os1 with oss_fs_state := fin os1 b.toNat }, [], [], .exit 0⟩ := by
  obtain ⟨n1, s1, w', p1, M1, e1, hw1, hp1, h1⟩ := Sym.path (c := c) (pos := pos) h pathO
  subst w' p1
  have hR := h1.2.1.reset r0 (Rel.envFits h1.2.1 en0) (Rel.rfFits h1.2.1 rf0)
  have h0 : Sym P _ H0 s1 (wk w 0) M1 := ⟨h1.1, hR, h1.2.2⟩
  have hp := pass (c := c) (pos := pos) pathPX pathPT pathPE pathPF pathPB passP hO b 0 h0
    (by rw [inBase_subst (resetOk_inBase r0)]; exact hb) (by rw [subst_var lk0, Term.eval_const]; rfl)
    (Nat.zero_le _)
  suffices hs : ∃ n, Observe (runIO n s1 (wk w 0) c pos M1) =
      some ⟨view { os1 with oss_fs_state := fin os1 b.toNat }, [], [], .exit 0⟩ by
    obtain ⟨n, hn⟩ := hs
    exact ⟨n + n1, by rw [e1]; exact hn⟩
  by_cases hle : b.toNat ≤ 0
  · exact hp.1 hle
  · refine ends_of_reaches (hp.2 (by omega)) ?_
    rintro s' w' p' M' ⟨rfl, ρ', h', hb', hi'⟩
    exact loop hO b c _ 1 ρ' s' p' M' rfl h' hb' hi' (by omega)

/-- **The baseline runs as `G`.** -/
theorem runs : RunsAs (Image.ofElfChunks cs csSize) :=
  runsAs_of (fun wi hv c => front hlay hseg hwf0 pathA hreset hloop hvi hrf hE pathB tT t17 tav twf pathC
      rF rT rOk rwf rwf1 pathZ pathY merge hv c) nT openOk
    (fun c _ _ _ _ _ h => failRun h pathFA pathFB pathFC failOk) okRun

end Benchmark.Task0007.BaseRun
