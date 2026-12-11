import T6Loop
import T6Spec
import T6SubRun

/-!
# The submission writes `starsOut stdin` and exits with 0

After its `read(0, &n, 1)` the submission, at the end of input, writes the newline (a constant
count of 1) and exits with 0. After reading `n` it branches on `n == 0`:

* `n = 0`: it stores the newline at `buf + n` and writes `n + 1` bytes from `buf`
  (`Reaches.writeN`): the byte at `buf` is the newline.
* `n ≠ 0`: the fill loop `do *p++ = '*'; while (p != buf + n)`. Its head `S1` is rebased
  (`Rel.rebase`) to `H`, with variables `n` (11) and `k` (12, `p = buf + k`); the memory of the
  run becomes the environment's, and the invariant says that its bytes `buf[0..k)` are stars. A
  pass stores a star at `buf + k` and reaches the branch (`X`); taken, it is back at the head
  (`CT`, rebased with `k + 1`); not taken (`k + 1 = n`), it stores the newline at `buf + n` and
  writes `n + 1` bytes from `buf`, then exits with 0.

The bytes of the buffer at the write are read off the symbolic memory: only the entries that may
touch `[buf, buf + 256)` matter (`evalMem_filter`), and the kernel computes that these are the
two stores (`wwin`), or the one star (`ctwin`) at the back edge.
-/

namespace Benchmark.Task0006.SubRun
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
-- the end of input: write(1, buf, 1) of the newline, exit_group(0)
theorem zwT : isEcall P ZW = true := by decide +kernel
theorem zwOk : writeOk P ZW 1 = true := by decide +kernel
theorem zwR : readOut P ZW.vi ZW.mem (ZW.reg 11) 1 ZW.defs = some (tsZ, dZ) := by decide +kernel
theorem zwwf : (ZW.afterWrite 1 dZ).wf = true := by decide +kernel
theorem zT : isEcall P ZE = true := by decide +kernel
theorem z17 : ZE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem z10 : ZE.reg 10 = Term.const 0 := by decide +kernel
-- the branch `n == 0`
theorem ybwf0 : (addF Yb f0).wf = true := by decide +kernel
theorem ybwf1 : (addF Yb { f0 with res := !f0.res }).wf = true := by decide +kernel
theorem yf1 : ({ f0 with res := !f0.res } : Fact) = f1 := by decide +kernel
theorem yb12 : Yb.reg 12 = Term.ofRef (.atom 1) := by decide +kernel
-- `n = 0`: write(1, buf, n + 1), exit_group(0)
theorem w0T : isEcall P W0 = true := by decide +kernel
theorem w017 : W0.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_write) := by decide +kernel
theorem w010 : W0.reg 10 = Term.const 1 := by decide +kernel
theorem w011 : W0.reg 11 = bufT := by decide +kernel
theorem w012 : W0.reg 12 = (Term.ofRef (.atom 1)).addK 1 := by decide +kernel
theorem w0acc : accessOk P W0.vi W0.defs W0.rf (·.r) (W0.reg 11) 256 = true := by decide +kernel
theorem w0wf : W0.afterWriteN.wf = true := by decide +kernel
theorem w0f : f0 ∈ W0.facts := by decide +kernel
theorem w0win : (W0.mem.filter (!·.avoidsT W0.vi W0.defs bufT 256)).head? =
    some ⟨bufT.add (Term.ofRef (.atom 1)), 1, Term.const 10, none⟩ := by decide +kernel
theorem vT : isEcall P VE = true := by decide +kernel
theorem v17 : VE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem v10 : VE.reg 10 = Term.const 0 := by decide +kernel
-- `n ≠ 0`: into the loop, `k = 0`
theorem s1R : rebaseOk P ro S1 H F0 = true := by decide +kernel
theorem hv11 : H.vi[11]? = some ⟨1, 255, 1⟩ := by decide +kernel
theorem s1rf : rfFits S1 H F0 = true := by decide +kernel
theorem s1d1 : S1.defs[1]? = some (.inb (Term.const 0)) := by decide +kernel
theorem lk0n : lookupF F0 11 = some (Term.ofRef (.atom 1)) := by decide +kernel
theorem lk0k : lookupF F0 12 = some (Term.const 0) := by decide +kernel
theorem bufW : bufT.wf 0 = true := by decide +kernel
theorem bufK0 : bufT.keeps F0 = true := by decide +kernel
theorem bufK1 : bufT.keeps F1 = true := by decide +kernel
-- the head to the branch `p + 1 != buf + n`
theorem x10 : X.reg 10 = (bufT.add (Term.ofRef (.var 12))).addK 1 := by decide +kernel
theorem x11 : X.reg 11 = bufT.add (Term.ofRef (.var 11)) := by decide +kernel
theorem wfT : (addF X fT).wf = true := by decide +kernel
theorem wfF : (addF X fF).wf = true := by decide +kernel
-- taken: back to the head with `k + 1`
theorem ctR : rebaseOk Q ro CT H F1 = true := by decide +kernel
theorem ctrf : rfFits CT H F1 = true := by decide +kernel
theorem ctwin : CT.mem.filter (!·.avoidsT CT.vi CT.defs bufT 256) =
    [⟨bufT.add (Term.ofRef (.var 12)), 1, Term.const 42, none⟩] := by decide +kernel
theorem hv12 : H.vi[12]? = some ⟨0, 254, 1⟩ := by decide +kernel
theorem lk1 : ∀ i, lookupF F1 i = if i = 12 then some ((Term.ofRef (.var 12)).addK 1) else none := by
  intro i; by_cases h : i = 12
  · subst h; decide
  · simp [lookupF, F1, List.lookup, show (i == 12) = false from by simpa using h, h]
theorem lk0 : ∀ i, lookupF F0 i =
    if i = 11 then some (Term.ofRef (.atom 1)) else if i = 12 then some (Term.const 0) else none := by
  intro i; by_cases h : i = 11
  · subst h; decide
  · by_cases h' : i = 12
    · subst h'; decide
    · simp [lookupF, F0, List.lookup, show (i == 11) = false from by simpa using h,
        show (i == 12) = false from by simpa using h', h, h']
-- not taken: write(1, buf, n + 1), exit_group(0)
theorem wT : isEcall Q W = true := by decide +kernel
theorem w17 : W.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_write) := by decide +kernel
theorem w10 : W.reg 10 = Term.const 1 := by decide +kernel
theorem w11 : W.reg 11 = bufT := by decide +kernel
theorem w12 : W.reg 12 = (Term.ofRef (.var 11)).addK 1 := by decide +kernel
theorem wacc : accessOk Q W.vi W.defs W.rf (·.r) (W.reg 11) 256 = true := by decide +kernel
theorem wwf : W.afterWriteN.wf = true := by decide +kernel
theorem wwin : W.mem.filter (!·.avoidsT W.vi W.defs bufT 256) =
    [⟨bufT.add (Term.ofRef (.var 11)), 1, Term.const 10, none⟩,
     ⟨bufT.add (Term.ofRef (.var 12)), 1, Term.const 42, none⟩] := by decide +kernel
theorem eT : isEcall Q EE = true := by decide +kernel
theorem e17 : EE.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem e10 : EE.reg 10 = Term.const 0 := by decide +kernel

/-! ## Values -/

theorem rebase_var {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} {i : Nat} {u : Term} (h : lookupF F i = some u) (hi : i < inBase) :
    (ρ.rebase F Γ k m).var i = u.eval Γ := by
  simp only [Env.rebase, if_neg (Nat.not_le.mpr hi), h]

theorem rebase_var_none {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} {i : Nat} (h : lookupF F i = none) (hi : i < inBase) :
    (ρ.rebase F Γ k m).var i = ρ.var i := by
  simp only [Env.rebase, if_neg (Nat.not_le.mpr hi), h]

/-- `B + i = B + x` for a small `i` -/
theorem off_eq (B x : BitVec 64) (i : Nat) (hi : i < 2 ^ 64) :
    (B + BitVec.ofNat 64 i = B + x) ↔ i = x.toNat := by
  constructor
  · intro h
    have := congrArg BitVec.toNat ((BitVec.add_right_inj B).mp h)
    simpa [Nat.mod_eq_of_lt hi] using this
  · intro h; subst h; simp

theorem ofNat_add (B : BitVec 64) (i : Nat) : BitVec.ofNat 64 (B.toNat + i) = B + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq; simp

/-- the window offset of `B + i` -/
theorem win (B : BitVec 64) (i : Nat) (hi : i < 256) : ((B + BitVec.ofNat 64 i) - B).toNat < 256 := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega

theorem byte42 : ((Term.const 42).eval Γ).extractLsb' 0 8 = 42#8 := rfl
theorem byte10 : ((Term.const 10).eval Γ).extractLsb' 0 8 = 10#8 := rfl

/-! ## The loop -/

/-- the fill loop's head at pass `k`: `n` and `k` are variables 11 and 12, the buffer is at `B`,
and the memory of the environment (the machine's memory at the last rebase) holds stars at
`B + j` for `j < k` -/
def Inv (n : Nat) (B : BitVec 64) (k : Nat) (s : State) (w : World) (M : Mem) : Prop :=
  ∃ ρ, Sym Q ρ H s w M ∧ (ρ.var 11).toNat = n ∧ (ρ.var 12).toNat = k ∧
    bufT.eval (gam ρ []) = B ∧ ∀ j < k, ρ.mem (B + BitVec.ofNat 64 j) = 42#8

theorem Q_restrict : Q.restrict ro = Q := Prog.restrict_restrict P ro

/-- **The loop.** From the head at pass `k < n`, the run writes `n` stars and the newline and
exits with 0. -/
theorem loop (n : Nat) (B : BitVec 64) (hn : n ≤ 255) (c : Choices) :
    ∀ m k s w pos M, n - k = m → k < n → w.isStream 1 = true → Inv n B k s w M →
    Reaches c s w pos M (fun s' w' p' M' => w'.os = w.os ∧ w'.err = w.err ∧
      w'.out = w.out ++ (List.replicate n 42 ++ [10]) ∧
      ∀ fuel, runIO (fuel + 1) s' w' c p' M' = .done w' (.exit 0) "exit_group") := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro k s w pos M hm hkn hs1 ⟨ρ, hs, hnv, hkv, hB, hmem⟩
  refine (hs.path (c := c) (pos := pos) pathX).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, hX⟩
  have eB : ∀ ss : SState, bufT.eval (ss.Γ ρ) = B := fun ss => by
    rw [SState.Γ, Term.eval_wf0 bufW, hB]
  -- the branch: `B + k + 1 != B + n`
  have va : (X.reg 10).eval (X.Γ ρ) = B + (ρ.var 12 + 1) := by
    rw [x10]; simp only [Term.eval_addK, Term.eval_add, Term.eval_ofRef, eB]
    simp only [SState.Γ, gam]; bv_omega
  have vb : (X.reg 11).eval (X.Γ ρ) = B + ρ.var 11 := by
    rw [x11]; simp only [Term.eval_add, Term.eval_ofRef, eB]; rfl
  have hk1 : (ρ.var 12 + 1).toNat = k + 1 := by
    rw [BitVec.toNat_add, hkv]; simp; omega
  have heq : (B + (ρ.var 12 + 1) = B + ρ.var 11) ↔ k + 1 = n := by
    constructor
    · intro h; have := congrArg BitVec.toNat ((BitVec.add_right_inj B).mp h); omega
    · intro h; rw [show ρ.var 12 + 1 = ρ.var 11 from BitVec.eq_of_toNat_eq (by omega)]
  by_cases hlast : k + 1 = n
  · -- not taken: the newline at `B + n`, the write, exit_group(0)
    have hf : evalBranch fF.op (fF.a.eval (X.Γ ρ)) (fF.b.eval (X.Γ ρ)) = fF.res := by
      show evalBranch .bne ((X.reg 10).eval (X.Γ ρ)) ((X.reg 11).eval (X.Γ ρ)) = false
      have hv : ρ.var 12 + 1 = ρ.var 11 := BitVec.eq_of_toNat_eq (by omega)
      rw [va, vb]; simpa [evalBranch] using hv
    have hF := hX.addFact fF wfF hf
    refine (hF.path pathXF).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h2 : Sym Q ρ W s2 _ M2 := h2
    have eW12 : (W.reg 12).eval (W.Γ ρ) = ρ.var 11 + 1 := by
      rw [w12]; simp [SState.Γ, gam]
    have eW11 : (W.reg 11).eval (W.Γ ρ) = B := by rw [w11, eB]
    have hK : ((W.reg 12).eval (W.Γ ρ)).toNat ≤ 256 := by
      rw [eW12, BitVec.toNat_add, hnv]; simp; omega
    refine (Reaches.writeN (c := c) (pos := p2) h2 hs1 (symStep_of_isEcall wT) w17 w10 wacc hK wwf).trans ?_
    rintro s3 w3 p3 M3 ⟨hos, herr, hout, h3⟩
    refine (h3.path pathE).mono ?_
    rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
    refine ⟨hos, herr, ?_, fun fuel => exit_done h4 (symStep_of_isEcall eT) e17 e10 fuel⟩
    rw [hout, eW12, eW11]
    congr 1
    have hlen : (ρ.var 11 + 1).toNat = n + 1 := by rw [BitVec.toNat_add, hnv]; simp; omega
    rw [hlen]
    -- the bytes of the buffer
    have hm := h2.2.1.mem
    have hb := boundsOk ρ W.vi W.defs h2.2.1.env
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, ofNat_add, hm]
    have eB' : bufT.eval (gam ρ (vals ρ W.defs)) = B := eB W
    have hfm : evalMem (W.Γ ρ) ρ.mem W.mem (B + BitVec.ofNat 64 i) =
        evalMem (W.Γ ρ) ρ.mem (W.mem.filter (!·.avoidsT W.vi W.defs bufT 256)) (B + BitVec.ofNat 64 i) :=
      evalMem_filter hb bufT 256 ρ.mem (by rw [eB']; exact win B i (by omega)) W.mem
    rw [hfm, wwin]
    simp only [evalMem_cons', evalMem, layer_byte1, Term.eval_add, Term.eval_ofRef, eB]
    have e11 : W.Γ ρ (.var 11) = ρ.var 11 := rfl
    have e12 : W.Γ ρ (.var 12) = ρ.var 12 := rfl
    rw [e11, e12]
    simp only [off_eq B (ρ.var 11) i (by omega), off_eq B (ρ.var 12) i (by omega), hnv, hkv, byte10, byte42]
    by_cases hin : i = n
    · subst hin
      simp [List.getElem_append_right]
    · have hlt : i < n := by omega
      rw [if_neg hin, List.getElem_append_left (by simpa using hlt)]
      simp only [List.getElem_replicate]
      by_cases hik : i = k
      · rw [if_pos hik]; rfl
      · rw [if_neg hik, hmem i (by omega)]; rfl
  · -- taken: back to the head with `k + 1`
    have hf : evalBranch fT.op (fT.a.eval (X.Γ ρ)) (fT.b.eval (X.Γ ρ)) = fT.res := by
      show evalBranch .bne ((X.reg 10).eval (X.Γ ρ)) ((X.reg 11).eval (X.Γ ρ)) = true
      have hv : ¬ ρ.var 12 + 1 = ρ.var 11 := fun h => hlast (by have := congrArg BitVec.toNat h; omega)
      rw [va, vb]; simpa [evalBranch] using hv
    have hT := hX.addFact fT wfT hf
    refine (hT.path pathXT).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have h2 : Sym Q ρ CT s2 _ M2 := h2
    have hR := h2.rebase (ro := ro) 0 ctR ?_ (Rel.rfFits h2.2.1 ctrf)
    rotate_left
    · intro i u v hl hv
      rw [lk1] at hl
      split at hl
      · subst_vars
        cases hl
        rw [hv12] at hv; cases hv
        simp only [Term.eval_addK, Term.eval_ofRef]
        show 0 ≤ (ρ.var 12 + 1).toNat ∧ (ρ.var 12 + 1).toNat ≤ 254 ∧ _
        rw [hk1]; omega
      · cases hl
    rw [Q_restrict] at hR
    refine (ih (n - (k + 1)) (by omega) (k + 1) s2 _ _ M2 rfl (by omega) hs1
      ⟨_, hR, ?_, ?_, ?_, ?_⟩).mono fun _ _ _ _ h => h
    · rw [rebase_var_none (by rw [lk1]; simp) (by decide), hnv]
    · rw [rebase_var (u := (Term.ofRef (.var 12)).addK 1) (by rw [lk1]; simp) (by decide)]
      simp only [Term.eval_addK, Term.eval_ofRef]
      exact hk1
    · rw [eval_rebase bufK1 [] [], hB]
    · -- the stars: the memory of the run is the machine's
      intro j hj
      show s2.mem _ = _
      have hm := h2.2.1.mem
      have hb := boundsOk ρ CT.vi CT.defs h2.2.1.env
      have eB' : bufT.eval (gam ρ (vals ρ CT.defs)) = B := eB CT
      have hfm : evalMem (CT.Γ ρ) ρ.mem CT.mem (B + BitVec.ofNat 64 j) =
          evalMem (CT.Γ ρ) ρ.mem (CT.mem.filter (!·.avoidsT CT.vi CT.defs bufT 256)) (B + BitVec.ofNat 64 j) :=
        evalMem_filter hb bufT 256 ρ.mem (by rw [eB']; exact win B j (by omega)) CT.mem
      rw [hm, hfm, ctwin]
      simp only [evalMem_cons', evalMem, layer_byte1, Term.eval_add, Term.eval_ofRef, eB]
      have e12 : CT.Γ ρ (.var 12) = ρ.var 12 := rfl
      rw [e12]
      simp only [off_eq B (ρ.var 12) j (by omega), hkv, byte42]
      by_cases hjk : j = k
      · rw [if_pos hjk]
      · rw [if_neg hjk]; exact hmem j (by omega)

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
  rintro s1 w1 p1 M1 ⟨hos1, hout1, herr1, ⟨he, ρ1, hz⟩ | ⟨b, rest, hbr, ρ1, hy, hb⟩⟩
  · -- end of input
    refine (hz.path pathZ).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine (Reaches.writeStdout (c := c) (pos := p2) h2 (symStep_of_isEcall zwT) zwOk zwR zwwf).trans ?_
    rintro s3 w3 p3 M3 ⟨hos3, herr3, _, hout3, h3⟩
    refine (h3.path pathZE).mono ?_
    rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
    refine ⟨fun fuel => exit_done h4.1 (symStep_of_isEcall zT) z17 z10 fuel,
      hos3.trans (hos1.trans hos), ?_, herr3.trans (herr1.trans herr)⟩
    rw [hout3, hout1, hout, ← hin, he]
    rfl
  · have hs1 : w1.isStream 1 = true := hy.2.2.1
    have hout' : w1.out = [] := by rw [hout1, hout]
    have herr' : w1.err = [] := by rw [herr1, herr]
    have hos' : w1.os = (initWorld (Image.ofElfChunks cs csSize) wi).os := hos1.trans hos
    refine (hy.path pathY).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, hyb⟩
    -- the value of `n`
    have vn : (Yb.reg 12).eval (Yb.Γ ρ1) = b.toBitVec.setWidth 64 := by
      have hd : Yb.defs[1]? = some (.inb (Term.const 0)) := by decide +kernel
      rw [yb12, Term.eval_ofRef, SState.Γ, gam_atom ρ1 hd (by decide)]
      simp only [Def.eval, Term.eval_const, inByte]
      rw [← hb]; rfl
    have hbn : (b.toBitVec.setWidth 64).toNat = b.toNat := by simp
    have hb8 : b.toNat < 256 := b.toNat_lt
    have hst : wi.stdin = b :: rest := by rw [← hin]; exact hbr
    rcases hyb.split f0 ybwf0 ybwf1 with h0 | h1
    · -- `n = 0`
      have hz : b.toNat = 0 := by
        have e : evalBranch .beq ((Yb.reg 12).eval (Yb.Γ ρ1)) ((Term.const 0).eval (Yb.Γ ρ1)) = true :=
          h0.1.2.1.facts f0 (List.mem_cons_self ..)
        rw [vn] at e
        simp only [evalBranch, Term.eval_const, beq_iff_eq] at e
        have := congrArg BitVec.toNat e
        simp at this; omega
      refine (h0.path pathY0).trans ?_
      rintro s3 w3 p3 M3 ⟨rfl, rfl, h3⟩
      have h3 : SymIO P ρ1 W0 _ s3 _ M3 := h3
      -- the value of atom 1 at the write: 0, by the fact
      have ha : W0.Γ ρ1 (.atom 1) = 0 := by
        have e : evalBranch .beq ((Yb.reg 12).eval (W0.Γ ρ1)) ((Term.const 0).eval (W0.Γ ρ1)) = true :=
          h3.1.2.1.facts f0 w0f
        rw [yb12, Term.eval_ofRef] at e
        simpa [evalBranch] using e
      have eB : bufT.eval (W0.Γ ρ1) = bufT.eval (gam ρ1 []) := by rw [SState.Γ, Term.eval_wf0 bufW]
      have eW12 : (W0.reg 12).eval (W0.Γ ρ1) = 1 := by
        rw [w012]; simp only [Term.eval_addK, Term.eval_ofRef, ha]; rfl
      have eW11 : (W0.reg 11).eval (W0.Γ ρ1) = bufT.eval (gam ρ1 []) := by rw [w011, eB]
      have hK : ((W0.reg 12).eval (W0.Γ ρ1)).toNat ≤ 256 := by rw [eW12]; decide
      refine (Reaches.writeN (c := c) (pos := p3) h3.1 hs1 (symStep_of_isEcall w0T) w017 w010 w0acc hK
        w0wf).trans ?_
      rintro s4 w4 p4 M4 ⟨hos4, herr4, hout4, h4⟩
      refine (Sym.path (pos := p4) h4 pathV).mono ?_
      rintro s5 w5 p5 M5 ⟨rfl, rfl, h5⟩
      refine ⟨fun fuel => exit_done h5 (symStep_of_isEcall vT) v17 v10 fuel, hos4.trans hos', ?_,
        herr4.trans herr'⟩
      rw [hout4, hout', eW12, eW11, hst]
      simp only [Benchmark.Task0006.starsOut, hz, List.replicate_zero, List.nil_append]
      -- the byte at `buf`: the newline
      have hm := h3.1.2.1.mem
      have hbd := boundsOk ρ1 W0.vi W0.defs h3.1.2.1.env
      obtain ⟨rest', hl⟩ : ∃ rest', W0.mem.filter (!·.avoidsT W0.vi W0.defs bufT 256) =
          ⟨bufT.add (Term.ofRef (.atom 1)), 1, Term.const 10, none⟩ :: rest' := by
        have := w0win
        revert this
        cases W0.mem.filter (!·.avoidsT W0.vi W0.defs bufT 256) with
        | nil => intro h; cases h
        | cons x xs => intro h; cases h; exact ⟨xs, rfl⟩
      have e0 : BitVec.ofNat 64 ((bufT.eval (gam ρ1 [])).toNat + 0) = bufT.eval (gam ρ1 []) := by simp
      have eB' : bufT.eval (gam ρ1 (vals ρ1 W0.defs)) = bufT.eval (gam ρ1 []) := eB
      have hfm : evalMem (W0.Γ ρ1) ρ1.mem W0.mem (bufT.eval (gam ρ1 [])) =
          evalMem (W0.Γ ρ1) ρ1.mem (W0.mem.filter (!·.avoidsT W0.vi W0.defs bufT 256))
            (bufT.eval (gam ρ1 [])) :=
        evalMem_filter hbd bufT 256 ρ1.mem (by rw [eB']; simp) W0.mem
      rw [show (1 : BitVec 64).toNat = 1 from rfl, List.range_one, List.map_cons, List.map_nil]
      congr 1
      rw [e0, hm, hfm, hl, evalMem_cons', layer_byte1,
        if_pos (by simp only [Term.eval_add, Term.eval_ofRef, ha, eB]; simp)]
      rfl
    · -- `n ≠ 0`: into the loop
      rw [yf1] at h1
      have hnz : b.toNat ≠ 0 := by
        intro hz
        have e : evalBranch .beq ((Yb.reg 12).eval (Yb.Γ ρ1)) ((Term.const 0).eval (Yb.Γ ρ1)) = false :=
          h1.1.2.1.facts f1 (List.mem_cons_self ..)
        rw [vn] at e
        have h0 : b.toBitVec.setWidth 64 = 0 := BitVec.eq_of_toNat_eq (by rw [hbn]; simpa using hz)
        rw [h0] at e; simp [evalBranch] at e
      refine (h1.path pathY1).trans ?_
      rintro s3 w3 p3 M3 ⟨rfl, rfl, h3⟩
      have h3 : SymIO P ρ1 S1 _ s3 _ M3 := h3
      have vn' : (S1.Γ ρ1) (.atom 1) = b.toBitVec.setWidth 64 := by
        rw [SState.Γ, gam_atom ρ1 s1d1 (by decide)]
        simp only [Def.eval, Term.eval_const, inByte]
        rw [← hb]; rfl
      have hR := h3.1.rebase (ro := ro) 0 s1R ?_ (Rel.rfFits h3.1.2.1 s1rf)
      rotate_left
      · intro i u v hl hv
        rw [lk0] at hl
        split at hl
        · subst_vars
          cases hl
          rw [hv11] at hv; cases hv
          rw [Term.eval_ofRef, vn', hbn]
          refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
        · split at hl
          · subst_vars
            cases hl
            rw [hv12] at hv; cases hv
            simp
          · cases hl
      refine (loop b.toNat _ (by omega) c _ 0 s3 _ p3 M3 rfl (by omega) hs1
        ⟨_, hR, ?_, ?_, rfl, fun j hj => absurd hj (by omega)⟩).mono ?_
      · rw [rebase_var lk0n (by decide), Term.eval_ofRef, vn', hbn]
      · rw [rebase_var lk0k (by decide)]; rfl
      rintro s4 w4 p4 M4 ⟨hos4, herr4, hout4, hx⟩
      refine ⟨hx, hos4.trans hos', ?_, herr4.trans herr'⟩
      rw [hout4, hout', hst]
      rfl

end Benchmark.Task0006.SubRun
