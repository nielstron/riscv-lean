import T7Status

/-!
# (copied from task0005's proof, `submissions/task0005/gauss/proof/Read.lean`)

From the entry of a static musl program to its first read of standard input

`to_read`: musl's start-up (with its program-name loop, `argv_loop`), `set_tid_address`, and on to
a state `RD` at the first `read`, given the executor's runs between them (as `assemble.py` of
`scripts/symexec` chains them, with `set_tid_address` also keeping standard input).

`read_byte`: `read(0, buf, 1)` there. The input variables become the bytes of standard input
(`SymIO.install`); at the end of input the read returns 0, otherwise it reads one byte, which is
the first byte of standard input.
-/

namespace RV64.User.Env.SymExec

open RV64.User

theorem initWorld_out (A : Image) (wi : WorldInput) : (initWorld A wi).out = [] := rfl
theorem initWorld_err (A : Image) (wi : WorldInput) : (initWorld A wi).err = [] := rfl
theorem initWorld_stream0 (A : Image) (wi : WorldInput) : (initWorld A wi).isStream 0 = true := rfl
theorem initWorld_stream1 (A : Image) (wi : WorldInput) : (initWorld A wi).isStream 1 = true := rfl
theorem initWorld_stdin_eq (A : Image) (wi : WorldInput) : (initWorld A wi).stdin = wi.stdin := rfl

theorem to_read {cs : List Nat} {n : Nat} {L : Elf.Layout} {aLast ssH B0 bLast RD : SState}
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
    {wi : WorldInput} (hv : wi.Valid) (c : Choices) :
    Reaches c (entryState (Image.ofElfChunks cs n) wi c) (initWorld (Image.ofElfChunks cs n) wi)
      entryChoices (startMem (Image.ofElfChunks cs n) wi c)
      (fun s w _ M => w.os = (initWorld (Image.ofElfChunks cs n) wi).os ∧ w.out = [] ∧ w.err = [] ∧
        w.stdin = wi.stdin ∧ w.dirs = [] ∧ ∃ ρ, Sym (Prog.ofLayout cs n L) ρ RD s w M) := by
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
  refine (Reaches.tidIO h (symStep_of_isEcall tT) t17 tav twf).trans ?_
  rintro _ _ _ _ ⟨hos, hout, herr, hin, hd, _, h⟩
  refine (Sym.path h pC).mono ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  rw [initWorld_out] at hout
  rw [initWorld_err] at herr
  rw [initWorld_stdin_eq] at hin
  exact ⟨hos, hout, herr, hin, hd, _, h⟩

/-- `Reaches.readStdin` (`SymExec/IO.lean`), copied, with the world's directory streams kept -/
theorem Reaches.readStdinD {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {ipos : Term} {s : State}
    {w : World} {pos : Nat} {M : Mem} {hi : Nat} (h : SymIO P ρ ss ipos s w M)
    (hs : symStep P ss = .ecall) (hok : readOk P ss ipos hi = true)
    (hwf : (ss.afterRead ipos hi).wf = true) (hwf1 : ss.afterCall.wf = true) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧
      w'.dirs = w.dirs ∧
      ((w.stdin = [] ∧ ∃ ρ', SymIO P ρ' (ss.afterCallIn 0 0) ipos s' w' M') ∨
       (w.stdin ≠ [] ∧ ∃ ρ', SymIO P ρ' (ss.afterRead ipos hi)
          (ipos.add (Term.ofRef (.var ss.vi.length))) s' w' M' ∧
          w'.stdin = w.stdin.drop (ρ'.var ss.vi.length).toNat ∧ 1 ≤ (ρ'.var ss.vi.length).toNat ∧
          (ρ'.var ss.vi.length).toNat ≤ w.stdin.length ∧ (ρ'.var ss.vi.length).toNat ≤ hi ∧
          ipos.eval (gam ρ' []) = ipos.eval (gam ρ []) ∧
          ∀ j, inByte8 (gam ρ' []) j = inByte8 (gam ρ []) j))) := by
  obtain ⟨⟨hrs, hrel, hM⟩, h0, h1, hiw, hst⟩ := h
  simp only [readOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h17, h10⟩, hcnt⟩, hacc⟩, hip⟩, hv⟩, hipav⟩, hav⟩ := hok
  have ⟨hw, hst'⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_read := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = 0 := by rw [hrel.regs, h10, Term.eval_const]
  have hfd : ((s.getX 10).setWidth 32).toInt = 0 := by rw [e10]; rfl
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  -- the count and the input position
  cases hc : natRange ss.vi ss.defs (ss.reg 12) with
  | none => rw [hc] at hcnt; cases hcnt
  | some p =>
  obtain ⟨clo, chi⟩ := p
  rw [hc] at hcnt
  simp only [decide_eq_true_eq] at hcnt
  have hcr := natRange_sound hb hc
  have e12 : s.getX 12 = (ss.reg 12).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 12
  cases hpr : natRange ss.vi ss.defs ipos with
  | none => rw [hpr] at hip; cases hip
  | some p =>
  obtain ⟨ilo, ihi⟩ := p
  rw [hpr] at hip
  simp only [decide_eq_true_eq] at hip
  have hpv := natRange_sound hb hpr
  have hpv' : (ipos.eval (gam ρ [])).toNat ≤ ihi := by
    have := hpv.2; rwa [Term.eval_wf0 hiw] at this
  have hreg := accessOk_sound hb hrel.rf hacc
  have e11 : s.getX 11 = (ss.reg 11).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 11
  rw [← e11] at hreg
  by_cases he : w.stdin = []
  · -- end of input
    have hsys := doSyscall_read_stdin_eof (c := c) (pos := pos) (M := M) e17 hfd h0 he
    refine ⟨1, _, w, pos, M, fun fuel => runIO_ecall hw hst' hsys, rfl, rfl, rfl, rfl,
      Or.inl ⟨he, ρ.subst [(ss.vi.length, Term.const (BitVec.ofInt 64 0))] (ss.Γ ρ), ?_⟩⟩
    have hr1 := hrel.fresh (BitVec.ofInt 64 0)
      (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf1
    refine ⟨⟨hrs, ?_, by rw [setX_mem]; exact hM⟩, h0, h1, hiw, fun i hi' => by simp [he] at hi'⟩
    have := Rel.modify (ss' := ss.afterCallIn 0 0) (X := ({ s.setX 10 (BitVec.ofInt 64 0) with
        pc := s.pc + 4 } : State).mem) hr1 hwf1
      (EnvOk.tighten hr1.env (by rw [subst_var_self]; simp) (by rw [subst_var_self]; simp))
      rfl rfl rfl rfl rfl (fun f hf => hr1.facts f hf) hr1.mem
    exact this
  · -- `n` bytes
    have hlen : 0 < w.stdin.length := List.length_pos_iff.mpr he
    have hc0 : (s.getX 12).toNat ≠ 0 := by rw [e12]; omega
    have hmin : 0 < Nat.min (s.getX 12).toNat w.stdin.length := by
      simp only [Nat.min_def]; split <;> omega
    have hmod := Nat.mod_lt (c.next pos) hmin
    have hmin2 : Nat.min (s.getX 12).toNat w.stdin.length ≤ (s.getX 12).toNat ∧
        Nat.min (s.getX 12).toNat w.stdin.length ≤ w.stdin.length := by
      simp only [Nat.min_def]; split <;> omega
    generalize hn : c.next pos % Nat.min (s.getX 12).toNat w.stdin.length + 1 = n at *
    have hn1 : 1 ≤ n ∧ n ≤ (s.getX 12).toNat ∧ n ≤ w.stdin.length := by omega
    have hnhi : n ≤ hi := by rw [e12] at hn1; omega
    have hregion : SysM.inRegions w.regions (·.w) (s.getX 11).toNat
        (c.next pos % Nat.min (s.getX 12).toNat w.stdin.length + 1) = true := by
      rw [hn, hrs]; exact inRegions_mono hreg hnhi
    have hsys := doSyscall_read_stdin (c := c) (pos := pos) (M := M) e17 hfd h0 hc0 he hregion
    rw [hn] at hsys
    refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst' hsys, rfl, rfl, rfl, rfl,
      Or.inr ⟨he, ρ.subst [(ss.vi.length, Term.const (BitVec.ofInt 64 n))] (ss.Γ ρ), ?_⟩⟩
    have hr1 := hrel.fresh (BitVec.ofInt 64 n)
      (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf1
    have hn64 : n < 2 ^ 64 := by have := (s.getX 12).isLt; omega
    have hxn : (BitVec.ofInt 64 (n : Int)).toNat = n := by
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    generalize hρ' : ρ.subst [(ss.vi.length, Term.const (BitVec.ofInt 64 n))] (ss.Γ ρ) = ρ' at *
    have hvar : ρ'.var ss.vi.length = BitVec.ofInt 64 n := by rw [← hρ']; exact subst_var_self _ _ _ _
    have hin : ∀ (vs vs' : List (BitVec 64)) j, inByte8 (gam ρ' vs) j = inByte8 (gam ρ vs') j := by
      intro vs vs' j; rw [← hρ']; exact inByte8_subst hv vs vs' j
    have hpos : ∀ vs, ipos.eval (gam ρ' vs) = ipos.eval (gam ρ []) := by
      intro vs; rw [← hρ']; exact eval_subst_wf0 hiw hipav vs
    refine ⟨?_, by rw [hvar, hxn], by rw [hvar, hxn]; omega, by rw [hvar, hxn]; omega,
      by rw [hvar, hxn]; exact hnhi, hpos [], fun j => hin [] [] j⟩
    have hs1 := setX_mem s 10 (BitVec.ofInt 64 n)
    have hm1 : evalMem (ss.afterCall.Γ ρ') ρ.mem ss.mem = M.read := by
      have := hr1.mem; rw [hs1, hM] at this
      have e : ρ'.mem = ρ.mem := by rw [← hρ']; rfl
      rw [e] at this; exact this.symm
    have r11 : (ss.reg 11).eval (ss.afterCall.Γ ρ') = s.getX 11 := by
      have : (s.setX 10 (BitVec.ofInt 64 n)).getX 11 = _ := hr1.regs 11
      rw [State.getX_setX_ne _ _ _ _ (by decide), afterCall_reg _ (by decide)] at this
      exact this.symm
    have r12 : (ss.reg 12).eval (ss.afterCall.Γ ρ') = s.getX 12 := by
      have : (s.setX 10 (BitVec.ofInt 64 n)).getX 12 = _ := hr1.regs 12
      rw [State.getX_setX_ne _ _ _ _ (by decide), afterCall_reg _ (by decide)] at this
      exact this.symm
    rw [State.mem_setX]
    refine ⟨⟨hrs, ?_, rfl⟩, h0, h1, Term.wf_add hiw (by simp [Term.ofRef, Term.wf, Ref.wf]), ?_⟩
    · apply Rel.modify (ss' := ss.afterRead ipos hi) hr1 hwf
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
        have e : ρ'.mem = ρ.mem := by rw [← hρ']; rfl
        rw [e, hm1]
        funext b
        simp only [Wr.layer, r11, Term.eval_ofRef]
        rw [writeAll_read _ _ _ (by simp; omega)]
        have hl : (List.take n w.stdin).length = n := by simp; omega
        have hv' : ((ss.afterCall.Γ ρ') (.var ss.vi.length)).toNat = n := by
          simp only [SState.Γ, gam, hvar, hxn]
        simp only [hv', hl]
        split
        · rename_i hd
          rw [List.getElem_take, hst _ (by omega),
            show SState.Γ ρ' ss.afterCall = gam ρ' (vals ρ' ss.afterCall.defs) from rfl,
            hin _ [] _, hpos]
        · rfl
    · intro i hi'
      simp only [List.length_drop] at hi'
      simp only [List.getElem_drop]
      rw [hst _ (by omega), hin [] [] , Term.eval_add, hpos, Term.eval_ofRef]
      show _ = inByte8 (gam ρ []) ((ipos.eval (gam ρ []) + ρ'.var ss.vi.length).toNat + i)
      rw [hvar, BitVec.toNat_add, hxn, Nat.mod_eq_of_lt (by omega)]
      congr 1; omega


theorem isStream_of_os {w w' : World} (h : w'.os = w.os) (fd : Nat) : w'.isStream fd = w.isStream fd := by
  unfold World.isStream; rw [h]

/-- **`read(0, buf, 1)`** at the first read: at the end of input, a state related to
`RD.afterCallIn 0 0`; otherwise one related to `RD.afterRead 0 1`, in which input byte 0 is the
first byte of standard input. The world's file system and output stay. -/
theorem read_byte {c : Choices} {P : Prog} {ρ : Env} {RD : SState} {s : State} {w : World} {pos : Nat}
    {M : Mem} (h : Sym P ρ RD s w M) (h0 : w.isStream 0 = true) (h1 : w.isStream 1 = true)
    (hf : RD.inputFree = true) (hT : isEcall P RD = true) (hok : readOk P RD (Term.const 0) 1 = true)
    (hwf : (RD.afterRead (Term.const 0) 1).wf = true) (hwf1 : RD.afterCall.wf = true) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧
      w'.dirs = w.dirs ∧
      ((w.stdin = [] ∧ ∃ ρ', SymIO P ρ' (RD.afterCallIn 0 0) (Term.const 0) s' w' M') ∨
       (∃ b rest, w.stdin = b :: rest ∧ ∃ ρ', SymIO P ρ' (RD.afterRead (Term.const 0) 1)
          ((Term.const 0).add (Term.ofRef (.var RD.vi.length))) s' w' M' ∧
          inByte8 (gam ρ' []) 0 = b.toBitVec))) := by
  have hio := SymIO.install h h0 h1 hf
  have hst := hio.2.2.2.2
  refine (Reaches.readStdinD (c := c) (pos := pos) hio (symStep_of_isEcall hT) hok hwf hwf1).mono ?_
  rintro s' w' _ M' ⟨hos, hout, herr, hd, ⟨he, ρ', h'⟩ | ⟨hne, ρ', h', _, _, _, _, _, hinb⟩⟩
  · exact ⟨hos, hout, herr, hd, Or.inl ⟨he, ρ', h'⟩⟩
  · obtain ⟨b, rest, hbr⟩ : ∃ b rest, w.stdin = b :: rest := by
      cases e : w.stdin with
      | nil => exact absurd e hne
      | cons b rest => exact ⟨b, rest, rfl⟩
    refine ⟨hos, hout, herr, hd, Or.inr ⟨b, rest, hbr, ρ', h', ?_⟩⟩
    have := hst 0 (by rw [hbr]; simp)
    simp only [Term.eval_const, Nat.add_zero] at this
    rw [hinb]
    have e0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [e0] at this
    rw [← this]
    simp [hbr]

end RV64.User.Env.SymExec
