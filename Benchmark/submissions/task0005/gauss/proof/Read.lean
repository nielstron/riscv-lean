import T5Status

/-!
# From the entry of a static musl program to its first read of standard input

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
        w.stdin = wi.stdin ∧ ∃ ρ, Sym (Prog.ofLayout cs n L) ρ RD s w M) := by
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
  rintro _ _ _ _ ⟨hos, hout, herr, hin, _, h⟩
  refine (Sym.path h pC).mono ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  rw [initWorld_out] at hout
  rw [initWorld_err] at herr
  rw [initWorld_stdin_eq] at hin
  exact ⟨hos, hout, herr, hin, _, h⟩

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
      ((w.stdin = [] ∧ ∃ ρ', SymIO P ρ' (RD.afterCallIn 0 0) (Term.const 0) s' w' M') ∨
       (∃ b rest, w.stdin = b :: rest ∧ ∃ ρ', SymIO P ρ' (RD.afterRead (Term.const 0) 1)
          ((Term.const 0).add (Term.ofRef (.var RD.vi.length))) s' w' M' ∧
          inByte8 (gam ρ' []) 0 = b.toBitVec))) := by
  have hio := SymIO.install h h0 h1 hf
  have hst := hio.2.2.2.2
  refine (Reaches.readStdin (c := c) (pos := pos) hio (symStep_of_isEcall hT) hok hwf hwf1).mono ?_
  rintro s' w' _ M' ⟨hos, hout, herr, ⟨he, ρ', h'⟩ | ⟨hne, ρ', h', _, _, _, _, _, hinb⟩⟩
  · exact ⟨hos, hout, herr, Or.inl ⟨he, ρ', h'⟩⟩
  · obtain ⟨b, rest, hbr⟩ : ∃ b rest, w.stdin = b :: rest := by
      cases e : w.stdin with
      | nil => exact absurd e hne
      | cons b rest => exact ⟨b, rest, rfl⟩
    refine ⟨hos, hout, herr, Or.inr ⟨b, rest, hbr, ρ', h', ?_⟩⟩
    have := hst 0 (by rw [hbr]; simp)
    simp only [Term.eval_const, Nat.add_zero] at this
    rw [hinb]
    have e0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [e0] at this
    rw [← this]
    simp [hbr]

end RV64.User.Env.SymExec
