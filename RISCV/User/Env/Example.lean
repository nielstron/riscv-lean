import RISCV.User.Env.Sym
import RISCV.User.Env.Choice

/-!
# A proved replacement

`B` prints `hi\n` with one `write` and exits with status 0; `B'` prints the same bytes with two
`write`s (`h`, then `i\n`). `obligation` proves that `B'` may replace `B`: on every input Linux
accepts, every run of `B'` terminates and is seen as a run of `B`.

Both programs are position-dependent machine code loaded at `0x10000` (`image`); the bytes are
the assembly of `Test/env/hello1.s` and `Test/env/hello2.s`. The runs are computed symbolically
with `env_step` from any initial state: the stack pointer, the memory outside the code and the
world (the file system, standard input, the configuration) stay unknown, so the proofs cover
every input and every resolution of the environment's choices.
-/

namespace RV64.User.Env.Example

open RV64.User RV64.User.Env

def base : BitVec 64 := 0x10000

/-- `write(1, "hi\n", 3); exit(0)` -/
def codeB : List (BitVec 8) := [0x13, 0x05, 0x10, 0x00, 0x97, 0x05, 0x00, 0x00, 0x93, 0x85, 0x05,
  0x02, 0x13, 0x06, 0x30, 0x00, 0x93, 0x08, 0x00, 0x04, 0x73, 0x00, 0x00, 0x00, 0x13, 0x05, 0x00,
  0x00, 0x93, 0x08, 0xd0, 0x05, 0x73, 0x00, 0x00, 0x00, 0x68, 0x69, 0x0a]

/-- `write(1, "h", 1); write(1, "i\n", 2); exit(0)` -/
def codeB' : List (BitVec 8) := [0x13, 0x05, 0x10, 0x00, 0x97, 0x05, 0x00, 0x00, 0x93, 0x85, 0x85,
  0x03, 0x13, 0x06, 0x10, 0x00, 0x93, 0x08, 0x00, 0x04, 0x73, 0x00, 0x00, 0x00, 0x13, 0x05, 0x10,
  0x00, 0x97, 0x05, 0x00, 0x00, 0x93, 0x85, 0x15, 0x02, 0x13, 0x06, 0x20, 0x00, 0x93, 0x08, 0x00,
  0x04, 0x73, 0x00, 0x00, 0x00, 0x13, 0x05, 0x00, 0x00, 0x93, 0x08, 0xd0, 0x05, 0x73, 0x00, 0x00,
  0x00, 0x68, 0x69, 0x0a]

/-- `code` as one read-only, executable segment at `base` -/
def image (code : List (BitVec 8)) : Image :=
  { segments := [(0x10000, ⟨(code.map (·.toNat.toUInt8)).toArray⟩,
                  ⟨0x10000, 0x10000 + code.length, true, false, true⟩)],
    entry := 0x10000 }

/-! ## The initial state -/

theorem image_mem (code : List (BitVec 8)) (hlen : code.length ≤ 2 ^ 20) (a : BitVec 64)
    (h : (a - base).toNat < code.length) : (image code).mem a = code[(a - base).toNat] := by
  have ha : a.toNat = 0x10000 + (a - base).toNat := by unfold base at *; bv_omega
  unfold Image.mem image
  simp only [ha]
  generalize (a - base).toNat = k at h ⊢
  simp [List.find?, ByteArray.get!, ByteArray.size, h]

/-- On an input Linux accepts, `image code` starts in a state whose memory holds `code` at
`base` (as a `loadCode` layer), with the run's memory table describing it, and whose stack pointer
lies in the top 4 MiB of the stack. -/
theorem runImage_eq (code : List (BitVec 8)) (hlen : code.length ≤ 2 ^ 20) (wi : WorldInput)
    (hv : wi.Valid) (c : Choices) (n : Nat) :
    ∃ sp m M, stackTop - 2 ^ 22 ≤ sp.toNat ∧ sp.toNat ≤ stackTop ∧
      ((State.init 0x10000 (loadCode base code m)).setX 2 sp).mem = M.read ∧
      runImage (image code) wi c n =
        runIO n ((State.init 0x10000 (loadCode base code m)).setX 2 sp) (initWorld (image code) wi)
          c entryChoices M := by
  have hsp2 := initialStack_sp (image code) wi c hv
  have hsp := hsp2.1
  let s := entryState (image code) wi c
  have hcode : s.mem = loadCode base code s.mem := by
    funext a
    unfold loadCode
    split
    · rename_i h
      have ha : a.toNat = 0x10000 + (a - base).toNat := by unfold base at *; bv_omega
      show (entryState (image code) wi c).mem a = _
      unfold entryState
      simp only [State.setX_mem, State.init_mem]
      rw [if_neg (by simp [stackTop] at *; omega)]
      exact image_mem code hlen a h
    · rfl
  have hs : s = (State.init 0x10000 (loadCode base code s.mem)).setX 2
      (BitVec.ofNat 64 (initialStack (image code) wi c).1) := by
    rw [← hcode]; rfl
  refine ⟨BitVec.ofNat 64 (initialStack (image code) wi c).1, s.mem, Mem.mk s.mem ((image code).segments.map
      (fun (lo, bs, _) => (lo, lo + bs.size)) ++ [((s.getX 2).toNat, stackTop)]) {}, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [stackTop] at hsp2; omega)]; exact hsp
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [stackTop] at hsp2; omega)]; exact hsp2.2
  · rw [← hs]; exact (Mem.read_empty _ _).symm
  · unfold runImage; rw [← hs]

theorem initWorld_regions (code : List (BitVec 8)) (wi : WorldInput) :
    (initWorld (image code) wi).regions =
      [⟨0x10000, 0x10000 + code.length, true, false, true⟩,
       ⟨stackTop - stackSize, stackTop, true, true, false⟩] := rfl

theorem initWorld_stdout (img : Image) (wi : WorldInput) : (initWorld img wi).isStream 1 = true := by
  rfl

theorem initWorld_stdin (img : Image) (wi : WorldInput) : (initWorld img wi).isStream 0 = true := by
  rfl

/-! ## The runs -/

/-- the registers a system call reads, and the bytes `write` reads -/
macro "regs" : tactic => `(tactic|
  simp [evalOpImm, RV64.addi, RV64.auipc, LinuxAbi.SYS_write, LinuxAbi.SYS_exit])

theorem runB (sp : BitVec 64) (m : BitVec 64 → BitVec 8) (w : World) (c : Choices) (pos : Nat)
    (M : Mem) (hreg : w.regions = [⟨0x10000, 0x10000 + codeB.length, true, false, true⟩,
       ⟨stackTop - stackSize, stackTop, true, true, false⟩])
    (hs : w.isStream 1 = true)
    (hM : ((State.init 0x10000 (loadCode base codeB m)).setX 2 sp).mem = M.read) :
    runIO 30 ((State.init 0x10000 (loadCode base codeB m)).setX 2 sp) w c pos M =
      .done { w with out := w.out ++ [104, 105, 10] } (.exit 0) "exit" := by
  have hc : CodeAt M.read base codeB := by
    rw [← hM]; simp only [State.setX_mem, State.init_mem]; exact codeAt_loadCode (by decide)
  simp only [base] at *
  -- write(1, msg, 3)
  env_step; env_step; env_step; env_step; env_step; env_step
  rw [runIO_ecall hguard hecall (doSyscall_write_stdout ?_ ?_ hs ?_ hM)]
  rotate_left
  · regs
  · regs
  · rw [hreg]; regs; decide
  -- exit(0)
  env_step; env_step; env_step
  rw [runIO_ecall_done hguard hecall (doSyscall_exit ?_)]
  · simp [loadCode, codeB, List.range_succ]
  · regs

theorem runB' (sp : BitVec 64) (m : BitVec 64 → BitVec 8) (w : World) (c : Choices) (pos : Nat)
    (M : Mem) (hreg : w.regions = [⟨0x10000, 0x10000 + codeB'.length, true, false, true⟩,
       ⟨stackTop - stackSize, stackTop, true, true, false⟩])
    (hs : w.isStream 1 = true)
    (hM : ((State.init 0x10000 (loadCode base codeB' m)).setX 2 sp).mem = M.read) :
    runIO 40 ((State.init 0x10000 (loadCode base codeB' m)).setX 2 sp) w c pos M =
      .done { w with out := w.out ++ [104, 105, 10] } (.exit 0) "exit" := by
  have hc : CodeAt M.read base codeB' := by
    rw [← hM]; simp only [State.setX_mem, State.init_mem]; exact codeAt_loadCode (by decide)
  simp only [base] at *
  -- write(1, msg, 1)
  env_step; env_step; env_step; env_step; env_step
  env_step
  rw [runIO_ecall hguard hecall (doSyscall_write_stdout ?_ ?_ hs ?_ hM)]
  rotate_left
  · regs
  · regs
  · rw [hreg]; regs; decide
  -- write(1, msg + 1, 2)
  env_step; env_step; env_step; env_step; env_step
  env_step
  rw [runIO_ecall hguard hecall (doSyscall_write_stdout ?_ ?_ ?_ ?_ hM)]
  rotate_left
  · regs
  · regs
  · exact hs
  · rw [hreg]; regs; decide
  -- exit(0)
  env_step; env_step; env_step
  rw [runIO_ecall_done hguard hecall (doSyscall_exit ?_)]
  · simp [loadCode, codeB', List.range_succ]
  · regs

/-! ## The obligation -/

theorem B_run (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    runImage (image codeB) wi c 30 =
      .done { initWorld (image codeB) wi with out := [104, 105, 10] } (.exit 0) "exit" := by
  obtain ⟨sp, m, M, -, -, hM, e⟩ := runImage_eq codeB (by decide) wi hv c 30
  rw [e, runB sp m _ c _ M (initWorld_regions codeB wi) (initWorld_stdout _ wi) hM]
  rfl

theorem B'_run (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    runImage (image codeB') wi c 40 =
      .done { initWorld (image codeB') wi with out := [104, 105, 10] } (.exit 0) "exit" := by
  obtain ⟨sp, m, M, -, -, hM, e⟩ := runImage_eq codeB' (by decide) wi hv c 40
  rw [e, runB' sp m _ c _ M (initWorld_regions codeB' wi) (initWorld_stdout _ wi) hM]
  rfl

/-- `B'` may replace `B`. -/
theorem obligation : Obligation (image codeB) (image codeB') := by
  apply obligation_of_fixed
  intro wi hv _
  exact ⟨_, ⟨⟨fun _ => 0⟩, 30, by rw [B_run wi hv]; rfl⟩,
    fun c => ⟨40, by rw [B'_run wi hv c]; rfl⟩⟩

end RV64.User.Env.Example
