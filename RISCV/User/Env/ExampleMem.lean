import RISCV.User.Env.ExampleCat

/-!
# A replacement that goes through memory

`B''` (`Test/env/hello3.s`) prints the same `hi\n` as `B` (`Test/env/hello1.s`), but not from
where the bytes lie in the code: it loads them with `lw`, stores them on the stack with `sw` and
writes them from there. `obligation` proves that `B''` may replace `B`. The run reads the code
through the memory table and follows the store into it, so the bytes `write` prints are the ones
the store put on the stack.
-/

namespace RV64.User.Env.ExampleMem

open RV64.User RV64.User.Env Example ExampleCat

/-- `Test/env/hello3.s` -/
def codeB'' : List (BitVec 8) := [0x97, 0x05, 0x00, 0x00, 0x93, 0x85, 0x05, 0x03, 0x83, 0xa2, 0x05,
  0x00, 0x23, 0x28, 0x51, 0xfe, 0x13, 0x05, 0x10, 0x00, 0x93, 0x05, 0x01, 0xff, 0x13, 0x06, 0x30,
  0x00, 0x93, 0x08, 0x00, 0x04, 0x73, 0x00, 0x00, 0x00, 0x13, 0x05, 0x00, 0x00, 0x93, 0x08, 0xd0,
  0x05, 0x73, 0x00, 0x00, 0x00, 0x68, 0x69, 0x0a, 0x00]

theorem runB'' (sp : BitVec 64) (m : BitVec 64 → BitVec 8) (w : World) (c : Choices) (pos : Nat)
    (M : Mem) (hlo : stackTop - 2 ^ 22 ≤ sp.toNat) (hhi : sp.toNat ≤ stackTop)
    (hreg : w.regions = regions codeB''.length) (hs : w.isStream 1 = true)
    (hM : ((State.init 0x10000 (loadCode base codeB'' m)).setX 2 sp).mem = M.read) :
    runIO 30 ((State.init 0x10000 (loadCode base codeB'' m)).setX 2 sp) w c pos M =
      .done { w with out := w.out ++ [104, 105, 10] } (.exit 0) "exit" := by
  have hc : CodeAt M.read base codeB'' := by
    rw [← hM]; simp only [State.setX_mem, State.init_mem]; exact codeAt_loadCode (by decide)
  -- the buffer `sp - 16`
  have hb : (sp + 18446744073709551600#64).toNat = sp.toNat - 16 := by
    simp only [stackTop] at hlo hhi; bv_omega
  have hblo : stackTop - stackSize ≤ (sp + 18446744073709551600#64).toNat := by
    rw [hb]; simp only [stackTop, stackSize] at hlo hhi ⊢; omega
  have hbhi : (sp + 18446744073709551600#64).toNat + 4 ≤ stackTop := by
    rw [hb]; simp only [stackTop, stackSize] at hlo hhi ⊢; omega
  have hlen : codeB''.length = 52 := rfl
  -- t0 := the 4 bytes at msg; store them at sp - 16
  env_step; env_step; env_step; env_step
  case access =>
    apply inRegions_stack rfl _ hblo hbhi
    rw [hb, hlen]; simp only [stackTop, stackSize] at hlo hhi ⊢; omega
  case code => exact codeAt_buf hc (by decide) hblo hbhi
  -- write(1, sp - 16, 3)
  env_step; env_step; env_step; env_step; env_step
  refine (runIO_ecall hguard hecall (doSyscall_write_stdout ?_ ?_ hs ?_ hM)).trans ?_
  · reg_read; decide
  · reg_read; decide
  · reg_read; rw [hreg]
    apply inRegions_stack rfl _ hblo (by simp only [BitVec.toNat_ofNat]; omega)
    rw [hb, hlen]; simp only [stackTop, stackSize] at hlo hhi ⊢; omega
  -- exit(0)
  env_step; env_step; env_step
  refine (runIO_ecall_done hguard hecall (doSyscall_exit ?_)).trans ?_
  · reg_read; decide
  · reg_read
    simp only [State.setX_mem, State.next_mem, show (3#64).toNat = 3 from rfl]
    rw [storeValue_readAll _ _ _ _ 3 (by decide)]
    rfl

theorem B''_run (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    runImage (image codeB'') wi c 30 =
      .done { initWorld (image codeB'') wi with out := [104, 105, 10] } (.exit 0) "exit" := by
  obtain ⟨sp, m, M, hlo, hhi, hM, e⟩ := runImage_eq codeB'' (by decide) wi hv c 30
  rw [e, runB'' sp m _ c _ M hlo hhi (initWorld_regions codeB'' wi) (initWorld_stdout _ wi) hM]
  rfl

/-- `B''` may replace `B`. -/
theorem obligation : Obligation (image codeB) (image codeB'') := by
  apply obligation_of_fixed
  intro wi hv _
  exact ⟨_, ⟨⟨fun _ => 0⟩, 30, by rw [B_run wi hv]; rfl⟩,
    fun c => ⟨30, by rw [B''_run wi hv c]; rfl⟩⟩

end RV64.User.Env.ExampleMem
