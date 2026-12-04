import RISCV.User.Env.Buffer
import RISCV.User.Env.Example

/-!
# A proved replacement with a loop: two `cat`s

`code1` copies standard input to standard output with `read(0, buf, 1)` and `write(1, buf, n)`
until `read` returns 0, then exits with status 0; `code64` is the same program reading up to 64
bytes at a time (the assembly of `Test/env/cat1.s` and `Test/env/cat64.s`). Each may replace the
other (`obligation`, `obligation'`): on every input Linux accepts, each run of either program
terminates, writes all of standard input to standard output and exits with 0, whatever sizes the
environment chooses for the reads.

The proofs follow the loop with an invariant over an abstract state at the loop head (`loop1`):
the program counter, the buffer address in `s0`, the code in memory (`CodeAt`), and a bound `L` on
the input left, by induction on which the loop ends. One iteration runs `read`, which returns some
`m` bytes, `0 < m ≤ count` (`runIO_read_stdin`), then `afterRead1` writes them back out: they are
read back from the buffer (`writeAll_readBack`), and the code is untouched (`codeAt_buf`).
-/

namespace RV64.User.Env.ExampleCat

open RV64.User RV64.User.Env Example

/-- the regions of a program loaded at `0x10000` with `len` bytes, and the stack (as in
`initWorld_regions`) -/
def regions (len : Nat) : List Region :=
  [⟨0x10000, 0x10000 + len, true, false, true⟩, ⟨stackTop - stackSize, stackTop, true, true, false⟩]

/-- a buffer on the stack is mapped readable and writable -/
theorem inRegions_stack {len a n : Nat} {perm : Region → Bool}
    (hp : perm ⟨stackTop - stackSize, stackTop, true, true, false⟩ = true)
    (ha : 0x10000 + len ≤ a) (hlo : stackTop - stackSize ≤ a) (hhi : a + n ≤ stackTop) :
    SysM.inRegions (regions len) perm a n = true := by
  unfold SysM.inRegions
  by_cases hn : n = 0
  · simp [hn]
  simp only [regions, List.length_cons, List.length_nil, SysM.inRegions.go, List.find?]
  have h1 : ¬ (a < 0x10000 + len) := by omega
  have h2 : a < stackTop := by omega
  simp only [h1, h2, hp, hlo, hn, decide_false, decide_true, Bool.and_false,
    Bool.false_or, Bool.true_and, Bool.and_self]
  have e1 : a + n ≤ 2 ^ 64 := by simp only [stackTop] at hhi; omega
  have e3 : stackTop ≥ a + n := hhi
  simp [e1, e3]

/-- `Test/env/cat1.s` -/
def code1 : List (BitVec 8) := [0x13, 0x04, 0x01, 0xfc, 0x13, 0x05, 0x00, 0x00, 0x93, 0x05, 0x04,
  0x00, 0x13, 0x06, 0x10, 0x00, 0x93, 0x08, 0xf0, 0x03, 0x73, 0x00, 0x00, 0x00, 0x63, 0x0e, 0x05,
  0x00, 0x13, 0x06, 0x05, 0x00, 0x13, 0x05, 0x10, 0x00, 0x93, 0x05, 0x04, 0x00, 0x93, 0x08, 0x00,
  0x04, 0x73, 0x00, 0x00, 0x00, 0x6f, 0xf0, 0x5f, 0xfd, 0x13, 0x05, 0x00, 0x00, 0x93, 0x08, 0xd0,
  0x05, 0x73, 0x00, 0x00, 0x00]

/-- `Test/env/cat64.s` -/
def code64 : List (BitVec 8) := [0x13, 0x04, 0x01, 0xfc, 0x13, 0x05, 0x00, 0x00, 0x93, 0x05, 0x04,
  0x00, 0x13, 0x06, 0x00, 0x04, 0x93, 0x08, 0xf0, 0x03, 0x73, 0x00, 0x00, 0x00, 0x63, 0x0e, 0x05,
  0x00, 0x13, 0x06, 0x05, 0x00, 0x13, 0x05, 0x10, 0x00, 0x93, 0x05, 0x04, 0x00, 0x93, 0x08, 0x00,
  0x04, 0x73, 0x00, 0x00, 0x00, 0x6f, 0xf0, 0x5f, 0xfd, 0x13, 0x05, 0x00, 0x00, 0x93, 0x08, 0xd0,
  0x05, 0x73, 0x00, 0x00, 0x00]

macro "regs" : tactic => `(tactic|
  simp [evalOpImm, RV64.addi, RV64.auipc, LinuxAbi.SYS_write, LinuxAbi.SYS_exit, LinuxAbi.SYS_read,
    State.getX_setX])

/-- a buffer on the stack lies clear of the code -/
theorem codeAt_buf {M : Mem} {code : List (BitVec 8)} {buf : BitVec 64} {bs : ByteSeq}
    (hc : CodeAt M.read base code) (hl : code.length ≤ 2 ^ 20)
    (hlo : stackTop - stackSize ≤ buf.toNat) (hhi : buf.toNat + bs.length ≤ stackTop) :
    CodeAt (M.writeAll buf.toNat bs).read base code := by
  apply codeAt_writeAll hc
  intro k hk i hi e
  simp only [stackTop, stackSize] at hlo hhi
  have h1 : (BitVec.ofNat 64 (buf.toNat + i)).toNat = buf.toNat + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 k).toNat = 0x10000 + k := by
    have hk' : k < 2 ^ 20 := by omega
    unfold base; rw [BitVec.toNat_add]; simp; omega
  have := congrArg BitVec.toNat e
  omega

/-! ## `cat1` -/

/-- the loop at the end of the input -/
theorem eof1 (F : Nat) (s : State) (w : World) (c : Choices) (pos : Nat) (M : Mem)
    (he : w.stdin = []) (hpc : s.pc = 0x10004) (hM : s.mem = M.read) (hc : CodeAt M.read base code1)
    (hreg : w.regions = regions code1.length) (h0 : w.isStream 0 = true) :
    runIO (F + 9) s w c pos M =
      .done { w with out := w.out ++ w.stdin, stdin := [] } (.exit 0) "exit" := by
  env_step; env_step; env_step; env_step; env_step
  rw [runIO_ecall hguard hecall (doSyscall_read_stdin_eof ?_ ?_ h0 he)]
  rotate_left
  · regs
  · regs
  env_step; env_step; env_step; env_step
  rw [runIO_ecall_done hguard hecall (doSyscall_exit ?_)]
  · simp only [he, List.append_nil, RunResult.done.injEq, and_true]
    cases w; simp_all
  · regs


/-- after `read` returned `n` bytes: write them, back to the loop head -/
theorem afterRead1 {F : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {buf : BitVec 64} {n : Nat} {r : RunResult}
    (hpc : s.pc = 0x10018) (hx : s.getX 10 = BitVec.ofNat 64 n) (h8 : s.getX 8 = buf)
    (hn0 : 0 < n) (hn : n ≤ 64) (hlo : stackTop - stackSize ≤ buf.toNat) (hhi : buf.toNat + 64 ≤ stackTop)
    (hM : s.mem = M.read) (hc : CodeAt M.read base code1) (hreg : w.regions = regions code1.length)
    (h1 : w.isStream 1 = true)
    (k : ∀ s2 : State, s2.pc = 0x10004 → s2.getX 8 = buf → s2.mem = M.read →
      runIO F s2 { w with out := w.out ++ (List.range n).map fun i =>
        (M.read (BitVec.ofNat 64 (buf.toNat + i))).toNat.toUInt8 } c pos M = r) :
    runIO (F + 7) s w c pos M = r := by
  have hx' : s.getX 10#5 = BitVec.ofNat 64 n := hx
  have h8' : s.getX 8#5 = buf := h8
  have hnz : BitVec.ofNat 64 n ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  env_step
  · exact absurd hbr hnz
  env_step; env_step; env_step; env_step; env_step
  rw [runIO_write_stdout (a := buf) (k := n) hguard hecall ?_ ?_ ?_ ?_ (by omega) h1 ?_ hM]
  rotate_left
  · regs
  · regs
  · regs
  · simp
  · rw [hreg]
    apply inRegions_stack rfl _ hlo (by omega)
    rw [show code1.length = 64 from rfl]; simp only [stackTop, stackSize] at hlo ⊢; omega
  env_step
  refine k _ ?_ ?_ ?_
  · simp only [State.withPc_pc, hpc]; decide
  · repeat (first | rw [State.getX_withPc] | rw [State.getX_next] |
      rw [State.getX_setX_ne _ _ _ _ (by decide)])
    exact h8'
  · simpa using hM

theorem loop1 (L : Nat) : ∀ (F : Nat) (s : State) (w : World) (c : Choices) (pos : Nat) (M : Mem)
    (buf : BitVec 64), w.stdin.length ≤ L → s.pc = 0x10004 → s.getX 8 = buf →
    stackTop - stackSize ≤ buf.toNat → buf.toNat + 64 ≤ stackTop →
    s.mem = M.read → CodeAt M.read base code1 → w.regions = regions code1.length →
    w.isStream 0 = true → w.isStream 1 = true →
    runIO (F + 20 * L + 20) s w c pos M =
      .done { w with out := w.out ++ w.stdin, stdin := [] } (.exit 0) "exit" := by
  induction L with
  | zero =>
    intro F s w c pos M buf hL hpc hbuf hlo hhi hM hc hreg h0 h1
    rw [show F + 20 * 0 + 20 = (F + 11) + 9 by omega]
    exact eof1 _ s w c pos M (List.eq_nil_of_length_eq_zero (by omega)) hpc hM hc hreg h0
  | succ L ih =>
    intro F s w c pos M buf hL hpc hbuf hlo hhi hM hc hreg h0 h1
    by_cases he : w.stdin = []
    · rw [show F + 20 * (L + 1) + 20 = (F + 20 * L + 31) + 9 by omega]
      exact eof1 _ s w c pos M he hpc hM hc hreg h0
    have hbuf' : s.getX 8#5 = buf := hbuf
    have hlen : code1.length = 64 := rfl
    have hreg' : ∀ m ≤ 64, SysM.inRegions w.regions (·.w) buf.toNat m = true := by
      intro m hm; rw [hreg]
      apply inRegions_stack rfl _ hlo (by omega)
      rw [hlen]; simp only [stackTop, stackSize] at hlo ⊢; omega
    env_step; env_step; env_step; env_step; env_step
    rw [show F + 20 * (L + 1) + 16 = (F + 20 * L + 28) + 7 + 1 by omega]
    refine runIO_read_stdin (a := buf) (k := 1) hguard hecall ?_ ?_ ?_ ?_ (by decide) (by decide)
      h0 he (hreg' 1 (by decide)) (fun m hm _ => hreg' m (by omega)) ?_
    · regs
    · regs
    · regs
    · regs
    intro m s' hm0 hm1 hml hpc' hx hq hM'
    have hb := writeAll_readBack M buf.toNat (w.stdin.take m) (by simp; omega)
    simp only [List.length_take, Nat.min_eq_left hml] at hb
    rw [show F + 20 * L + 35 = (F + 20 * L + 28) + 7 by omega]
    apply afterRead1 (n := m) (buf := buf) ?_ hx ?_ hm0 (by omega) hlo hhi hM' ?_ (by exact hreg) (by exact h1)
    · intro s2 hpc2 h82 hM2
      rw [hb, show F + 20 * L + 28 = (F + 8) + 20 * L + 20 by omega]
      rw [ih (F + 8) s2 _ c (pos + 1) _ buf (by simp; omega) hpc2 h82 hlo hhi hM2 ?_ (by exact hreg)
        (by exact h0) (by exact h1)]
      · simp only [List.append_assoc, List.take_append_drop]
      · exact codeAt_buf hc (by decide) hlo (by simp; omega)
    · rw [hpc']; simp only [State.next_pc, State.setX_pc, hpc]; decide
    · rw [hq 8 (by decide)]
      repeat (first | rw [State.getX_withPc] | rw [State.getX_next] |
        rw [State.getX_setX_ne _ _ _ _ (by decide)])
      exact hbuf'
    · exact codeAt_buf hc (by decide) hlo (by simp; omega)

/-- from the entry: `s0 := sp - 64`, then the loop -/
theorem start1 (sp : BitVec 64) (m : BitVec 64 → BitVec 8) (w : World) (c : Choices) (pos : Nat)
    (M : Mem) (hlo : stackTop - 2 ^ 22 ≤ sp.toNat) (hhi : sp.toNat ≤ stackTop)
    (hreg : w.regions = regions code1.length) (h0 : w.isStream 0 = true)
    (h1 : w.isStream 1 = true)
    (hM : ((State.init 0x10000 (loadCode base code1 m)).setX 2 sp).mem = M.read) :
    runIO (20 * w.stdin.length + 30) ((State.init 0x10000 (loadCode base code1 m)).setX 2 sp) w c
      pos M = .done { w with out := w.out ++ w.stdin, stdin := [] } (.exit 0) "exit" := by
  have hc : CodeAt M.read base code1 := by
    rw [← hM]; simp only [State.setX_mem, State.init_mem]; exact codeAt_loadCode (by decide)
  rw [show 20 * w.stdin.length + 30 = (9 + 20 * w.stdin.length + 20) + 1 by omega]
  env_step
  refine loop1 w.stdin.length 9 _ w c pos M _ (Nat.le_refl _) ?_ rfl ?_ ?_ hM hc hreg h0 h1
  · simp only [State.next_pc, State.setX_pc, State.init_pc]; decide
  all_goals
    rw [State.getX_next, show ∀ (t : State) (v : BitVec 64), (t.setX 8#5 v).getX 8 = v from
      fun t v => State.getX_setX_self t 8#5 v (by decide)]
    simp only [stackTop, stackSize] at hlo hhi ⊢
    bv_omega

/-! ## `cat64` -/

/-- the loop at the end of the input -/
theorem eof64 (F : Nat) (s : State) (w : World) (c : Choices) (pos : Nat) (M : Mem)
    (he : w.stdin = []) (hpc : s.pc = 0x10004) (hM : s.mem = M.read) (hc : CodeAt M.read base code64)
    (hreg : w.regions = regions code64.length) (h0 : w.isStream 0 = true) :
    runIO (F + 9) s w c pos M =
      .done { w with out := w.out ++ w.stdin, stdin := [] } (.exit 0) "exit" := by
  env_step; env_step; env_step; env_step; env_step
  rw [runIO_ecall hguard hecall (doSyscall_read_stdin_eof ?_ ?_ h0 he)]
  rotate_left
  · regs
  · regs
  env_step; env_step; env_step; env_step
  rw [runIO_ecall_done hguard hecall (doSyscall_exit ?_)]
  · simp only [he, List.append_nil, RunResult.done.injEq, and_true]
    cases w; simp_all
  · regs


/-- after `read` returned `n` bytes: write them, back to the loop head -/
theorem afterRead64 {F : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {buf : BitVec 64} {n : Nat} {r : RunResult}
    (hpc : s.pc = 0x10018) (hx : s.getX 10 = BitVec.ofNat 64 n) (h8 : s.getX 8 = buf)
    (hn0 : 0 < n) (hn : n ≤ 64) (hlo : stackTop - stackSize ≤ buf.toNat) (hhi : buf.toNat + 64 ≤ stackTop)
    (hM : s.mem = M.read) (hc : CodeAt M.read base code64) (hreg : w.regions = regions code64.length)
    (h1 : w.isStream 1 = true)
    (k : ∀ s2 : State, s2.pc = 0x10004 → s2.getX 8 = buf → s2.mem = M.read →
      runIO F s2 { w with out := w.out ++ (List.range n).map fun i =>
        (M.read (BitVec.ofNat 64 (buf.toNat + i))).toNat.toUInt8 } c pos M = r) :
    runIO (F + 7) s w c pos M = r := by
  have hx' : s.getX 10#5 = BitVec.ofNat 64 n := hx
  have h8' : s.getX 8#5 = buf := h8
  have hnz : BitVec.ofNat 64 n ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  env_step
  · exact absurd hbr hnz
  env_step; env_step; env_step; env_step; env_step
  rw [runIO_write_stdout (a := buf) (k := n) hguard hecall ?_ ?_ ?_ ?_ (by omega) h1 ?_ hM]
  rotate_left
  · regs
  · regs
  · regs
  · simp
  · rw [hreg]
    apply inRegions_stack rfl _ hlo (by omega)
    rw [show code64.length = 64 from rfl]; simp only [stackTop, stackSize] at hlo ⊢; omega
  env_step
  refine k _ ?_ ?_ ?_
  · simp only [State.withPc_pc, hpc]; decide
  · repeat (first | rw [State.getX_withPc] | rw [State.getX_next] |
      rw [State.getX_setX_ne _ _ _ _ (by decide)])
    exact h8'
  · simpa using hM

theorem loop64 (L : Nat) : ∀ (F : Nat) (s : State) (w : World) (c : Choices) (pos : Nat) (M : Mem)
    (buf : BitVec 64), w.stdin.length ≤ L → s.pc = 0x10004 → s.getX 8 = buf →
    stackTop - stackSize ≤ buf.toNat → buf.toNat + 64 ≤ stackTop →
    s.mem = M.read → CodeAt M.read base code64 → w.regions = regions code64.length →
    w.isStream 0 = true → w.isStream 1 = true →
    runIO (F + 20 * L + 20) s w c pos M =
      .done { w with out := w.out ++ w.stdin, stdin := [] } (.exit 0) "exit" := by
  induction L with
  | zero =>
    intro F s w c pos M buf hL hpc hbuf hlo hhi hM hc hreg h0 h1
    rw [show F + 20 * 0 + 20 = (F + 11) + 9 by omega]
    exact eof64 _ s w c pos M (List.eq_nil_of_length_eq_zero (by omega)) hpc hM hc hreg h0
  | succ L ih =>
    intro F s w c pos M buf hL hpc hbuf hlo hhi hM hc hreg h0 h1
    by_cases he : w.stdin = []
    · rw [show F + 20 * (L + 1) + 20 = (F + 20 * L + 31) + 9 by omega]
      exact eof64 _ s w c pos M he hpc hM hc hreg h0
    have hbuf' : s.getX 8#5 = buf := hbuf
    have hlen : code64.length = 64 := rfl
    have hreg' : ∀ m ≤ 64, SysM.inRegions w.regions (·.w) buf.toNat m = true := by
      intro m hm; rw [hreg]
      apply inRegions_stack rfl _ hlo (by omega)
      rw [hlen]; simp only [stackTop, stackSize] at hlo ⊢; omega
    env_step; env_step; env_step; env_step; env_step
    rw [show F + 20 * (L + 1) + 16 = (F + 20 * L + 28) + 7 + 1 by omega]
    refine runIO_read_stdin (a := buf) (k := 64) hguard hecall ?_ ?_ ?_ ?_ (by decide) (by decide)
      h0 he (hreg' 64 (by decide)) (fun m hm _ => hreg' m (by omega)) ?_
    · regs
    · regs
    · regs
    · regs
    intro m s' hm0 hm1 hml hpc' hx hq hM'
    have hb := writeAll_readBack M buf.toNat (w.stdin.take m) (by simp; omega)
    simp only [List.length_take, Nat.min_eq_left hml] at hb
    rw [show F + 20 * L + 35 = (F + 20 * L + 28) + 7 by omega]
    apply afterRead64 (n := m) (buf := buf) ?_ hx ?_ hm0 (by omega) hlo hhi hM' ?_ (by exact hreg) (by exact h1)
    · intro s2 hpc2 h82 hM2
      rw [hb, show F + 20 * L + 28 = (F + 8) + 20 * L + 20 by omega]
      rw [ih (F + 8) s2 _ c (pos + 1) _ buf (by simp; omega) hpc2 h82 hlo hhi hM2 ?_ (by exact hreg)
        (by exact h0) (by exact h1)]
      · simp only [List.append_assoc, List.take_append_drop]
      · exact codeAt_buf hc (by decide) hlo (by simp; omega)
    · rw [hpc']; simp only [State.next_pc, State.setX_pc, hpc]; decide
    · rw [hq 8 (by decide)]
      repeat (first | rw [State.getX_withPc] | rw [State.getX_next] |
        rw [State.getX_setX_ne _ _ _ _ (by decide)])
      exact hbuf'
    · exact codeAt_buf hc (by decide) hlo (by simp; omega)

/-- from the entry: `s0 := sp - 64`, then the loop -/
theorem start64 (sp : BitVec 64) (m : BitVec 64 → BitVec 8) (w : World) (c : Choices) (pos : Nat)
    (M : Mem) (hlo : stackTop - 2 ^ 22 ≤ sp.toNat) (hhi : sp.toNat ≤ stackTop)
    (hreg : w.regions = regions code64.length) (h0 : w.isStream 0 = true)
    (h1 : w.isStream 1 = true)
    (hM : ((State.init 0x10000 (loadCode base code64 m)).setX 2 sp).mem = M.read) :
    runIO (20 * w.stdin.length + 30) ((State.init 0x10000 (loadCode base code64 m)).setX 2 sp) w c
      pos M = .done { w with out := w.out ++ w.stdin, stdin := [] } (.exit 0) "exit" := by
  have hc : CodeAt M.read base code64 := by
    rw [← hM]; simp only [State.setX_mem, State.init_mem]; exact codeAt_loadCode (by decide)
  rw [show 20 * w.stdin.length + 30 = (9 + 20 * w.stdin.length + 20) + 1 by omega]
  env_step
  refine loop64 w.stdin.length 9 _ w c pos M _ (Nat.le_refl _) ?_ rfl ?_ ?_ hM hc hreg h0 h1
  · simp only [State.next_pc, State.setX_pc, State.init_pc]; decide
  all_goals
    rw [State.getX_next, show ∀ (t : State) (v : BitVec 64), (t.setX 8#5 v).getX 8 = v from
      fun t v => State.getX_setX_self t 8#5 v (by decide)]
    simp only [stackTop, stackSize] at hlo hhi ⊢
    bv_omega

/-! ## The runs and the obligation -/

theorem run1 (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    runImage (image code1) wi c (20 * wi.stdin.length + 30) =
      .done { initWorld (image code1) wi with out := wi.stdin, stdin := [] } (.exit 0) "exit" := by
  obtain ⟨sp, m, M, hlo, hhi, hM, e⟩ := runImage_eq code1 (by decide) wi hv c _
  rw [e]
  exact start1 sp m _ c _ M hlo hhi (initWorld_regions code1 wi) (initWorld_stdin _ wi)
    (initWorld_stdout _ wi) hM

theorem run64 (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    runImage (image code64) wi c (20 * wi.stdin.length + 30) =
      .done { initWorld (image code64) wi with out := wi.stdin, stdin := [] } (.exit 0) "exit" := by
  obtain ⟨sp, m, M, hlo, hhi, hM, e⟩ := runImage_eq code64 (by decide) wi hv c _
  rw [e]
  exact start64 sp m _ c _ M hlo hhi (initWorld_regions code64 wi) (initWorld_stdin _ wi)
    (initWorld_stdout _ wi) hM

/-- The buffered `cat` may replace the byte-at-a-time one. -/
theorem obligation : Obligation (image code1) (image code64) := by
  apply obligation_of_fixed
  intro wi hv _
  exact ⟨_, ⟨⟨fun _ => 0⟩, _, by rw [run1 wi hv]; rfl⟩, fun c => ⟨_, by rw [run64 wi hv c]; rfl⟩⟩

/-- and the other way round. -/
theorem obligation' : Obligation (image code64) (image code1) := by
  apply obligation_of_fixed
  intro wi hv _
  exact ⟨_, ⟨⟨fun _ => 0⟩, _, by rw [run64 wi hv]; rfl⟩, fun c => ⟨_, by rw [run1 wi hv c]; rfl⟩⟩

end RV64.User.Env.ExampleCat

