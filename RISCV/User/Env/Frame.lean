import RISCV.User.Env.Run

/-!
# The memory representation of `runIO` is faithful

`runIO` does not keep the memory function that `step` returns: it copies the bytes the instruction
may have written (its write accesses, `dataAccesses`) into the table `Mem` and continues with
`Mem.read`. This is the same memory because an instruction changes memory nowhere else
(`exec_mem_frame`), so `record` gives back exactly `step`'s memory (`record_read`). The table
starts empty over the initial memory (`Mem.read_empty`), and system calls write through it
(`SysM.writeBytes`), so `s.mem = M.read` holds throughout a run.
-/

namespace RV64.User.Env

open RV64.User

/-! ## Updates that leave memory alone -/

section
variable (s : State)

@[simp] theorem State.setX_mem (r : BitVec 5) (v : BitVec 64) : (s.setX r v).mem = s.mem := by
  unfold State.setX; split <;> rfl
@[simp] theorem State.setF_mem (r : BitVec 5) (v : BitVec 64) : (s.setF r v).mem = s.mem := rfl
@[simp] theorem State.raise_mem (fl : BitVec 5) : (s.raise fl).mem = s.mem := rfl
@[simp] theorem State.next_mem (len : BitVec 64) : (s.next len).mem = s.mem := rfl
@[simp] theorem State.fpResult_mem (rd : BitVec 5) (r : BitVec 5 × BitVec 64) :
    (s.fpResult rd r).mem = s.mem := by
  unfold State.fpResult; simp
@[simp] theorem csrWrite_mem (csr : BitVec 12) (v : BitVec 64) : (csrWrite s csr v).mem = s.mem := by
  unfold csrWrite; split <;> rfl

/-! ## Writes -/

theorem State.write8_mem (a : BitVec 64) (v : BitVec 8) (b : BitVec 64) :
    (s.write8 a v).mem b = if b = a then v else s.mem b := rfl

/-- a write of `n` bytes at `a` leaves `b` alone if `b` is not one of them -/
def Untouched (a : BitVec 64) (n : Nat) (b : BitVec 64) : Prop := ∀ k < n, a + BitVec.ofNat 64 k ≠ b

theorem State.write8_frame {a b : BitVec 64} (v : BitVec 8) (h : Untouched a 1 b) :
    (s.write8 a v).mem b = s.mem b := by
  have := h 0 (by omega); simp at this
  simp [State.write8_mem, Ne.symm this]

theorem Untouched.low {a b : BitVec 64} {m n : Nat} (h : Untouched a (m + n) b) : Untouched a m b :=
  fun k hk => h k (by omega)

theorem Untouched.high {a b : BitVec 64} {m n : Nat} (h : Untouched a (m + n) b) :
    Untouched (a + BitVec.ofNat 64 m) n b := by
  intro k hk e
  apply h (m + k) (by omega)
  rw [← e, BitVec.add_assoc, BitVec.ofNat_add]

theorem State.write16_frame {a b : BitVec 64} (v : BitVec 16) (h : Untouched a 2 b) :
    (s.write16 a v).mem b = s.mem b := by
  unfold State.write16
  have hi : Untouched (a + 1) 1 b := Untouched.high (m := 1) (n := 1) h
  rw [State.write8_frame _ _ hi, State.write8_frame _ _ (Untouched.low (m := 1) (n := 1) h)]

theorem State.write32_frame {a b : BitVec 64} (v : BitVec 32) (h : Untouched a 4 b) :
    (s.write32 a v).mem b = s.mem b := by
  unfold State.write32
  have hi : Untouched (a + 2) 2 b := Untouched.high (m := 2) (n := 2) h
  rw [State.write16_frame _ _ hi, State.write16_frame _ _ (Untouched.low (m := 2) (n := 2) h)]

theorem State.write64_frame {a b : BitVec 64} (v : BitVec 64) (h : Untouched a 8 b) :
    (s.write64 a v).mem b = s.mem b := by
  unfold State.write64
  have hi : Untouched (a + 4) 4 b := Untouched.high (m := 4) (n := 4) h
  rw [State.write32_frame _ _ hi, State.write32_frame _ _ (Untouched.low (m := 4) (n := 4) h)]

end

/-! ## The frame of one instruction -/

/-- `b` is not written by any write access of `i` in `s` -/
def NotWritten (s : State) (i : Instr) (b : BitVec 64) : Prop :=
  ∀ acc ∈ dataAccesses s i, acc.write = true → Untouched (BitVec.ofNat 64 acc.addr) acc.size b

theorem exec_mem_frame {i : Instr} {len : BitVec 64} {s s' : State} (h : exec i len s = .ok s')
    {b : BitVec 64} (hb : NotWritten s i b) : s'.mem b = s.mem b := by
  cases i <;> simp only [exec] at h <;> (repeat' split at h) <;>
    first
    | (cases h; done)
    | (injection h with h; subst h; simp; done)
    | skip
  -- the instructions that write: store, fstore, sc (when it succeeds), amo
  all_goals
    have hu := hb _ (List.mem_singleton_self _) rfl
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, widthSize] at hu
    injection h with h; subst h
  case store op _ _ _ =>
    cases op <;> simp only [stSize] at hu <;> simp only [State.next_mem, storeValue] <;>
      first | exact State.write8_frame _ _ hu | exact State.write16_frame _ _ hu
            | exact State.write32_frame _ _ hu | exact State.write64_frame _ _ hu
  all_goals
    simp only [State.next_mem, State.setX_mem]
    first | exact State.write32_frame _ _ hu | exact State.write64_frame _ _ hu

/-! ## `record` -/

/-- the table starts empty: it reads as the initial memory (as in `runImage`) -/
theorem Mem.read_empty (base : BitVec 64 → BitVec 8) (r : List (Nat × Nat)) :
    ({ base, baseRanges := r } : Mem).read = base := by
  funext a; simp [Mem.read]

theorem Mem.read_write (M : Mem) (a : Nat) (v : UInt8) (b : BitVec 64) :
    (M.write a v).read b = if BitVec.ofNat 64 a = b then v.toBitVec else M.read b := by
  have e : (compare (a % 2 ^ 64) b.toNat = .eq) ↔ BitVec.ofNat 64 a = b := by
    rw [Nat.compare_eq_eq]
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq; simp [h]
    · intro h; subst h; simp
  unfold Mem.write Mem.read
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  by_cases h : BitVec.ofNat 64 a = b
  · simp [e.mpr h, h]
  · have : compare (a % 2 ^ 64) b.toNat ≠ .eq := fun x => h (e.mp x)
    simp [this, h]

theorem toUInt8_toBitVec (x : BitVec 8) : x.toNat.toUInt8.toBitVec = x := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.toUInt8]

/-- copying `g` at `addr + k` for `k ∈ ks` -/
theorem copy_read (g : BitVec 64 → BitVec 8) (addr : Nat) (b : BitVec 64) :
    ∀ (ks : List Nat) (M : Mem),
      (ks.foldl (fun M k => M.write (addr + k) (g (BitVec.ofNat 64 (addr + k))).toNat.toUInt8) M).read b =
        if ∃ k ∈ ks, BitVec.ofNat 64 (addr + k) = b then g b else M.read b
  | [], M => by simp
  | k :: ks, M => by
    rw [List.foldl_cons, copy_read g addr b ks, Mem.read_write, toUInt8_toBitVec]
    by_cases h1 : ∃ k ∈ ks, BitVec.ofNat 64 (addr + k) = b
    · have : ∃ k' ∈ k :: ks, BitVec.ofNat 64 (addr + k') = b := by
        obtain ⟨k', hk, e⟩ := h1; exact ⟨k', List.mem_cons_of_mem _ hk, e⟩
      simp only [h1, this, if_true]
    · by_cases h2 : BitVec.ofNat 64 (addr + k) = b
      · subst h2
        have : ∃ k' ∈ k :: ks, BitVec.ofNat 64 (addr + k') = BitVec.ofNat 64 (addr + k) :=
          ⟨k, List.mem_cons_self .., rfl⟩
        simp only [h1, this, if_true, if_false]
      · have : ¬ ∃ k' ∈ k :: ks, BitVec.ofNat 64 (addr + k') = b := by
          rintro ⟨k', hk, e⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact h2 e
          · exact h1 ⟨k', hk, e⟩
        simp only [h1, h2, this, if_false]

/-- some write access of the list covers `b` -/
def Covered (L : List Access) (b : BitVec 64) : Prop :=
  ∃ acc ∈ L, acc.write = true ∧ ∃ k ∈ List.range acc.size, BitVec.ofNat 64 (acc.addr + k) = b

instance (L : List Access) (b : BitVec 64) : Decidable (Covered L b) := by
  unfold Covered; infer_instance

theorem copyAll_read (g : BitVec 64 → BitVec 8) (b : BitVec 64) :
    ∀ (L : List Access) (M : Mem),
      (L.foldl (fun M a =>
        if a.write then
          (List.range a.size).foldl (fun M k =>
            M.write (a.addr + k) (g (BitVec.ofNat 64 (a.addr + k))).toNat.toUInt8) M
        else M) M).read b =
        if Covered L b then g b else M.read b
  | [], M => by simp [Covered]
  | a :: L, M => by
    rw [List.foldl_cons, copyAll_read g b L]
    have step : (if a.write then (List.range a.size).foldl (fun M k =>
            M.write (a.addr + k) (g (BitVec.ofNat 64 (a.addr + k))).toNat.toUInt8) M
          else M).read b =
        if a.write = true ∧ ∃ k ∈ List.range a.size, BitVec.ofNat 64 (a.addr + k) = b then g b
        else M.read b := by
      by_cases hw : a.write = true
      · simp only [hw, if_true, true_and]; exact copy_read g a.addr b _ M
      · simp [hw]
    rw [step]
    by_cases h1 : Covered L b
    · have : Covered (a :: L) b := by
        obtain ⟨acc, hm, r⟩ := h1; exact ⟨acc, List.mem_cons_of_mem _ hm, r⟩
      simp only [h1, this, if_true]
    · by_cases h2 : a.write = true ∧ ∃ k ∈ List.range a.size, BitVec.ofNat 64 (a.addr + k) = b
      · have : Covered (a :: L) b := ⟨a, List.mem_cons_self .., h2⟩
        rw [if_neg h1, if_pos h2, if_pos this]
      · have : ¬ Covered (a :: L) b := by
          rintro ⟨acc, hm, r⟩
          rcases List.mem_cons.mp hm with rfl | hm
          · exact h2 r
          · exact h1 ⟨acc, hm, r⟩
        simp only [h1, h2, this, if_false]

theorem notWritten_of_not_covered {s : State} {i : Instr} {b : BitVec 64}
    (h : ¬ Covered (dataAccesses s i) b) : NotWritten s i b := by
  intro acc hm hw k hk e
  apply h
  refine ⟨acc, hm, hw, k, List.mem_range.mpr hk, ?_⟩
  rw [← e, BitVec.ofNat_add]

/-- `record` reproduces the memory of `step`: if `M` described the memory before the step, it
describes the memory after it. -/
theorem record_read {s s' : State} {M : Mem} (hs : step s = .ok s') (hM : s.mem = M.read) :
    (record s s' M).read = s'.mem := by
  funext b
  unfold step at hs
  unfold record
  split at hs
  · cases hs
  · rename_i i len hf
    simp only [hf]
    rw [copyAll_read]
    split
    · rfl
    · rename_i hc
      rw [← hM, exec_mem_frame hs (notWritten_of_not_covered hc)]

end RV64.User.Env
