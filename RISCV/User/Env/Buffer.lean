import RISCV.User.Env.Sym

/-!
# Buffers in memory

What a system call that fills a buffer (`read`) leaves in the memory table: the bytes read back
(`writeAll_readBack`), and memory elsewhere unchanged (`writeList_read_out`), in particular the
code (`codeAt_writeAll`).
-/

open RV64.User RV64.User.Env

namespace RV64.User.Env

/-- writing `bs` from `a` on, byte by byte -/
def Mem.writeList : Mem → Nat → ByteSeq → Mem
  | M, _, [] => M
  | M, a, b :: bs => Mem.writeList (M.write a b) (a + 1) bs

theorem writeAll_eq (M : Mem) (a : Nat) (bs : ByteSeq) : M.writeAll a bs = M.writeList a bs := by
  have : ∀ (bs : ByteSeq) (M : Mem) (n : Nat),
      (bs.zipIdx n).foldl (fun M (x : UInt8 × Nat) => M.write (a + x.2) x.1) M =
        M.writeList (a + n) bs := by
    intro bs; induction bs with
    | nil => intro M n; rfl
    | cons b bs ih =>
      intro M n
      simp only [List.zipIdx_cons, List.foldl_cons, Mem.writeList]
      rw [ih]; congr 1
  have h := this bs M 0
  simp only [Nat.add_zero] at h
  exact h

theorem writeList_read_out (bs : ByteSeq) : ∀ (M : Mem) (a : Nat) (b : BitVec 64),
    (∀ i < bs.length, BitVec.ofNat 64 (a + i) ≠ b) → (M.writeList a bs).read b = M.read b := by
  induction bs with
  | nil => intro M a b _; rfl
  | cons x bs ih =>
    intro M a b h
    simp only [Mem.writeList]
    rw [ih _ _ _ (fun i hi => by have := h (i + 1) (by simp; omega); rwa [Nat.add_assoc, Nat.add_comm 1 i]),
      Mem.read_write, if_neg (by simpa using h 0 (by simp))]

theorem writeList_read_in (bs : ByteSeq) (hl : bs.length ≤ 2 ^ 64) : ∀ (M : Mem) (a i : Nat)
    (hi : i < bs.length), (M.writeList a bs).read (BitVec.ofNat 64 (a + i)) = bs[i].toBitVec := by
  induction bs with
  | nil => intro M a i hi; simp at hi
  | cons x bs ih =>
    intro M a i hi
    simp only [Mem.writeList]
    cases i with
    | zero =>
      rw [writeList_read_out]
      · simp [Mem.read_write]
      · intro j hj e
        have := congrArg BitVec.toNat e
        simp at this hl
        omega
    | succ i =>
      rw [show a + (i + 1) = a + 1 + i by omega, ih (by simp at hl; omega)]
      · rfl

/-- the bytes written, read back -/
theorem writeAll_readBack (M : Mem) (a : Nat) (bs : ByteSeq) (hl : bs.length ≤ 2 ^ 64) :
    (List.range bs.length).map (fun i => ((M.writeAll a bs).read (BitVec.ofNat 64 (a + i))).toNat.toUInt8)
      = bs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, writeAll_eq]
  rw [writeList_read_in bs hl M a i h2]
  simp

/-- Writing outside the code keeps it. -/
theorem codeAt_writeAll {M : Mem} {base : BitVec 64} {code : List (BitVec 8)} {a : Nat}
    {bs : ByteSeq} (hc : CodeAt M.read base code)
    (h : ∀ k < code.length, ∀ i < bs.length, BitVec.ofNat 64 (a + i) ≠ base + BitVec.ofNat 64 k) :
    CodeAt (M.writeAll a bs).read base code := by
  intro k hk
  rw [writeAll_eq, writeList_read_out bs M a _ (fun i hi => h k hk i hi)]
  exact hc k hk

end RV64.User.Env
