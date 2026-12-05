import RISCV.User.Env.Steps

/-!
# Memory in proofs about runs

* The program's code in memory (`CodeAt`): the instruction at an address of the code is the one the
  code holds, whatever else memory holds (`fetch_eq`).
* Writing a byte list into the memory table (`Mem.writeAll`, as `read` and stores do): the bytes
  read back (`writeList_read_in`, `writeAll_readBack`), memory elsewhere is unchanged
  (`writeList_read_out`), in particular the code (`codeAt_writeAll`).
* One instruction that accesses data memory: a load leaves the memory table alone
  (`runIO_ok_noWrite`), a store writes its bytes into it (`runIO_ok_store`, `storeBytes`).
-/

open RV64.User RV64.User.Env

namespace RV64.User.Env

/-! ## The code -/

@[simp] theorem State.init_pc (pc : BitVec 64) (m : BitVec 64 → BitVec 8) :
    (State.init pc m).pc = pc := rfl
@[simp] theorem State.init_mem (pc : BitVec 64) (m : BitVec 64 → BitVec 8) :
    (State.init pc m).mem = m := rfl
@[simp] theorem State.init_getX (pc : BitVec 64) (m : BitVec 64 → BitVec 8) (r : BitVec 5) :
    (State.init pc m).getX r = 0 := by
  unfold State.init State.getX; split <;> simp

/-- `code` is in memory at `base` -/
def CodeAt (mem : BitVec 64 → BitVec 8) (base : BitVec 64) (code : List (BitVec 8)) : Prop :=
  ∀ k (h : k < code.length), mem (base + BitVec.ofNat 64 k) = code[k]

theorem loadCode_at {base : BitVec 64} {code : List (BitVec 8)} {m : BitVec 64 → BitVec 8} {k : Nat}
    (hk : k < code.length) (hl : code.length < 2 ^ 64) :
    loadCode base code m (base + BitVec.ofNat 64 k) = code[k] := by
  unfold loadCode
  have e : (base + BitVec.ofNat 64 k - base).toNat = k := by
    have : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [this]; simp; omega
  simp only [e, hk, dite_true]

theorem codeAt_loadCode {base : BitVec 64} {code : List (BitVec 8)} {m : BitVec 64 → BitVec 8}
    (hl : code.length < 2 ^ 64) : CodeAt (loadCode base code m) base code :=
  fun _ hk => loadCode_at hk hl

/-- The instruction at `base + off` is the one of `code`, whatever else memory holds. -/
theorem fetch_eq {s : State} {M : Mem} {base : BitVec 64} {code : List (BitVec 8)} {off : Nat}
    (hM : s.mem = M.read) (hc : CodeAt M.read base code) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ code.length) (hl : code.length < 2 ^ 64) :
    fetch s = fetch (State.init (base + BitVec.ofNat 64 off) (loadCode base code (fun _ => 0))) := by
  have at_ : ∀ j, j < 4 → s.mem (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
      loadCode base code (fun _ => 0) (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro j hj
    have e : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e, hM, hc _ (by omega), loadCode_at (by omega) hl]
  have a1 : s.mem (base + BitVec.ofNat 64 off + 1) = loadCode base code (fun _ => 0)
      (base + BitVec.ofNat 64 off + 1) := at_ 1 (by omega)
  have a2 : s.mem (base + BitVec.ofNat 64 off + 2) = loadCode base code (fun _ => 0)
      (base + BitVec.ofNat 64 off + 2) := at_ 2 (by omega)
  have a3 := at_ 3 (by omega)
  have a0 := at_ 0 (by omega)
  simp only [BitVec.add_zero] at a0
  have e3 : base + BitVec.ofNat 64 off + 2 + 1 = base + BitVec.ofNat 64 off + BitVec.ofNat 64 3 := by
    rw [BitVec.add_assoc]; rfl
  unfold fetch State.read16 State.read8
  simp only [State.init_pc, State.init_mem, hpc]
  rw [e3, a0, a1, a2, a3]

/-! ## Writing byte lists -/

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

/-! ## Loads and stores -/

/-- the bytes a store writes, from the lowest address up -/
def storeBytes (op : StOp) (v : BitVec 64) : ByteSeq :=
  (List.range (stSize op)).map fun k => (v.extractLsb' (8 * k) 8).toNat.toUInt8

/-- a byte of a store: decide the address comparisons, compare the extracted bits -/
local macro "bytes_tac" : tactic => `(tactic| first
  | (exfalso; simp [BitVec.add_assoc] at *; done)
  | (apply BitVec.eq_of_toNat_eq
     simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reducePow]
       <;> omega))

theorem storeValue_at (s : State) (op : StOp) (a v : BitVec 64) (k : Nat) (hk : k < stSize op) :
    (storeValue s op a v).mem (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  cases op <;> simp only [stSize] at hk <;>
    simp only [storeValue, State.write64, State.write32, State.write16, State.write8]
  · obtain rfl : k = 0 := by omega
    (repeat' split) <;> bytes_tac
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> (repeat' split) <;> bytes_tac
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> (repeat' split) <;> bytes_tac
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (repeat' split) <;> bytes_tac

/-- the byte at `a + k` after a store at `a`, with the address as `runIO` reads it -/
theorem storeValue_read (s : State) (op : StOp) (a v : BitVec 64) (k : Nat) (hk : k < stSize op) :
    (storeValue s op a v).mem (BitVec.ofNat 64 (a.toNat + k)) = v.extractLsb' (8 * k) 8 := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact storeValue_at s op a v k hk

/-- the first `n` bytes at `a` after a store at `a`, as `write` reads them -/
theorem storeValue_readAll (s : State) (op : StOp) (a v : BitVec 64) (n : Nat) (hn : n ≤ stSize op) :
    (List.range n).map (fun i => ((storeValue s op a v).mem (BitVec.ofNat 64 (a.toNat + i))).toNat.toUInt8) =
      (List.range n).map fun i => (v.extractLsb' (8 * i) 8).toNat.toUInt8 := by
  apply List.map_congr_left
  intro i hi
  rw [storeValue_read s op a v i (by simp at hi; omega)]

theorem writeList_append (M : Mem) (a : Nat) (xs ys : ByteSeq) :
    M.writeList a (xs ++ ys) = (M.writeList a xs).writeList (a + xs.length) ys := by
  induction xs generalizing M a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, Mem.writeList, ih, List.length_cons]
    congr 1; omega

theorem range_foldl_write (M : Mem) (a n : Nat) (f : Nat → UInt8) :
    (List.range n).foldl (fun M k => M.write (a + k) (f k)) M =
      M.writeList a ((List.range n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append, writeList_append]
    simp [Mem.writeList]

theorem record_noWrite {s s' : State} {M : Mem} {i : Instr} {len : BitVec 64}
    (hf : fetch s = some (i, len)) (hnw : ∀ acc ∈ dataAccesses s i, acc.write = false) :
    record s s' M = M := by
  unfold record; rw [hf]; dsimp only
  generalize dataAccesses s i = L at hnw
  induction L generalizing M with
  | nil => rfl
  | cons acc L ih =>
    rw [List.foldl_cons, if_neg (by simp [hnw acc (List.mem_cons_self ..)])]
    exact ih (fun a h => hnw a (List.mem_cons_of_mem _ h))

theorem record_store {s s' : State} {M : Mem} {op : StOp} {rs1 rs2 : BitVec 5} {imm : BitVec 12}
    {len : BitVec 64} (hf : fetch s = some (.store op rs1 rs2 imm, len)) (hs : step s = .ok s') :
    record s s' M =
      M.writeAll (s.getX rs1 + imm.signExtend 64).toNat (storeBytes op (s.getX rs2)) := by
  have e : s' = (storeValue s op (s.getX rs1 + imm.signExtend 64) (s.getX rs2)).next len := by
    rw [step_of_fetch hf] at hs; simp only [exec] at hs; injection hs with hs; exact hs.symm
  unfold record; rw [hf]
  simp only [dataAccesses, List.foldl_cons, List.foldl_nil, if_true]
  rw [range_foldl_write, writeAll_eq, storeBytes]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [e, State.next_mem, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, storeValue_at _ _ _ _ _ hk]

theorem storeValue_x_pc (s : State) (op : StOp) (a v : BitVec 64) :
    (storeValue s op a v).x = s.x ∧ (storeValue s op a v).pc = s.pc := by
  have h8 : ∀ (t : State) (b : BitVec 64) (u : BitVec 8), (t.write8 b u).x = t.x ∧ (t.write8 b u).pc = t.pc :=
    fun _ _ _ => ⟨rfl, rfl⟩
  have h16 : ∀ (t : State) (b : BitVec 64) (u : BitVec 16),
      (t.write16 b u).x = t.x ∧ (t.write16 b u).pc = t.pc := by
    intro t b u; unfold State.write16; rw [(h8 _ _ _).1, (h8 _ _ _).1, (h8 _ _ _).2, (h8 _ _ _).2]
    exact ⟨rfl, rfl⟩
  have h32 : ∀ (t : State) (b : BitVec 64) (u : BitVec 32),
      (t.write32 b u).x = t.x ∧ (t.write32 b u).pc = t.pc := by
    intro t b u; unfold State.write32; rw [(h16 _ _ _).1, (h16 _ _ _).1, (h16 _ _ _).2, (h16 _ _ _).2]
    exact ⟨rfl, rfl⟩
  cases op
  · exact h8 _ _ _
  · exact h16 _ _ _
  · exact h32 _ _ _
  · unfold storeValue State.write64
    rw [(h32 _ _ _).1, (h32 _ _ _).1, (h32 _ _ _).2, (h32 _ _ _).2]
    exact ⟨rfl, rfl⟩

/-! ### Equations for symbolic execution

`env_step` rewrites with these rather than unfolding the definitions, which would make Lean
generate (and check) their equation lemmas in every proof that uses it. -/

theorem ldSize_lb : ldSize .lb = 1 := rfl
theorem ldSize_lh : ldSize .lh = 2 := rfl
theorem ldSize_lw : ldSize .lw = 4 := rfl
theorem ldSize_ld : ldSize .ld = 8 := rfl
theorem ldSize_lbu : ldSize .lbu = 1 := rfl
theorem ldSize_lhu : ldSize .lhu = 2 := rfl
theorem ldSize_lwu : ldSize .lwu = 4 := rfl
theorem stSize_sb : stSize .sb = 1 := rfl
theorem stSize_sh : stSize .sh = 2 := rfl
theorem stSize_sw : stSize .sw = 4 := rfl
theorem stSize_sd : stSize .sd = 8 := rfl
theorem widthSize_w : widthSize .w = 4 := rfl
theorem widthSize_d : widthSize .d = 8 := rfl

theorem storeBytes_sb (v : BitVec 64) :
    storeBytes .sb v = [(v.extractLsb' 0 8).toNat.toUInt8] := rfl
theorem storeBytes_sh (v : BitVec 64) :
    storeBytes .sh v = [(v.extractLsb' 0 8).toNat.toUInt8, (v.extractLsb' 8 8).toNat.toUInt8] := rfl
theorem storeBytes_sw (v : BitVec 64) :
    storeBytes .sw v = [(v.extractLsb' 0 8).toNat.toUInt8, (v.extractLsb' 8 8).toNat.toUInt8,
      (v.extractLsb' 16 8).toNat.toUInt8, (v.extractLsb' 24 8).toNat.toUInt8] := rfl
theorem storeBytes_sd (v : BitVec 64) :
    storeBytes .sd v = [(v.extractLsb' 0 8).toNat.toUInt8, (v.extractLsb' 8 8).toNat.toUInt8,
      (v.extractLsb' 16 8).toNat.toUInt8, (v.extractLsb' 24 8).toNat.toUInt8,
      (v.extractLsb' 32 8).toNat.toUInt8, (v.extractLsb' 40 8).toNat.toUInt8,
      (v.extractLsb' 48 8).toNat.toUInt8, (v.extractLsb' 56 8).toNat.toUInt8] := rfl

section
variable (s : State) (a : BitVec 64)
theorem loadValue_lb : loadValue s .lb a = (s.read8 a).signExtend 64 := rfl
theorem loadValue_lh : loadValue s .lh a = (s.read16 a).signExtend 64 := rfl
theorem loadValue_lw : loadValue s .lw a = (s.read32 a).signExtend 64 := rfl
theorem loadValue_ld : loadValue s .ld a = s.read64 a := rfl
theorem loadValue_lbu : loadValue s .lbu a = (s.read8 a).setWidth 64 := rfl
theorem loadValue_lhu : loadValue s .lhu a = (s.read16 a).setWidth 64 := rfl
theorem loadValue_lwu : loadValue s .lwu a = (s.read32 a).setWidth 64 := rfl
theorem read8_eq : s.read8 a = s.mem a := rfl
theorem read16_eq : s.read16 a = s.read8 (a + 1) ++ s.read8 a := rfl
theorem read32_eq : s.read32 a = s.read16 (a + 2) ++ s.read16 a := rfl
theorem read64_eq : s.read64 a = s.read32 (a + 4) ++ s.read32 a := rfl
end

@[simp] theorem storeValue_getX (s : State) (op : StOp) (a v : BitVec 64) (r : BitVec 5) :
    (storeValue s op a v).getX r = s.getX r := by
  unfold State.getX; rw [(storeValue_x_pc s op a v).1]

@[simp] theorem storeValue_pc (s : State) (op : StOp) (a v : BitVec 64) :
    (storeValue s op a v).pc = s.pc := (storeValue_x_pc s op a v).2

/-- `code` stays in memory when the bytes written lie above it. -/
theorem codeAt_writeAll_above {M : Mem} {base : BitVec 64} {code : List (BitVec 8)} {a : Nat}
    {bs : ByteSeq} (hc : CodeAt M.read base code) (h1 : base.toNat + code.length ≤ a)
    (h2 : a + bs.length ≤ 2 ^ 64) : CodeAt (M.writeAll a bs).read base code := by
  apply codeAt_writeAll hc
  intro k hk i hi e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have hb := base.isLt
  by_cases hkb : k < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hkb] at this
    by_cases hw : base.toNat + k < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw] at this; omega
    · omega
  · omega

/-- An instruction whose data accesses only read: the memory table stays as it is. -/
theorem runIO_ok_noWrite {n : Nat} {s s' : State} {w : World} {c : Choices} {pos : Nat}
    {M : Mem} {i : Instr} {len : BitVec 64}
    (hw : wild w.regions s = none) (hs : step s = .ok s') (hM : s.mem = M.read)
    (hf : fetch s = some (i, len)) (hnw : ∀ acc ∈ dataAccesses s i, acc.write = false) :
    runIO (n + 1) s w c pos M = runIO n s' w c pos M ∧ s'.mem = M.read := by
  have e := record_noWrite (s' := s') (M := M) hf hnw
  refine ⟨?_, ?_⟩
  · rw [runIO_ok hw hs hM, e]
  · rw [← record_read hs hM, e]

/-- A store: its bytes go into the memory table. -/
theorem runIO_ok_store {n : Nat} {s s' : State} {w : World} {c : Choices} {pos : Nat}
    {M : Mem} {op : StOp} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {len : BitVec 64}
    (hw : wild w.regions s = none) (hs : step s = .ok s') (hM : s.mem = M.read)
    (hf : fetch s = some (.store op rs1 rs2 imm, len)) :
    runIO (n + 1) s w c pos M =
        runIO n s' w c pos (M.writeAll (s.getX rs1 + imm.signExtend 64).toNat (storeBytes op (s.getX rs2))) ∧
      s'.mem = (M.writeAll (s.getX rs1 + imm.signExtend 64).toNat (storeBytes op (s.getX rs2))).read := by
  have e := record_store (M := M) hf hs
  refine ⟨?_, ?_⟩
  · rw [runIO_ok hw hs hM, e]
  · rw [← record_read hs hM, e]

end RV64.User.Env
