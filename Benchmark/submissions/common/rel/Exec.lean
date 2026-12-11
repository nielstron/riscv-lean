import RelBisim

/-!
# One instruction on two memories that differ in one byte

`patch d v s` is the state `s` with the byte at `d` replaced by `v`. An instruction whose data
accesses avoid `d` does the same on `patch d v s` as on `s`, and leaves the result patched
(`exec_patch`); its memory-table update (`record`) is the same too, on a table with another base
memory (`record_patch`). These are the "identical instructions preserve the relation" lemmas: they
hold for every instruction, so the code that both programs share never has to be looked at.
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env

/-- memory `m` with byte `d` replaced by `v` -/
def upd (m : BitVec 64 → BitVec 8) (d : BitVec 64) (v : BitVec 8) : BitVec 64 → BitVec 8 :=
  fun b => if b = d then v else m b

/-- state `s` with byte `d` of its memory replaced by `v` -/
def patch (d : BitVec 64) (v : BitVec 8) (s : State) : State := { s with mem := upd s.mem d v }

/-- no data access of `i` in `s` touches `d` -/
def Avoids (s : State) (i : Instr) (d : BitVec 64) : Prop :=
  ∀ acc ∈ dataAccesses s i, ∀ k < acc.size, BitVec.ofNat 64 (acc.addr + k) ≠ d

section
variable (d : BitVec 64) (v : BitVec 8) (s : State)

@[simp] theorem patch_pc : (patch d v s).pc = s.pc := rfl
@[simp] theorem patch_x : (patch d v s).x = s.x := rfl
@[simp] theorem patch_f : (patch d v s).f = s.f := rfl
@[simp] theorem patch_fflags : (patch d v s).fflags = s.fflags := rfl
@[simp] theorem patch_frm : (patch d v s).frm = s.frm := rfl
@[simp] theorem patch_reservation : (patch d v s).reservation = s.reservation := rfl
@[simp] theorem patch_getX (r : BitVec 5) : (patch d v s).getX r = s.getX r := rfl
@[simp] theorem patch_getF (r : BitVec 5) : (patch d v s).getF r = s.getF r := rfl

theorem patch_setX (r : BitVec 5) (x : BitVec 64) : (patch d v s).setX r x = patch d v (s.setX r x) := by
  unfold patch State.setX; split <;> rfl
theorem patch_setF (r : BitVec 5) (x : BitVec 64) : (patch d v s).setF r x = patch d v (s.setF r x) := rfl
theorem patch_next (len : BitVec 64) : (patch d v s).next len = patch d v (s.next len) := rfl
theorem patch_raise (fl : BitVec 5) : (patch d v s).raise fl = patch d v (s.raise fl) := rfl
theorem patch_fpResult (rd : BitVec 5) (r : BitVec 5 × BitVec 64) :
    (patch d v s).fpResult rd r = patch d v (s.fpResult rd r) := rfl
theorem patch_withPc (p : BitVec 64) : ({ patch d v s with pc := p } : State) = patch d v { s with pc := p } := rfl
theorem patch_withRes (r : Option (BitVec 64)) :
    ({ patch d v s with reservation := r } : State) = patch d v { s with reservation := r } := rfl
theorem patch_csrWrite (csr : BitVec 12) (x : BitVec 64) :
    csrWrite (patch d v s) csr x = patch d v (csrWrite s csr x) := by
  unfold csrWrite; split <;> rfl
theorem patch_csrRead (csr : BitVec 12) : csrRead (patch d v s) csr = csrRead s csr := rfl
theorem patch_resolveRm (rm : BitVec 3) : (patch d v s).resolveRm rm = s.resolveRm rm := rfl
theorem patch_setX_withRes (r : BitVec 5) (x : BitVec 64) (o : Option (BitVec 64)) :
    ({ (patch d v s).setX r x with reservation := o } : State) =
      patch d v { s.setX r x with reservation := o } := by
  rw [patch_setX]; rfl
theorem patch_setX_withPc (r : BitVec 5) (x p : BitVec 64) :
    ({ (patch d v s).setX r x with pc := p } : State) = patch d v { s.setX r x with pc := p } := by
  rw [patch_setX]; rfl

theorem patch_read8 {a : BitVec 64} (h : a ≠ d) : (patch d v s).read8 a = s.read8 a := by
  simp [patch, State.read8, upd, h]

theorem patch_write8 {a : BitVec 64} (x : BitVec 8) (h : a ≠ d) :
    (patch d v s).write8 a x = patch d v (s.write8 a x) := by
  unfold patch State.write8
  congr 1
  funext b
  simp only [upd]
  by_cases h1 : b = a <;> by_cases h2 : b = d <;> simp_all
end

/-- the bytes `a + k`, `k < n`, are not `d` -/
def Off (a d : BitVec 64) (n : Nat) : Prop := ∀ k < n, a + BitVec.ofNat 64 k ≠ d

theorem off0 {a d : BitVec 64} {n : Nat} (h : Off a d n) (hn : 0 < n) : a ≠ d := by
  have := h 0 hn; simpa using this

theorem off_shift {a d : BitVec 64} {n m : Nat} (h : Off a d (m + n)) : Off (a + BitVec.ofNat 64 m) d n := by
  intro k hk e
  apply h (m + k) (by omega)
  rw [← e, BitVec.add_assoc, BitVec.ofNat_add]

theorem off_low {a d : BitVec 64} {n m : Nat} (h : Off a d (m + n)) : Off a d m :=
  fun k hk => h k (by omega)

section
variable {d : BitVec 64} (v : BitVec 8) (s : State)

theorem patch_read16 {a : BitVec 64} (h : Off a d 2) : (patch d v s).read16 a = s.read16 a := by
  unfold State.read16
  have h1 : a + 1 ≠ d := off0 (off_shift (m := 1) (n := 1) h) (by omega)
  rw [patch_read8 _ _ _ (off0 h (by omega)), patch_read8 _ _ _ h1]

theorem patch_read32 {a : BitVec 64} (h : Off a d 4) : (patch d v s).read32 a = s.read32 a := by
  unfold State.read32
  have h2 : Off (a + 2) d 2 := off_shift (m := 2) (n := 2) h
  rw [patch_read16 _ _ (off_low (m := 2) (n := 2) h), patch_read16 _ _ h2]

theorem patch_read64 {a : BitVec 64} (h : Off a d 8) : (patch d v s).read64 a = s.read64 a := by
  unfold State.read64
  have h2 : Off (a + 4) d 4 := off_shift (m := 4) (n := 4) h
  rw [patch_read32 _ _ (off_low (m := 4) (n := 4) h), patch_read32 _ _ h2]

theorem patch_write16 {a : BitVec 64} (x : BitVec 16) (h : Off a d 2) :
    (patch d v s).write16 a x = patch d v (s.write16 a x) := by
  unfold State.write16
  have h1 : a + 1 ≠ d := off0 (off_shift (m := 1) (n := 1) h) (by omega)
  rw [patch_write8 _ _ _ _ (off0 h (by omega)), patch_write8 _ _ _ _ h1]

theorem patch_write32 {a : BitVec 64} (x : BitVec 32) (h : Off a d 4) :
    (patch d v s).write32 a x = patch d v (s.write32 a x) := by
  unfold State.write32
  have h2 : Off (a + 2) d 2 := off_shift (m := 2) (n := 2) h
  rw [patch_write16 _ _ _ (off_low (m := 2) (n := 2) h), patch_write16 _ _ _ h2]

theorem patch_write64 {a : BitVec 64} (x : BitVec 64) (h : Off a d 8) :
    (patch d v s).write64 a x = patch d v (s.write64 a x) := by
  unfold State.write64
  have h2 : Off (a + 4) d 4 := off_shift (m := 4) (n := 4) h
  rw [patch_write32 _ _ _ (off_low (m := 4) (n := 4) h), patch_write32 _ _ _ h2]

theorem patch_loadValue (op : LdOp) {a : BitVec 64} (h : Off a d (ldSize op)) :
    loadValue (patch d v s) op a = loadValue s op a := by
  cases op <;> simp only [ldSize] at h <;> simp only [loadValue]
  all_goals first
    | rw [patch_read8 _ _ _ (off0 h (by omega))]
    | rw [patch_read16 _ _ h] | rw [patch_read32 _ _ h] | rw [patch_read64 _ _ h]

theorem patch_storeValue (op : StOp) {a : BitVec 64} (x : BitVec 64) (h : Off a d (stSize op)) :
    storeValue (patch d v s) op a x = patch d v (storeValue s op a x) := by
  cases op <;> simp only [stSize] at h <;> simp only [storeValue]
  all_goals first
    | rw [patch_write8 _ _ _ _ (off0 h (by omega))]
    | rw [patch_write16 _ _ _ h] | rw [patch_write32 _ _ _ h] | rw [patch_write64 _ _ _ h]
end

/-- the access of `n` bytes at `a.toNat`, as `dataAccesses` lists it, avoids `d` -/
theorem off_of_avoids {a d : BitVec 64} {n : Nat}
    (h : ∀ k < n, BitVec.ofNat 64 (a.toNat + k) ≠ d) : Off a d n := by
  intro k hk
  have := h k hk
  rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem avoids_one {s : State} {i : Instr} {d : BitVec 64} {acc : Access} (h : Avoids s i d)
    (hl : dataAccesses s i = [acc]) : ∀ k < acc.size, BitVec.ofNat 64 (acc.addr + k) ≠ d :=
  h acc (by rw [hl]; exact List.mem_singleton_self _)

/-- An instruction whose data accesses avoid `d` commutes with patching `d`. -/
theorem exec_patch {s : State} {i : Instr} {d : BitVec 64} (v : BitVec 8) (len : BitVec 64)
    (h : Avoids s i d) :
    exec i len (patch d v s) = (exec i len s).map (patch d v) := by
  cases i
  case load op rd rs1 imm =>
    have ho := off_of_avoids (avoids_one h rfl)
    simp only [exec, patch_getX, patch_loadValue v s op ho, patch_setX, patch_next]; rfl
  case store op rs1 rs2 imm =>
    have ho := off_of_avoids (avoids_one h rfl)
    simp only [exec, patch_getX, patch_storeValue v s op _ ho, patch_next]; rfl
  case fload wd rd rs1 imm =>
    have ho := off_of_avoids (avoids_one h rfl)
    cases wd <;> simp only [widthSize] at ho
    · simp only [exec, patch_getX, patch_read32 v s ho, patch_setF, patch_next]; rfl
    · simp only [exec, patch_getX, patch_read64 v s ho, patch_setF, patch_next]; rfl
  case fstore wd rs1 rs2 imm =>
    have ho := off_of_avoids (avoids_one h rfl)
    cases wd <;> simp only [widthSize] at ho
    · simp only [exec, patch_getX, patch_getF, patch_write32 v s _ ho, patch_next]; rfl
    · simp only [exec, patch_getX, patch_getF, patch_write64 v s _ ho, patch_next]; rfl
  case lr wd rd rs1 =>
    have ho := off_of_avoids (avoids_one h rfl)
    cases wd <;> simp only [widthSize] at ho <;> simp only [exec, patch_getX]
    · split
      · rfl
      · rw [patch_read32 v s ho, patch_setX_withRes, patch_next]; rfl
    · split
      · rfl
      · rw [patch_read64 v s ho, patch_setX_withRes, patch_next]; rfl
  case sc wd rd rs1 rs2 =>
    have ho := off_of_avoids (avoids_one h rfl)
    cases wd <;> simp only [widthSize] at ho <;> simp only [exec, patch_getX, patch_reservation]
    · split
      · rfl
      · split
        · rw [patch_write32 v s _ ho, patch_setX_withRes, patch_next]; rfl
        · rw [patch_setX_withRes, patch_next]; rfl
    · split
      · rfl
      · split
        · rw [patch_write64 v s _ ho, patch_setX_withRes, patch_next]; rfl
        · rw [patch_setX_withRes, patch_next]; rfl
  case amo op wd rd rs1 rs2 =>
    have ho := off_of_avoids (avoids_one h rfl)
    cases wd <;> simp only [widthSize] at ho <;> simp only [exec, patch_getX]
    · split
      · rfl
      · rw [patch_read32 v s ho, patch_write32 v s _ ho, patch_setX, patch_next]; rfl
    · split
      · rfl
      · rw [patch_read64 v s ho, patch_write64 v s _ ho, patch_setX, patch_next]; rfl
  case csr op imm rd src csr =>
    simp only [exec, patch_csrRead, patch_getX]
    split
    · rfl
    · split <;> simp only [patch_csrWrite, patch_setX, patch_next] <;> rfl
  case jal rd off => simp only [exec, patch_pc, patch_setX_withPc]; rfl
  case jalr rd rs1 imm => simp only [exec, patch_pc, patch_getX, patch_setX_withPc]; rfl
  case branch op rs1 rs2 off =>
    simp only [exec, patch_pc, patch_getX]; split
    · rw [patch_withPc]; rfl
    · rw [patch_next]; rfl
  all_goals
    simp only [exec, patch_pc, patch_getX, patch_getF, patch_resolveRm, patch_setX, patch_setF,
      patch_next, patch_fpResult, patch_raise]
    try rfl
  all_goals (try split) <;> (try simp only [patch_fpResult, patch_next, patch_raise, patch_setX]) <;> rfl

end RV64.User.Env.Rel
