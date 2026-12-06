import RISCV.User.Env.SymExec.Image

/-!
# The initial stack in the executor's terms

Lemmas for `entry_rel` (`EntryRel.lean`): the words of `initialStack` as `le64` bytes, writes that
agree with a memory leave it unchanged (`evalMem_agree`), and the value of a term written with
integer coefficients (`tm_eval`).
-/

namespace RV64.User.Env.SymExec

open RV64.User LinuxAbi

/-! ## `initialStack`, piece by piece -/

namespace Init
def strs (wi : WorldInput) : List ByteSeq := wi.effectiveArgv.map (· ++ [0])
def S (wi : WorldInput) : Nat := (strs wi).foldl (· + ·.length) 0
def strBase (wi : WorldInput) : Nat := stackTop - 16 - S wi
def argvPtrs (wi : WorldInput) : List Nat :=
  ((strs wi).foldl (fun (acc, a) s => (acc ++ [a], a + s.length)) ([], strBase wi)).1
def rndAddr (wi : WorldInput) : Nat := (strBase wi - 16) / 16 * 16
def auxv (img : Image) (wi : WorldInput) : List (Nat × Nat) :=
  (if img.phnum = 0 then [] else [(AT_PHDR, img.phdr), (AT_PHENT, img.phent), (AT_PHNUM, img.phnum)]) ++
  [(AT_PAGESZ, pageSize), (AT_ENTRY, img.entry),
    (AT_UID, wi.cfg.uid), (AT_EUID, wi.cfg.uid), (AT_GID, wi.cfg.gid), (AT_EGID, wi.cfg.gid),
    (AT_SECURE, 0), (AT_RANDOM, rndAddr wi), (AT_HWCAP, hwcap), (AT_NULL, 0)]
def words (img : Image) (wi : WorldInput) : List Nat :=
  [wi.effectiveArgv.length] ++ argvPtrs wi ++ [0] ++ [0] ++ (auxv img wi).flatMap fun (k, v) => [k, v]
def sp (img : Image) (wi : WorldInput) : Nat := (rndAddr wi - 8 * (words img wi).length) / 16 * 16

theorem sp_eq (img : Image) (wi : WorldInput) (c : Choices) : (initialStack img wi c).1 = sp img wi := rfl

theorem bytes_eq (img : Image) (wi : WorldInput) (c : Choices) :
    ∃ rest, (initialStack img wi c).2 = (words img wi).flatMap le64 ++ rest := by
  unfold initialStack
  simp only [words, argvPtrs, strs, strBase, S, auxv, rndAddr, List.append_assoc]
  exact ⟨_, rfl⟩
end Init

theorem le64_length (v : Nat) : (le64 v).length = 8 := by simp [le64]

theorem flatMap_le64_get : ∀ (l : List Nat) (i k : Nat), i < l.length → k < 8 →
    (l.flatMap le64)[8 * i + k]? = some ((l.getD i 0 / 2 ^ (8 * k) % 256).toUInt8)
  | [], i, k, h, _ => by simp at h
  | v :: vs, 0, k, _, hk => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    rw [List.getElem?_append_left (by simp [le64_length]; omega)]
    simp [le64, hk]
  | v :: vs, i + 1, k, h, hk => by
    simp only [List.flatMap_cons, List.getD_cons_succ]
    rw [List.getElem?_append_right (by simp [le64_length]; omega)]
    simp only [le64_length]
    rw [show 8 * (i + 1) + k - 8 = 8 * i + k by omega]
    exact flatMap_le64_get vs i k (by simp at h; omega) hk

/-! ## Writes that agree with the memory -/

def Agrees (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (w : Wr) : Prop :=
  w.blk = none ∧ ∀ k < w.n, m (w.addr.eval Γ + BitVec.ofNat 64 k) = (w.val.eval Γ).extractLsb' (8 * k) 8

theorem evalMem_agree (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) :
    ∀ ws : List Wr, (∀ w ∈ ws, Agrees Γ m w) → evalMem Γ m ws = m
  | [], _ => rfl
  | w :: ws, h => by
    funext b
    have ih := evalMem_agree Γ m ws (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))
    have ⟨hk, hw⟩ := h w (List.mem_cons_self ..)
    simp only [evalMem, ih, Wr.layer, hk]
    split
    · rename_i hb
      have := hw _ hb
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show w.addr.eval Γ + (b - w.addr.eval Γ) = b by grind] at this
      exact this.symm
    · rfl

theorem extract_ofNat (v k : Nat) (hk : k < 8) :
    (BitVec.ofNat 64 v).extractLsb' (8 * k) 8 = ((v / 2 ^ (8 * k) % 256).toUInt8).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, UInt8.toNat_toBitVec, Nat.toUInt8,
    Nat.shiftRight_eq_div_pow]
  have h0 : (UInt8.ofNat (v / 2 ^ (8 * k) % 256)).toNat = v / 2 ^ (8 * k) % 256 := by simp
  rw [h0]
  have h1 : 2 ^ 64 = 2 ^ (8 * k) * 2 ^ (64 - 8 * k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self]
  have h2 : 2 ^ (64 - 8 * k) = 2 ^ 8 * 2 ^ (64 - 8 * k - 8) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h2, Nat.mod_mul_right_mod]

/-! ## Terms with integer coefficients -/

theorem tm_eval (Γ : Ref → BitVec 64) (k : Int) (ts : List (Ref × Int)) :
    (tm k ts).eval Γ = BitVec.ofInt 64 (k + (ts.map fun p => p.2 * ((Γ p.1).toNat : Int)).sum) := by
  simp only [tm, Term.eval]
  induction ts generalizing k with
  | nil => simp [evalTs]
  | cons p ts ih =>
    obtain ⟨r, c⟩ := p
    simp only [List.map_cons, evalTs, List.sum_cons]
    have e1 : BitVec.ofInt 64 k + BitVec.ofInt 64 c * Γ r = BitVec.ofInt 64 (k + c * ((Γ r).toNat : Int)) := by
      rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← BitVec.add_assoc, e1, ih, Int.add_assoc]


/-! ## Where things are -/

namespace Init

theorem S_eq (wi : WorldInput) : S wi = (wi.effectiveArgv.map (·.length + 1)).sum := by
  simp only [S, strs, foldl_len_acc, List.map_map, Nat.zero_add]
  congr 1; apply List.map_congr_left; intro x _; simp

theorem argvPtrs_length (wi : WorldInput) : (argvPtrs wi).length = wi.effectiveArgv.length := by
  have := foldl_ptrs_len (strs wi) [] (strBase wi)
  simp only [List.length_nil, Nat.zero_add, strs, List.length_map] at this
  exact this

theorem auxv_length (img : Image) (wi : WorldInput) :
    (auxv img wi).length = if img.phnum = 0 then 10 else 13 := by
  unfold auxv; split <;> simp

theorem words_length (img : Image) (wi : WorldInput) :
    (words img wi).length = 3 + wi.effectiveArgv.length + 2 * (auxv img wi).length := by
  simp only [words, List.length_append, List.length_cons, List.length_nil, argvPtrs_length,
    List.length_flatMap]
  have : ∀ l : List (Nat × Nat), (l.map fun _ => 0 + 1 + 1).sum = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  rw [this]; omega

theorem argc_pos (wi : WorldInput) : 1 ≤ wi.effectiveArgv.length := by
  unfold WorldInput.effectiveArgv; split <;> rename_i h
  · simp
  · cases e : wi.argv with
    | nil => exact absurd e h
    | cons _ _ => simp

theorem S_ge (wi : WorldInput) : wi.effectiveArgv.length ≤ S wi := by
  rw [S_eq]
  generalize wi.effectiveArgv = l
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- the bounds `WorldInput.Valid` gives -/
theorem valid_bounds {wi : WorldInput} (hv : wi.Valid) :
    S wi + 8 * wi.effectiveArgv.length ≤ 2 ^ 21 ∧ 8 * wi.effectiveArgv.length < 2 ^ 21 := by
  obtain ⟨_, hptr, hsum⟩ := hv
  have hl : Nat.max (Nat.min (LinuxAbi._STK_LIM / 4 * 3) (stackSize / 4)) LinuxAbi.ARG_MAX = 2097152 := by
    decide
  simp only [hl] at hptr hsum
  rw [S_eq]
  constructor <;> omega

/-- the padding that aligns the random bytes -/
def rPad (wi : WorldInput) : Nat := (strBase wi - 16) % 16
/-- the padding that aligns the stack pointer -/
def pPad (img : Image) (wi : WorldInput) : Nat := (rndAddr wi - 8 * (words img wi).length) % 16

theorem layout {img : Image} {wi : WorldInput} (hv : wi.Valid) :
    rndAddr wi = stackTop - 32 - S wi - rPad wi ∧
    sp img wi + 8 * (words img wi).length + pPad img wi = rndAddr wi ∧
    (sp img wi : Int) + 8 * wi.effectiveArgv.length =
      stackTop - 56 - 16 * (auxv img wi).length - S wi - rPad wi - pPad img wi ∧
    sp img wi % 16 = 0 ∧ rPad wi ≤ 15 ∧ pPad img wi ≤ 8 ∧
    stackTop - 2 ^ 22 ≤ sp img wi := by
  have ⟨hS, hA⟩ := valid_bounds hv
  have hA1 := argc_pos wi
  have hW := words_length img wi
  have hn : (auxv img wi).length ≤ 13 := by rw [auxv_length]; split <;> omega
  unfold sp pPad rPad rndAddr strBase
  rw [hW]
  generalize S wi = s at *
  generalize (auxv img wi).length = n at *
  generalize wi.effectiveArgv.length = a at *
  simp only [stackTop]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

end Init

end RV64.User.Env.SymExec
