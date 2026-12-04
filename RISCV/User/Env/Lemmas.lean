import RISCV.User.Env.Run

/-!
# Basic facts about runs

* Fuel only bounds a run: a run that finishes with some fuel finishes the same way with more
  (`runIO_mono`), so two finished runs on the same choices agree (`runIO_done_unique`), and the
  observation of a run does not depend on the fuel that was enough for it (`observe_unique`).
* On an input Linux accepts, the initial stack lies within the top 4 MiB below `stackTop`
  (`initialStack_sp`), so it is clear of a program loaded lower.
-/

namespace RV64.User.Env

open RV64.User

theorem runIO_mono {n : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {r : RunResult} (h : runIO n s w c pos M = r) (hr : r ≠ .timeout) (k : Nat) :
    runIO (n + k) s w c pos M = r := by
  induction n generalizing s w pos M with
  | zero => simp [runIO] at h; exact absurd h.symm hr
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    unfold runIO at h ⊢
    split
    · simpa [*] using h
    · split
      · rename_i hs; simp only [hs] at h; exact ih h
      · rename_i hs; simp only [hs] at h
        split
        · rename_i hsys; simp only [hsys] at h; exact ih h
        · rename_i hsys; simp only [hsys] at h; exact h
      all_goals (rename_i hs; simp only [hs] at h; first | exact h | (split <;> simp_all))

theorem runIO_done_unique {n m : Nat} {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    {r r' : RunResult} (h : runIO n s w c pos M = r) (hr : r ≠ .timeout)
    (h' : runIO m s w c pos M = r') (hr' : r' ≠ .timeout) : r = r' := by
  have a := runIO_mono h hr m
  have b := runIO_mono h' hr' n
  rw [Nat.add_comm] at b
  rw [← a, ← b]

/-- Two finished runs of a program on the same input and choices are seen the same. -/
theorem observe_unique {P : Image} {wi : WorldInput} {c : Choices} {n m : Nat} {o o' : Observation}
    (h : Observe (runImage P wi c n) = some o) (h' : Observe (runImage P wi c m) = some o') :
    o = o' := by
  have nt : ∀ k o, Observe (runImage P wi c k) = some o → runImage P wi c k ≠ .timeout := by
    intro k o h e; rw [e] at h; simp [Observe] at h
  have := runIO_done_unique (r := runImage P wi c n) (r' := runImage P wi c m) rfl (nt n o h) rfl
    (nt m o' h')
  rw [this] at h; rw [h] at h'; exact Option.some.inj h'

/-! ## The initial stack -/

theorem foldl_len_acc (l : List ByteSeq) (a : Nat) :
    l.foldl (fun acc s => acc + s.length) a = a + (l.map (·.length)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [List.foldl_cons, ih]; omega

theorem foldl_ptrs_len (l : List ByteSeq) (xs : List Nat) (a : Nat) :
    (l.foldl (fun (x : List Nat × Nat) s => (x.1 ++ [x.2], x.2 + s.length)) (xs, a)).1.length =
      xs.length + l.length := by
  induction l generalizing xs a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons]; simp; omega

theorem initialStack_sp (img : Image) (wi : WorldInput) (c : Choices) (hv : wi.Valid) :
    stackTop - 2 ^ 22 ≤ (initialStack img wi c).1 ∧ (initialStack img wi c).1 ≤ stackTop := by
  obtain ⟨_, hptr, hsum⟩ := hv
  have hl : Nat.max (Nat.min (LinuxAbi._STK_LIM / 4 * 3) (stackSize / 4)) LinuxAbi.ARG_MAX = 2097152 := by
    decide
  simp only [hl] at hptr hsum
  unfold initialStack
  simp only [foldl_len_acc, List.map_map, Nat.zero_add]
  have e : (wi.effectiveArgv.map ((·.length) ∘ fun x => x ++ [(0 : UInt8)])).sum =
      (wi.effectiveArgv.map (·.length + 1)).sum := by
    congr 1; apply List.map_congr_left; intro x _; simp
  rw [e]
  have hp := foldl_ptrs_len (wi.effectiveArgv.map (· ++ [0])) [] (2 ^ 38 - 16 - (wi.effectiveArgv.map (·.length + 1)).sum)
  simp only [List.length_nil, Nat.zero_add, List.length_map] at hp
  simp only [stackTop] at *
  simp only [List.length_append, List.length_cons, List.length_nil, hp]
  generalize (wi.effectiveArgv.map (·.length + 1)).sum = S at hsum ⊢
  generalize wi.effectiveArgv.length = A at hptr hsum ⊢
  simp only [List.length_cons, List.length_nil, List.length_flatMap]
  split <;> simp <;> omega

end RV64.User.Env
