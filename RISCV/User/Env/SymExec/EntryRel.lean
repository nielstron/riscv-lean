import RISCV.User.Env.SymExec.Stack
import RISCV.User.Env.SymExec.StepOk

/-!
# The entry state is related to the symbolic entry state

`entry_rel`: for an executable whose layout `L` passes `SegsOk` and every valid input, the
machine's entry state (`entryState`) is `entrySState L` in the environment `entryEnv`, which gives
the variables of `Entry.lean` their values.
-/

namespace RV64.User.Env.SymExec

open RV64.User LinuxAbi

/-- the values of the variables of `entrySState` -/
def entryEnv (img : Image) (wi : WorldInput) (c : Choices) : Env :=
  { var := fun i => BitVec.ofNat 64
      ([Init.S wi, wi.effectiveArgv.length, Init.rPad wi, Init.pPad img wi, wi.cfg.uid, wi.cfg.gid].getD i 0),
    mem := (entryState img wi c).mem }

namespace Init

theorem foldl_ptrs_prefix (l : List ByteSeq) :
    ∀ (xs : List Nat) (b : Nat), ∃ ys,
      (l.foldl (fun (x : List Nat × Nat) s => (x.1 ++ [x.2], x.2 + s.length)) (xs, b)).1 = xs ++ ys := by
  induction l with
  | nil => intro xs b; exact ⟨[], by simp⟩
  | cons s l ih =>
    intro xs b
    obtain ⟨ys, h⟩ := ih (xs ++ [b]) (b + s.length)
    exact ⟨[b] ++ ys, by simp [List.foldl_cons, h]⟩

theorem argvPtrs_head (wi : WorldInput) : (argvPtrs wi).getD 0 0 = strBase wi := by
  unfold argvPtrs
  have hne := argc_pos wi
  cases e : strs wi with
  | nil =>
    have : (strs wi).length = wi.effectiveArgv.length := by simp [strs]
    rw [e] at this; simp at this; omega
  | cons s l =>
    simp only [List.foldl_cons]
    obtain ⟨ys, h⟩ := foldl_ptrs_prefix l ([] ++ [strBase wi]) (strBase wi + s.length)
    rw [h]; simp

theorem flat_pairs_get : ∀ (l : List (Nat × Nat)) (j : Nat), j < l.length →
    (l.flatMap fun (p : Nat × Nat) => [p.1, p.2]).getD (2 * j) 0 = (l.getD j (0, 0)).1 ∧
    (l.flatMap fun (p : Nat × Nat) => [p.1, p.2]).getD (2 * j + 1) 0 = (l.getD j (0, 0)).2
  | [], j, h => by simp at h
  | p :: l, 0, _ => by simp
  | p :: l, j + 1, h => by
    have ih := flat_pairs_get l j (by simp at h; omega)
    simp only [List.flatMap_cons, List.getD_cons_succ]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by omega]
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
    simpa using ih

/-- the word at index `i` -/
theorem words_get0 (img : Image) (wi : WorldInput) : (words img wi).getD 0 0 = wi.effectiveArgv.length := by
  simp [words]

theorem words_get1 (img : Image) (wi : WorldInput) : (words img wi).getD 1 0 = strBase wi := by
  have h := argvPtrs_head wi
  have hl := argvPtrs_length wi
  have hne := argc_pos wi
  simp only [words, List.getD_eq_getElem?_getD, List.append_assoc] at h ⊢
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_singleton, Nat.sub_self]
  rw [List.getElem?_append_left (by omega)]
  exact h

theorem words_getEnv (img : Image) (wi : WorldInput) :
    (words img wi).getD (wi.effectiveArgv.length + 2) 0 = 0 := by
  have hl := argvPtrs_length wi
  simp only [words, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
  simp [hl]

theorem words_getAux (img : Image) (wi : WorldInput) (j : Nat) (hj : j < (auxv img wi).length) :
    (words img wi).getD (wi.effectiveArgv.length + 3 + 2 * j) 0 = ((auxv img wi).getD j (0, 0)).1 ∧
    (words img wi).getD (wi.effectiveArgv.length + 3 + (2 * j + 1)) 0 = ((auxv img wi).getD j (0, 0)).2 := by
  have hl := argvPtrs_length wi
  have h := flat_pairs_get (auxv img wi) j hj
  simp only [words, List.getD_eq_getElem?_getD, List.append_assoc] at h ⊢
  constructor
  · rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega),
      List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
    simp only [List.length_singleton, hl]
    rw [show wi.effectiveArgv.length + 3 + 2 * j - 1 - wi.effectiveArgv.length - 1 - 1 = 2 * j by omega]
    exact h.1
  · rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega),
      List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
    simp only [List.length_singleton, hl]
    rw [show wi.effectiveArgv.length + 3 + (2 * j + 1) - 1 - wi.effectiveArgv.length - 1 - 1 = 2 * j + 1 by omega]
    exact h.2

end Init

theorem flatMap_le64_length (l : List Nat) : (l.flatMap le64).length = 8 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, le64_length, ih, List.length_cons]; omega

/-- A word of the initial stack, byte by byte. -/
theorem stack_word {img : Image} {wi : WorldInput} (c : Choices) (hv : wi.Valid) (i : Nat)
    (hi : i < (Init.words img wi).length) (k : Nat) (hk : k < 8) :
    (entryState img wi c).mem (BitVec.ofNat 64 (Init.sp img wi + 8 * i) + BitVec.ofNat 64 k) =
      (BitVec.ofNat 64 ((Init.words img wi).getD i 0)).extractLsb' (8 * k) 8 := by
  have ⟨h1, h2, _, _, _, _, h7⟩ := Init.layout (img := img) hv
  obtain ⟨rest, hb⟩ := Init.bytes_eq img wi c
  rw [← BitVec.ofNat_add, extract_ofNat _ _ hk]
  simp only [entryState, setX_mem', State.init]
  have hlt : Init.sp img wi + 8 * i + k < 2 ^ 64 := by simp only [stackTop] at *; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Init.sp_eq]
  have hin : Init.sp img wi ≤ Init.sp img wi + 8 * i + k ∧ Init.sp img wi + 8 * i + k < stackTop := by
    simp only [stackTop] at *; omega
  simp only [hin, decide_true, Bool.and_self, if_true]
  rw [hb, show Init.sp img wi + 8 * i + k - Init.sp img wi = 8 * i + k by omega]
  have hv8 := flatMap_le64_get (Init.words img wi) i k hi hk
  have hlen : 8 * i + k < ((Init.words img wi).flatMap le64).length := by
    rw [flatMap_le64_length]; omega
  have hlen' : 8 * i + k < (List.flatMap le64 (Init.words img wi) ++ rest).length := by
    simp only [List.length_append, flatMap_le64_length]; omega
  have ea : (List.flatMap le64 (Init.words img wi) ++ rest).toArray[8 * i + k]! =
      (List.flatMap le64 (Init.words img wi) ++ rest)[8 * i + k] := by
    simp [List.getElem?_eq_getElem hlen']
  rw [ea, List.getElem_append_left hlen]
  have := List.getElem?_eq_getElem hlen ▸ hv8
  simp only [Option.some.injEq] at this
  rw [this]


/-! ## The first argument string -/

/-- the first argument (the program name) -/
def argv0 (wi : WorldInput) : ByteSeq := wi.effectiveArgv.headD []

theorem argv_cons (wi : WorldInput) : wi.effectiveArgv = argv0 wi :: wi.effectiveArgv.tail := by
  have := Init.argc_pos wi
  unfold argv0
  cases e : wi.effectiveArgv with
  | nil => rw [e] at this; simp at this
  | cons a l => rfl

theorem argv0_S (wi : WorldInput) : (argv0 wi).length + 1 ≤ Init.S wi := by
  rw [Init.S_eq, argv_cons wi, List.map_cons, List.sum_cons]; omega

theorem Init.bytes_str (img : Image) (wi : WorldInput) (c : Choices) :
    ∃ pre rest, (initialStack img wi c).2 = pre ++ (argv0 wi ++ [0]) ++ rest ∧
      pre.length = 8 * (words img wi).length + (rndAddr wi - sp img wi - 8 * (words img wi).length) +
        16 + (strBase wi - rndAddr wi - 16) := by
  have hf : (wi.effectiveArgv.map (· ++ [0])).flatten =
      (argv0 wi ++ [0]) ++ (wi.effectiveArgv.tail.map (· ++ [0])).flatten := by
    conv => lhs; rw [argv_cons wi]
    simp
  unfold initialStack
  simp only [words, argvPtrs, strs, strBase, S, auxv, rndAddr, sp]
  rw [hf, ← List.append_assoc _ (argv0 wi ++ [0]), List.append_assoc _ _ (List.replicate _ _)]
  refine ⟨_, _, rfl, ?_⟩
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range,
    flatMap_le64_length, entryChoices]

theorem stack_str {img : Image} {wi : WorldInput} (c : Choices) (hv : wi.Valid) (j : Nat)
    (hj : j < (argv0 wi).length + 1) :
    (entryState img wi c).mem (BitVec.ofNat 64 (Init.strBase wi + j)) =
      ((argv0 wi ++ [0])[j]'(by simp; omega)).toBitVec := by
  have ⟨h1, h2, _, _, h5, _, h7⟩ := Init.layout (img := img) hv
  have hS := argv0_S wi
  have ⟨hSb, _⟩ := Init.valid_bounds hv
  obtain ⟨pre, rest, hb, hpl⟩ := Init.bytes_str img wi c
  have hstr : Init.strBase wi = stackTop - 16 - Init.S wi := rfl
  simp only [entryState, setX_mem', State.init]
  have hlt : Init.strBase wi + j < 2 ^ 64 := by simp only [stackTop] at *; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Init.sp_eq]
  have hin : Init.sp img wi ≤ Init.strBase wi + j ∧ Init.strBase wi + j < stackTop := by
    simp only [stackTop] at *; omega
  simp only [hin, decide_true, Bool.and_self, if_true]
  have hpl' : pre.length = Init.strBase wi - Init.sp img wi := by
    rw [hpl]; simp only [stackTop] at *; omega
  rw [hb, show Init.strBase wi + j - Init.sp img wi = pre.length + j by omega]
  have hl1 : pre.length + j < (pre ++ (argv0 wi ++ [0])).length := by simp; omega
  have hl2 : pre.length + j < (pre ++ (argv0 wi ++ [0]) ++ rest).length := by simp; omega
  have hl3 : pre.length + j < (pre ++ (argv0 wi ++ 0 :: rest)).length := by simp; omega
  have ea : (pre ++ (argv0 wi ++ [0]) ++ rest).toArray[pre.length + j]! =
      (pre ++ (argv0 wi ++ [0]) ++ rest)[pre.length + j] := by
    simp [List.getElem?_eq_getElem hl3]
  rw [ea, List.getElem_append_left hl1, List.getElem_append_right (by omega)]
  simp

section
variable {cs : List Nat} {n : Nat} {L : Elf.Layout} {wi : WorldInput} {c : Choices}

/-- the image the layout describes -/
abbrev imgOf (cs : List Nat) (n : Nat) (L : Elf.Layout) : Image := Image.ofLayout L (bytesOfChunks cs n)

theorem entryEnv_var (img : Image) (wi : WorldInput) (c : Choices) (i : Nat) :
    gam (entryEnv img wi c) (vals (entryEnv img wi c) []) (.var i) = (entryEnv img wi c).var i := rfl

theorem auxv_len_eq (img : Image) (L : Elf.Layout) (h : img.phnum = L.phnum) (wi : WorldInput) :
    (Init.auxv img wi).length = nAux L := by
  rw [Init.auxv_length, h]; rfl

theorem entryAuxv_length (L : Elf.Layout) : (entryAuxv L).length = nAux L := by
  unfold entryAuxv nAux; split <;> simp

theorem entry_vars (hv : wi.Valid) :
    ((entryEnv (imgOf cs n L) wi c).var 0).toNat = Init.S wi ∧
    ((entryEnv (imgOf cs n L) wi c).var 1).toNat = wi.effectiveArgv.length ∧
    ((entryEnv (imgOf cs n L) wi c).var 2).toNat = Init.rPad wi ∧
    ((entryEnv (imgOf cs n L) wi c).var 3).toNat = Init.pPad (imgOf cs n L) wi ∧
    (entryEnv (imgOf cs n L) wi c).var 4 = BitVec.ofNat 64 wi.cfg.uid ∧
    (entryEnv (imgOf cs n L) wi c).var 5 = BitVec.ofNat 64 wi.cfg.gid := by
  have ⟨hS, hA⟩ := Init.valid_bounds hv
  have ⟨_, _, _, _, hr, hp, _⟩ := Init.layout (img := imgOf cs n L) hv
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;>
    simp only [entryEnv, List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ofNat] <;>
    apply Nat.mod_eq_of_lt <;> omega

/-- the values of the symbolic entry state's references -/
abbrev entryΓ (cs : List Nat) (n : Nat) (L : Elf.Layout) (wi : WorldInput) (c : Choices) : Ref → BitVec 64 :=
  gam (entryEnv (imgOf cs n L) wi c) (vals (entryEnv (imgOf cs n L) wi c) [])

theorem entry_terms (hv : wi.Valid) :
    (spTerm L).eval (entryΓ cs n L wi c) = BitVec.ofNat 64 (Init.sp (imgOf cs n L) wi) ∧
    strBaseTerm.eval (entryΓ cs n L wi c) = BitVec.ofNat 64 (Init.strBase wi) ∧
    rndTerm.eval (entryΓ cs n L wi c) = BitVec.ofNat 64 (Init.rndAddr wi) ∧
    ∀ k : Nat, (eTerm L k).eval (entryΓ cs n L wi c) =
      BitVec.ofNat 64 (Init.sp (imgOf cs n L) wi + 8 * wi.effectiveArgv.length + k) := by
  have ⟨v0, v1, v2, v3, _, _⟩ := entry_vars (cs := cs) (n := n) (L := L) (c := c) hv
  have ⟨hS, hA⟩ := Init.valid_bounds hv
  have ⟨h1, _, h3, _, _, _, h7⟩ := Init.layout (img := imgOf cs n L) hv
  have hn := auxv_len_eq (imgOf cs n L) L rfl wi
  rw [hn] at h3
  have hstr : Init.strBase wi = stackTop - 16 - Init.S wi := rfl
  simp only [spTerm, strBaseTerm, rndTerm, eTerm, tm_eval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, entryΓ, entryEnv_var, v0, v1, v2, v3]
  refine ⟨?_, ?_, ?_, fun k => ?_⟩ <;> rw [← BitVec.ofInt_natCast] <;> congr 1 <;>
    simp only [stackTop] at * <;> omega

end


section
variable {cs : List Nat} {n : Nat} {L : Elf.Layout} {wi : WorldInput} {c : Choices}

theorem entry_auxv (hv : wi.Valid) :
    (entryAuxv L).map (fun p => (p.1.eval (entryΓ cs n L wi c), p.2.eval (entryΓ cs n L wi c))) =
      (Init.auxv (imgOf cs n L) wi).map (fun p => (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2)) := by
  have ⟨_, _, _, _, v4, v5⟩ := entry_vars (cs := cs) (n := n) (L := L) (c := c) hv
  have ⟨_, _, hr, _⟩ := entry_terms (cs := cs) (n := n) (L := L) (c := c) hv
  unfold entryAuxv Init.auxv
  have hph : (imgOf cs n L).phnum = L.phnum := rfl
  have hpd : (imgOf cs n L).phdr = L.phdr := rfl
  have hpe : (imgOf cs n L).phent = L.phent := rfl
  have hen : (imgOf cs n L).entry = L.entry := rfl
  rw [hph, hpd, hpe, hen]
  have g4 : entryΓ cs n L wi c (.var 4) = BitVec.ofNat 64 wi.cfg.uid := v4
  have g5 : entryΓ cs n L wi c (.var 5) = BitVec.ofNat 64 wi.cfg.gid := v5
  split <;> simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Term.eval_const,
    Term.eval_ofRef, g4, g5, hr]

theorem getX_setX2 (s : State) (v : BitVec 64) (r : BitVec 5) :
    (s.setX 2 v).getX r = if r = 0 then 0 else if r = 2 then v else s.getX r := by
  unfold State.setX State.getX
  by_cases h1 : r = 0
  · simp [h1]
  · by_cases h3 : r = 2
    · subst h3; simp
    · have : (2 : BitVec 5).toNat ≠ r.toNat := fun e => h3 (BitVec.eq_of_toNat_eq e).symm
      simp only [if_neg h1, if_neg h3]
      exact Vector.getElem_set_ne (by decide) _ this

theorem getX_init (pc : BitVec 64) (m : BitVec 64 → BitVec 8) (r : BitVec 5) : (State.init pc m).getX r = 0 := by
  unfold State.getX State.init; split <;> simp

theorem entry_agrees (hv : wi.Valid) :
    ∀ w ∈ entryMem L, Agrees (entryΓ cs n L wi c) (entryState (imgOf cs n L) wi c).mem w := by
  have ⟨_, v1, _, _, _, _⟩ := entry_vars (cs := cs) (n := n) (L := L) (c := c) hv
  have ⟨hsp, hstr, _, he⟩ := entry_terms (cs := cs) (n := n) (L := L) (c := c) hv
  have hW := Init.words_length (imgOf cs n L) wi
  have hn := auxv_len_eq (imgOf cs n L) L rfl wi
  have hA := Init.argc_pos wi
  -- a write of word `i` of the stack
  have word : ∀ (w : Wr) (i : Nat), i < (Init.words (imgOf cs n L) wi).length → w.n = 8 →
      w.blk = none → w.addr.eval (entryΓ cs n L wi c) = BitVec.ofNat 64 (Init.sp (imgOf cs n L) wi + 8 * i) →
      w.val.eval (entryΓ cs n L wi c) = BitVec.ofNat 64 ((Init.words (imgOf cs n L) wi).getD i 0) →
      Agrees (entryΓ cs n L wi c) (entryState (imgOf cs n L) wi c).mem w := by
    intro w i hi hn8 hb ha hval
    refine ⟨hb, fun k hk => ?_⟩
    rw [ha, hval]
    exact stack_word c hv i hi k (by omega)
  have hlen := entryAuxv_length L
  intro w hw
  simp only [entryMem, List.cons_append, List.mem_cons, List.nil_append] at hw
  rcases hw with rfl | rfl | rfl | hw
  · refine word _ 0 (by omega) rfl rfl (by rw [hsp]; rfl) ?_
    rw [Init.words_get0, Term.eval_ofRef]
    apply BitVec.eq_of_toNat_eq
    rw [show entryΓ cs n L wi c (.var 1) = (entryEnv (imgOf cs n L) wi c).var 1 from rfl, v1,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (Init.valid_bounds hv).2; omega)]
  · refine word _ 1 (by omega) rfl rfl ?_ ?_
    · rw [Term.eval_addK, hsp]; apply BitVec.eq_of_toNat_eq; simp
    · rw [Init.words_get1, hstr]
  · refine word _ (wi.effectiveArgv.length + 2) (by omega) rfl rfl ?_ ?_
    · have := he 16; rw [show ((16 : Nat) : Int) = 16 from rfl] at this; rw [this]; congr 1
    · rw [Init.words_getEnv]; simp
  · obtain ⟨⟨⟨k, v⟩, j⟩, hmem, hw⟩ := List.mem_flatMap.mp hw
    have ⟨_, hj, hp⟩ := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hj hp
    have hj' : j < (Init.auxv (imgOf cs n L) wi).length := by omega
    have hm := congrArg (fun l => l[j]?) (entry_auxv (cs := cs) (n := n) (L := L) (c := c) hv)
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : j < (entryAuxv L).length),
      List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    rw [← hp] at hm
    have ⟨wk, wv⟩ := Init.words_getAux (imgOf cs n L) wi j hj'
    have hg : (Init.auxv (imgOf cs n L) wi).getD j (0, 0) = (Init.auxv (imgOf cs n L) wi)[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [hg] at wk wv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl
    · refine word _ (wi.effectiveArgv.length + 3 + 2 * j) (by omega) rfl rfl ?_ ?_
      · have := he (24 + 16 * j); push_cast at this; rw [this]; congr 1; omega
      · rw [wk]; exact hm.1
    · refine word _ (wi.effectiveArgv.length + 3 + (2 * j + 1)) (by omega) rfl rfl ?_ ?_
      · have := he (32 + 16 * j); push_cast at this; rw [this]; congr 1; omega
      · rw [wv]; exact hm.2

/-- **The entry state.** -/
theorem entry_rel (hseg : SegsOk n L = true) (hwf : (entrySState L).wf = true) (hv : wi.Valid) :
    Rel (Prog.ofLayout cs n L) (entryEnv (imgOf cs n L) wi c) (entrySState L)
      (entryState (imgOf cs n L) wi c) := by
  have ⟨v0, v1, v2, v3, _, _⟩ := entry_vars (cs := cs) (n := n) (L := L) (c := c) hv
  have ⟨hsp, _, _, _⟩ := entry_terms (cs := cs) (n := n) (L := L) (c := c) hv
  have ⟨hS, hA⟩ := Init.valid_bounds hv
  have hA1 := Init.argc_pos wi
  have hSg := Init.S_ge wi
  have ⟨_, _, _, h16, hr, hp, _⟩ := Init.layout (img := imgOf cs n L) hv
  refine ⟨hwf, ?_, known_entry cs n L hseg wi c hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v hi
    simp only [entrySState, entryVi] at hi
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp at hi <;> subst hi <;> dsimp only
    · exact ⟨by rw [v0]; omega, by rw [v0]; omega, Nat.mod_one _⟩
    · exact ⟨by rw [v1]; omega, by rw [v1]; omega, Nat.mod_one _⟩
    · exact ⟨by rw [v2]; omega, by rw [v2]; omega, Nat.mod_one _⟩
    · exact ⟨by rw [v3]; omega, by rw [v3]; omega, Nat.mod_one _⟩
    · exact ⟨Nat.zero_le _, by have := ((entryEnv (imgOf cs n L) wi c).var 4).isLt; omega, Nat.mod_one _⟩
    · exact ⟨Nat.zero_le _, by have := ((entryEnv (imgOf cs n L) wi c).var 5).isLt; omega, Nat.mod_one _⟩
  · simp only [entryState, entrySState]
    unfold State.setX; split <;> rfl
  · intro r
    simp only [entryState, getX_setX2, getX_init]
    unfold SState.reg
    simp only [entrySState]
    by_cases h0 : r = 0
    · simp [h0]
    · simp only [h0, if_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by have := r.isLt; omega)]
      by_cases h2 : r = 2
      · subst h2; simp only [Option.map_some, Option.getD_some, if_true]
        show _ = (spTerm L).eval (entryΓ cs n L wi c)
        rw [hsp, ← Init.sp_eq _ _ c]
      · have : r.toNat ≠ 2 := fun e => h2 (BitVec.eq_of_toNat_eq (by simpa using e))
        simp [this]
        intro e; exact absurd e h2
  · show _ = evalMem (entryΓ cs n L wi c) (entryState (imgOf cs n L) wi c).mem (entryMem L)
    rw [evalMem_agree _ _ _ (entry_agrees hv)]
  · intro f hf; simp [entrySState] at hf
  · intro t ht
    simp only [entrySState, List.mem_singleton] at ht
    subst ht
    show ((spTerm L).eval (entryΓ cs n L wi c)).toNat % 16 = 0
    have hle := (initialStack_sp (imgOf cs n L) wi c hv).2
    rw [Init.sp_eq] at hle
    rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show Init.sp (imgOf cs n L) wi < 2 ^ 64 by
      simp only [stackTop] at *; omega)]
    exact h16
  · intro f hf; simp [entrySState] at hf

end

end RV64.User.Env.SymExec
