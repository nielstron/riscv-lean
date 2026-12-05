import RISCV.User.Env.Sibyl.DirHeap

/-!
# Facts about the port's finite sets, finite maps and monad

The port represents finite sets as lists and finite maps as sorted association lists
(`Sibyl/Prelude.lean`). These are the facts the call-level lemmas need:

* membership in the set operations (`mem_finset_image`, `mem_finset_bigunion_image`, ...) and in
  a monadic bind (`mem_run_bind`);
* `os_determinise` picks an outcome of greatest value (`os_determinise_max`);
* reading a finite map after an update (`fmap_lookup_update_self`, `..._ne`), and two updates of
  the same key (`fmap_update_update`), for keys whose `compare` decides equality (`KeyOrd`).
-/

namespace RV64.User.Env.Sibyl

/-! ## Finite sets -/

section
variable {α β : Type}

@[simp] theorem mem_finset_singleton {x y : α} : x ∈ finset_singleton y ↔ x = y := by
  simp [finset_singleton]

@[simp] theorem mem_finset_union {x : α} {s t : Finset α} : x ∈ finset_union s t ↔ x ∈ s ∨ x ∈ t := by
  simp [finset_union]

@[simp] theorem mem_finset_image {f : α → β} {s : Finset α} {y : β} :
    y ∈ finset_image f s ↔ ∃ x ∈ s, f x = y := by
  simp [finset_image]

theorem mem_foldl_bigunion {f : α → Finset β} {y : β} :
    ∀ (s : List α) (acc : List β),
      y ∈ s.foldl (fun l x => (f x).reverse ++ l) acc ↔ y ∈ acc ∨ ∃ x ∈ s, y ∈ f x
  | [], acc => by simp
  | x :: s, acc => by
    rw [List.foldl_cons, mem_foldl_bigunion s]
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, exists_eq_or_imp]
    rw [or_comm (a := y ∈ f x), or_assoc]

@[simp] theorem mem_finset_bigunion_image {f : α → Finset β} {s : Finset α} {y : β} :
    y ∈ finset_bigunion_image f s ↔ ∃ x ∈ s, y ∈ f x := by
  unfold finset_bigunion_image; rw [mem_foldl_bigunion]; simp

@[simp] theorem mem_finset_from_list {x : α} {l : List α} : x ∈ finset_from_list l ↔ x ∈ l := Iff.rfl

end

/-! ## The monad -/

section
variable {ι α β : Type}

theorem mem_run_bind {m : fsmonad ι α} {f : α → fsmonad ι β} {s : ι} {y : monad_state ι β} :
    y ∈ run_fsmonad (m >>= f) s ↔
      ∃ x ∈ run_fsmonad m s, y ∈ fsm_bind_process_single_state f x := by
  show y ∈ finset_bigunion_image _ _ ↔ _
  simp

@[simp] theorem run_fsm_return {x : α} {s : ι} :
    run_fsmonad (fsm_return x : fsmonad ι α) s = [.Normal_state s x] := rfl

@[simp] theorem run_fsm_get_state {s : ι} :
    run_fsmonad (fsm_get_state : fsmonad ι ι) s = [.Normal_state s s] := rfl

@[simp] theorem run_fsm_put_state_return {s s' : ι} {x : α} :
    run_fsmonad (fsm_put_state_return s' x) s = [.Normal_state s' x] := rfl

@[simp] theorem run_fsm_put_state {s s' : ι} :
    run_fsmonad (fsm_put_state s' : fsmonad ι ret_value) s = [.Normal_state s' .RV_none] := rfl

theorem mem_run_choose_nat {n : Nat} {s : ι} {y : monad_state ι Nat} :
    y ∈ run_fsmonad (fsm_choose_nat n) s ↔ ∃ k ≤ n, y = .Normal_state s k := by
  simp only [run_fsmonad, fsm_choose_nat, fsm_returns, fsm_normals, finset_from_list, id,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩

@[simp] theorem run_fsm_cond_raise_false {e : error} {s : ι} :
    run_fsmonad (fsm_cond_raise e false : fsmonad ι ret_value) s =
      [.Normal_state s dummy_return_value] := rfl

/-- two checks that both pass -/
theorem run_drop_normal {m1 m2 : fsmonad ι ret_value} {s : ι}
    (h1 : run_fsmonad m1 s = [.Normal_state s dummy_return_value])
    (h2 : run_fsmonad m2 s = [.Normal_state s dummy_return_value]) :
    run_fsmonad (m1 ∥ m2) s = [.Normal_state s dummy_return_value] := by
  show (fsm_parallel_composition_drop m1 m2).dest_fsmonad s = _
  unfold fsm_parallel_composition_drop
  simp only [h1, h2]
  simp [ finset_partition, is_Normal_state, finset_is_empty, finset_union, finset_insert]

end

/-! ## Finite maps -/

@[simp] theorem fmap_dom_mk {κ ν : Type} (l : List (κ × ν)) : fmap_dom ⟨l⟩ = l.map (·.1) := rfl

/-- keys whose `compare` decides equality -/
class KeyOrd (κ : Type) [Ord κ] : Prop where
  compare_eq_iff : ∀ a b : κ, compare a b = .eq ↔ a = b

instance : KeyOrd ty_pid := ⟨fun a b => by
  cases a with | Pid a => cases b with | Pid b =>
  show compare a b = .eq ↔ _
  rw [Nat.compare_eq_eq]; simp⟩
instance : KeyOrd ty_fid := ⟨fun a b => by
  cases a with | FID a => cases b with | FID b =>
  show compare a b = .eq ↔ _
  rw [Nat.compare_eq_eq]; simp⟩
instance : KeyOrd ty_fd := ⟨fun a b => by
  cases a with | FD a => cases b with | FD b =>
  show compare a b = .eq ↔ _
  rw [Nat.compare_eq_eq]; simp⟩
instance : KeyOrd ty_dh := ⟨fun a b => by
  cases a with | DH a => cases b with | DH b =>
  show compare a b = .eq ↔ _
  rw [Nat.compare_eq_eq]; simp⟩
instance : KeyOrd inode := ⟨fun a b => by
  cases a with | Inode a => cases b with | Inode b =>
  show compare a b = .eq ↔ _
  rw [Nat.compare_eq_eq]; simp⟩
instance : KeyOrd dh_file_ref := ⟨fun a b => by
  cases a with | File_ref a => cases b with | File_ref b =>
  show compare a b = .eq ↔ _
  rw [KeyOrd.compare_eq_iff]; simp⟩
instance : KeyOrd dh_dir_ref := ⟨fun a b => by
  cases a with | Dir_ref a => cases b with | Dir_ref b =>
  show compare a b = .eq ↔ _
  rw [KeyOrd.compare_eq_iff]; simp⟩
instance : KeyOrd Nat := ⟨fun _ _ => Nat.compare_eq_eq⟩

section
variable {κ ν : Type} [Ord κ]

/-- the bindings after an update -/
def ins (k : κ) (v : ν) (l : List (κ × ν)) : List (κ × ν) := (fmap_update ⟨l⟩ (k, v)).bindings

theorem fmap_update_mk (l : List (κ × ν)) (k : κ) (v : ν) : fmap_update ⟨l⟩ (k, v) = ⟨ins k v l⟩ := rfl

theorem ins_nil (k : κ) (v : ν) : ins k v [] = [(k, v)] := rfl

theorem ins_cons (k : κ) (v : ν) (k' : κ) (v' : ν) (rest : List (κ × ν)) :
    ins k v ((k', v') :: rest) =
      match compare k k' with
      | .lt => (k, v) :: (k', v') :: rest
      | .eq => (k, v) :: rest
      | .gt => (k', v') :: ins k v rest := rfl

variable [KeyOrd κ]

theorem compare_self (k : κ) : compare k k = .eq := (KeyOrd.compare_eq_iff k k).mpr rfl

theorem ins_ins (k : κ) (a b : ν) : ∀ l : List (κ × ν), ins k b (ins k a l) = ins k b l
  | [] => by simp [ins_nil, ins_cons, compare_self]
  | (k', v') :: rest => by
    rw [ins_cons k a]
    cases h : compare k k' <;> simp only
    · rw [ins_cons, compare_self, ins_cons, h]
    · rw [ins_cons, compare_self, ins_cons, h]
    · rw [ins_cons, h, ins_ins k a b rest, ins_cons, h]

theorem fmap_update_update (m : Fmap κ ν) (k : κ) (a b : ν) :
    fmap_update (fmap_update m (k, a)) (k, b) = fmap_update m (k, b) := by
  obtain ⟨l⟩ := m
  rw [fmap_update_mk, fmap_update_mk, fmap_update_mk, ins_ins]

@[simp] theorem fmap_update_single (k : κ) (v v' : ν) : fmap_update ⟨[(k, v')]⟩ (k, v) = ⟨[(k, v)]⟩ := by
  rw [fmap_update_mk, ins_cons, compare_self]

@[simp] theorem fmap_lookup_single (k : κ) (v : ν) : fmap_lookup ⟨[(k, v)]⟩ k = some v := by
  simp [fmap_lookup, compare_self]


theorem find_ins [DecidableEq κ] (k : κ) (v : ν) (j : κ) : ∀ l : List (κ × ν),
    ((ins k v l).find? fun p => compare p.1 j == .eq) =
      if j = k then some (k, v) else l.find? fun p => compare p.1 j == .eq
  | [] => by
    rw [ins_nil]
    by_cases h : j = k
    · subst h; simp [compare_self]
    · have : compare k j ≠ .eq := fun e => h ((KeyOrd.compare_eq_iff k j).mp e).symm
      simp [this, h]
  | (k', v') :: rest => by
    have ih := find_ins k v j rest
    rw [ins_cons]
    by_cases hj : j = k
    · subst hj
      cases h : compare j k' <;> simp only
      · simp [compare_self]
      · simp [compare_self]
      · have : compare k' j ≠ .eq := fun e => by
          rw [(KeyOrd.compare_eq_iff k' j).mp e, compare_self] at h; cases h
        have this' : (compare k' j == Ordering.eq) = false := by simp [this]
        simp only [if_true] at ih
        simp [List.find?, this', ih]
    · have hkj : compare k j ≠ .eq := fun e => hj ((KeyOrd.compare_eq_iff k j).mp e).symm
      cases h : compare k k' <;> simp only
      · simp [hkj, hj]
      · have : k = k' := (KeyOrd.compare_eq_iff k k').mp h
        subst this
        simp [hkj, hj]
      · simp only [hj, if_false] at ih
        by_cases h' : compare k' j = .eq
        · simp [h', hj]
        · simp [List.find?, hj, ih]

theorem fmap_lookup_update [DecidableEq κ] (m : Fmap κ ν) (k : κ) (v : ν) (j : κ) :
    fmap_lookup (fmap_update m (k, v)) j = if j = k then some v else fmap_lookup m j := by
  obtain ⟨l⟩ := m
  simp only [fmap_lookup, fmap_update_mk, find_ins]
  split <;> rfl

@[simp] theorem fmap_lookup_update_self [DecidableEq κ] (m : Fmap κ ν) (k : κ) (v : ν) :
    fmap_lookup (fmap_update m (k, v)) k = some v := by
  rw [fmap_lookup_update]; simp

theorem fmap_lookup_update_ne [DecidableEq κ] (m : Fmap κ ν) {k j : κ} (v : ν) (h : j ≠ k) :
    fmap_lookup (fmap_update m (k, v)) j = fmap_lookup m j := by
  rw [fmap_lookup_update]; simp [h]

end

/-! ## `os_determinise` -/

section
variable {δ φ ι : Type} [Inhabited δ]

/-- the value a state is about to return (`extract_rv` of `os_determinise`) -/
def rvOf (pid : ty_pid) : os_state_or_special δ φ ι → Option ret_value
  | .OS_special .. => none
  | .OS_normal s =>
    match get_run_state s pid with
    | ty_pps_pid_run_state.PENDING_RETURN (.Value v) => some v
    | _ => none

theorem os_determinise_eq (less : ret_value → ret_value → Bool) (pid : ty_pid)
    (ss : Finset (os_state_or_special δ φ ι)) :
    os_determinise less pid ss =
      if finset_is_empty ss || finset_any (fun sos => (rvOf pid sos).isNone) ss then ss
      else match ss with
        | [] => ss
        | s :: rest => finset_singleton (rest.foldl (fun s1 s2 =>
            match rvOf pid s1, rvOf pid s2 with
            | some rv1, some rv2 => if less rv1 rv2 then s2 else s1
            | _, _ => s1) s) := rfl

/-- `os_determinise` picks a state of greatest `val`, when `less` compares `val` -/
theorem os_determinise_max (less : ret_value → ret_value → Bool) (pid : ty_pid)
    (ss : Finset (os_state_or_special δ φ ι)) (val : os_state_or_special δ φ ι → Nat)
    (hne : ss ≠ [])
    (hrv : ∀ x ∈ ss, ∃ v, rvOf pid x = some v)
    (hless : ∀ x ∈ ss, ∀ y ∈ ss, ∀ a b, rvOf pid x = some a → rvOf pid y = some b →
      less a b = decide (val x < val y)) :
    ∃ p ∈ ss, os_determinise less pid ss = [p] ∧ ∀ y ∈ ss, val y ≤ val p := by
  rw [os_determinise_eq]
  have h1 : (finset_is_empty ss || finset_any (fun sos => (rvOf pid sos).isNone) ss) = false := by
    simp only [finset_is_empty, finset_any, Bool.or_eq_false_iff, List.isEmpty_eq_false_iff, ne_eq,
      hne, not_false_eq_true, List.any_eq_false, Option.isNone_iff_eq_none, true_and]
    intro x hx e; obtain ⟨v, hv⟩ := hrv x hx; rw [hv] at e; cases e
  rw [h1, if_neg (by simp)]
  obtain ⟨s, rest, rfl⟩ : ∃ s rest, ss = s :: rest := by
    cases ss with | nil => exact absurd rfl hne | cons s rest => exact ⟨s, rest, rfl⟩
  -- the fold keeps an element of greatest value
  have key : ∀ (l : List _) (acc : os_state_or_special δ φ ι), acc ∈ s :: rest → (∀ y ∈ l, y ∈ s :: rest) →
      let r := l.foldl (fun s1 s2 =>
            match rvOf pid s1, rvOf pid s2 with
            | some rv1, some rv2 => if less rv1 rv2 then s2 else s1
            | _, _ => s1) acc
      r ∈ s :: rest ∧ val acc ≤ val r ∧ ∀ y ∈ l, val y ≤ val r := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact ⟨hacc, Nat.le_refl _, by simp⟩
    | cons y l ih =>
      intro acc hacc hl
      have hy : y ∈ s :: rest := hl y (List.mem_cons_self ..)
      obtain ⟨a, ha⟩ := hrv acc hacc
      obtain ⟨b, hb⟩ := hrv y hy
      simp only [List.foldl_cons, ha, hb, hless acc hacc y hy a b ha hb]
      by_cases hlt : val acc < val y
      · simp only [hlt, decide_true, if_true]
        obtain ⟨m, h2, h3⟩ := ih y hy (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        refine ⟨m, by omega, ?_⟩
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact h2
        · exact h3 z hz
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        obtain ⟨m, h2, h3⟩ := ih acc hacc (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        refine ⟨m, h2, ?_⟩
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact h3 z hz
  obtain ⟨m, h2, h3⟩ := key rest s (List.mem_cons_self ..) (fun z hz => List.mem_cons_of_mem _ hz)
  refine ⟨_, m, rfl, ?_⟩
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact h2
  · exact h3 y hy

end

end RV64.User.Env.Sibyl
