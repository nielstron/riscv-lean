import RISCV.User.Env.Files

/-!
# Directory listings may come in any order

SibylFS's `readdir` returns any entry that still has to be reported, or the end of the directory
once none is left (`os_readdir`). So a program reading a directory may see its entries in any order,
and a replacement program that sorts them is checked against every order the original could see.

* `readdir_next`, `readdir_end`: one step of a listing, while the directory does not change.
* `getdents_any_order`: every order of the entries (each once, then the end) is a sequence of
  outcomes the port allows; with `sibyl_complete`, each step is taken for some choice.
-/

namespace RV64.User.Env

open Sibyl SysM

/-- `removeDuplicates` keeps every element -/
theorem mem_removeDuplicatesByAux {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l acc : List α), x ∈ removeDuplicatesByAux (· == ·) acc l ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp [removeDuplicatesByAux]
  | y :: l, acc => by
    rw [removeDuplicatesByAux, mem_removeDuplicatesByAux x l]
    split
    · rename_i hany
      have hy : y ∈ acc := by
        simp only [List.any_eq_true, beq_iff_eq] at hany
        obtain ⟨z, hz, e⟩ := hany; rw [e]; exact hz
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Or.inl hy
          · exact Or.inr h2
    · simp only [List.mem_cons]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1

theorem mem_removeDuplicates {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α} :
    x ∈ removeDuplicates l ↔ x ∈ l := by
  simp [removeDuplicates, removeDuplicatesBy, mem_removeDuplicatesByAux]

/-- A directory being listed through handle `dh`: process 1 alone and running, `L` still to be
reported, nothing that may be reported, and no change to the directory since the last step. -/
structure Listing (os : dh_os_state) (pps : per_process_state dh_dir_ref) (dh : ty_dh)
    (d : dh_dir_ref) (h : Nat) (L : List name) : Prop where
  solo : Solo os pps
  ops : os.oss_env.env_ops = dir_heap_ops
  dhs : fmap_lookup pps.pps_dh_table dh = some ⟨d, .OD_handle h d, L, []⟩
  quiet : (fmap_lookup ((dh_lookup_dir os.oss_fs_state d).getD default).dhd_observers h).getD [] = []

/-- the file system after observing that the directory did not change -/
def observed (fs : dir_heap_state) (d : dh_dir_ref) (h : Nat) : dir_heap_state :=
  (dhops_observe_dir fs (.OD_handle h d)).1

theorem observe_quiet {fs : dir_heap_state} {d : dh_dir_ref} {h : Nat}
    (hq : (fmap_lookup ((dh_lookup_dir fs d).getD default).dhd_observers h).getD [] = []) :
    dhops_observe_dir fs (.OD_handle h d) = (observed fs d h, []) := by
  simp [observed, dhops_observe_dir, hq]

theorem observed_quiet (fs : dir_heap_state) (d : dh_dir_ref) (h : Nat) :
    (fmap_lookup ((dh_lookup_dir (observed fs d h) d).getD default).dhd_observers h).getD [] = [] := by
  simp [observed, dhops_observe_dir, dh_lookup_dir, dh_update_dirs, fmap_update_option]

/-- one entry of the listing -/
theorem readdir_next {os pps dh d h L} (hl : Listing os pps dh d h L) {n : name} (hn : n ∈ L) :
    ∃ os' pps', some (.Value (.RV_bytes n), os') ∈ sibylOutcomes os (.OS_READDIR dh) ∧
      Listing os' pps' dh d h (L.erase n) := by
  obtain ⟨hsolo, hops, hdh, hq⟩ := hl
  let ppsB : per_process_state dh_dir_ref := { pps with pps_pid_run_state := .BLOCKED_CALL (.OS_READDIR dh) }
  let s1 : dh_os_state := { os with oss_pid_table := ⟨[(pid1, ppsB)]⟩ }
  let ppsN : per_process_state dh_dir_ref :=
    { ppsB with pps_dh_table := fmap_update pps.pps_dh_table (dh, ⟨d, .OD_handle h d, L.erase n, []⟩) }
  let ppsP : per_process_state dh_dir_ref := { ppsN with pps_pid_run_state := .PENDING_RETURN (.Value (.RV_bytes n)) }
  let s2 : dh_os_state := { s1 with oss_fs_state := observed os.oss_fs_state d h, oss_pid_table := ⟨[(pid1, ppsP)]⟩ }
  refine ⟨{ s2 with oss_pid_table := ⟨[(pid1, { ppsN with pps_pid_run_state := .RUNNING })]⟩ },
    { ppsN with pps_pid_run_state := .RUNNING }, ?_, ?_⟩
  · rw [mem_sibylOutcomes]
    refine ⟨s1, s2, ?_, ?_, ?_, ?_⟩
    · rw [trans_call hsolo]; simp [s1, ppsB]
    · rw [trans_tau (pps := ppsB) rfl rfl]
      simp only [List.mem_reverse, os_trans_pid_core, paths_of_ty_os_command, List.any_nil,
        Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command, os_readdir]
      have hobs : os.oss_env.env_ops.fops_observe_dir os.oss_fs_state (.OD_handle h d) =
          (observed os.oss_fs_state d h, []) := by rw [hops]; exact observe_quiet hq
      simp only [lookup_per_process_state, s1, ppsB, update_env_permissions_for_pid, fmap_lookup_single,
        Option.getD_some, hdh, hobs, List.foldl_nil]
      have hL : L ≠ [] := List.ne_nil_of_mem hn
      simp [hL, lookup_per_process_state, mem_removeDuplicates, finset_from_list, update_pending_return,
        update_run_state, s2, ppsN, ppsP]
      exact ⟨n, hn, by simp [hn, ppsB, s1, T_list_array.of_string]⟩
    · rw [(trans_return (pps := ppsP) rfl rfl).1]; simp
    · rw [(trans_return (pps := ppsP) rfl rfl).2]; simp [s2, ppsN, ppsP]
  · exact ⟨⟨rfl, rfl⟩, hops, by simp [ppsN], observed_quiet _ _ _⟩

/-- the end of the listing, once every entry was reported -/
theorem readdir_end {os pps dh d h} (hl : Listing os pps dh d h []) :
    ∃ os', some (.Value .RV_none, os') ∈ sibylOutcomes os (.OS_READDIR dh) := by
  obtain ⟨hsolo, hops, hdh, hq⟩ := hl
  let ppsB : per_process_state dh_dir_ref := { pps with pps_pid_run_state := .BLOCKED_CALL (.OS_READDIR dh) }
  let s1 : dh_os_state := { os with oss_pid_table := ⟨[(pid1, ppsB)]⟩ }
  let ppsP : per_process_state dh_dir_ref := { ppsB with pps_pid_run_state := .PENDING_RETURN (.Value .RV_none) }
  let s2 : dh_os_state := { s1 with oss_fs_state := observed os.oss_fs_state d h, oss_pid_table := ⟨[(pid1, ppsP)]⟩ }
  refine ⟨{ s2 with oss_pid_table := ⟨[(pid1, { ppsP with pps_pid_run_state := .RUNNING })]⟩ }, ?_⟩
  rw [mem_sibylOutcomes]
  refine ⟨s1, s2, ?_, ?_, ?_, ?_⟩
  · rw [trans_call hsolo]; simp [s1, ppsB]
  · rw [trans_tau (pps := ppsB) rfl rfl]
    simp only [List.mem_reverse, os_trans_pid_core, paths_of_ty_os_command, List.any_nil,
      Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command, os_readdir]
    have hobs : os.oss_env.env_ops.fops_observe_dir os.oss_fs_state (.OD_handle h d) =
        (observed os.oss_fs_state d h, []) := by rw [hops]; exact observe_quiet hq
    simp only [lookup_per_process_state, s1, ppsB, update_env_permissions_for_pid, fmap_lookup_single,
      Option.getD_some, hdh, hobs, List.foldl_nil]
    simp [finset_from_list, update_pending_return, update_run_state, s2, ppsP, ppsB, lookup_per_process_state]
    exact ⟨rfl, rfl, rfl⟩
  · rw [(trans_return (pps := ppsP) rfl rfl).1]; simp
  · rw [(trans_return (pps := ppsP) rfl rfl).2]; simp [s2, ppsP]

/-- `os` can list the directory as `L'`: each entry of `L'` in turn, then the end -/
inductive Lists (dh : ty_dh) : dh_os_state → List name → Prop
  | done {os os'} : some (.Value .RV_none, os') ∈ sibylOutcomes os (.OS_READDIR dh) → Lists dh os []
  | next {os os' n ns} : some (.Value (.RV_bytes n), os') ∈ sibylOutcomes os (.OS_READDIR dh) →
      Lists dh os' ns → Lists dh os (n :: ns)

/-- **Any order.** While the directory does not change, every order of the entries still to be
reported is a listing the port allows. -/
theorem getdents_any_order {dh d h} : ∀ {L' L : List name} {os pps}, Listing os pps dh d h L →
    L.Nodup → L'.Perm L → Lists dh os L'
  | [], L, os, pps, hl, _, hp => by
    rw [List.perm_nil.mp hp.symm] at hl
    obtain ⟨os', h'⟩ := readdir_end hl
    exact .done h'
  | n :: ns, L, os, pps, hl, hnd, hp => by
    have hn : n ∈ L := hp.subset (List.mem_cons_self ..)
    obtain ⟨os', pps', hstep, hl'⟩ := readdir_next hl hn
    refine .next hstep (getdents_any_order hl' (hnd.erase n) ?_)
    exact (List.Perm.cons_inv (hp.trans (List.perm_cons_erase hn)))

/-- `getdents64` starts a listing with the port's `create_dh`: `.`, `..` and the entries of the
directory are then to be reported. -/
theorem listing_create {os : dh_os_state} {pps} (hs : Solo os pps) (hops : os.oss_env.env_ops = dir_heap_ops)
    (d : dh_dir_ref) :
    ∃ pps' h, Listing (create_dh dir_heap_ops pid1 d os).1 pps' (create_dh dir_heap_ops pid1 d os).2 d h
      (lstr "." :: lstr ".." ::
        (dhops_readdir (observed (dhops_observe_dir_register os.oss_fs_state d).1 d
          (match (dhops_observe_dir_register os.oss_fs_state d).2 with | .OD_handle h _ => h)) d).2) := by
  obtain ⟨htab, hrun⟩ := hs
  simp only [create_dh, rewind_dhs, dir_heap_ops]
  generalize hreg : dhops_observe_dir_register os.oss_fs_state d = r
  obtain ⟨fs', oh⟩ := r
  have hoh : ∃ h, oh = .OD_handle h d := by
    simp only [dhops_observe_dir_register, Prod.mk.injEq] at hreg; exact ⟨_, hreg.2.symm⟩
  obtain ⟨h, rfl⟩ := hoh
  have hq : (fmap_lookup ((dh_lookup_dir fs' d).getD default).dhd_observers h).getD [] = [] := by
    simp only [dhops_observe_dir_register, Prod.mk.injEq, ty_od_handle.OD_handle.injEq, and_true] at hreg
    obtain ⟨rfl, rfl⟩ := hreg
    simp [dh_lookup_dir, dh_update_dirs, fmap_update_option]
  simp only [observe_quiet hq]
  refine ⟨{ pps with pps_dh_table := fmap_update pps.pps_dh_table (get_smallest_free_dh pid1 os,
      ⟨d, .OD_handle h d, lstr "." :: lstr ".." :: (dhops_readdir (observed fs' d h) d).2, []⟩) },
    h, ⟨⟨?_, hrun⟩, hops, ?_, hq⟩⟩
  · simp [lookup_per_process_state, htab]
  · simp

end RV64.User.Env
