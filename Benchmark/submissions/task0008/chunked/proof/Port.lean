import RISCV.User.Env.Task

/-!
# `open("in", O_RDONLY)` in the port

Whatever the file tree, every outcome SibylFS allows for the `open` of the two programs is a
special outcome, an error, or the success that `create_fd` makes: the file descriptor 3 (the
smallest free one, after the standard streams), an open file description `FID 1` at offset 0,
opened with the flags of `O_RDONLY`, for some entry (a file or a directory) and some file system
state (`open_outcomes`). Nothing here depends on the file tree: only the tables of the initial
state matter.
-/

namespace RV64.User.Env.Sibyl

/-! ## Normal outcomes of a bind -/

section
variable {ι α β : Type}

theorem normal_of_bind {m : fsmonad ι α} {f : α → fsmonad ι β} {s s' : ι} {y : β}
    (h : .Normal_state s' y ∈ run_fsmonad (m >>= f) s) :
    ∃ s1 x, .Normal_state s1 x ∈ run_fsmonad m s ∧ .Normal_state s' y ∈ run_fsmonad (f x) s1 := by
  rw [mem_run_bind] at h
  obtain ⟨x, hx, hy⟩ := h
  cases x with
  | Normal_state s1 x => exact ⟨s1, x, hx, hy⟩
  | Error_state _ _ => simp [fsm_bind_process_single_state] at hy
  | Special_state _ _ => simp [fsm_bind_process_single_state] at hy

end

/-! ## The flags of an open file -/

/-- the flags SibylFS decodes from `O_RDONLY` on Linux -/
def rdFlags : Finset open_flag := linux_arch.arch_open_flags_of_int 0

theorem rdFlags_trunc : finset_mem open_flag.O_TRUNC rdFlags = false := by decide
theorem rdFlags_rd : finset_mem open_flag.O_RDONLY rdFlags = true := by decide

theorem core_flags {env : environment δ φ ι} (harch : env.env_arch = .ARCH_LINUX)
    {rpath : res_name δ φ} {s s' : ι} {ent : entry δ φ} {fl : Finset open_flag}
    (h : .Normal_state s' (ent, fl) ∈ run_fsmonad (fsop_open_core env rpath 0 none) s) :
    fl = rdFlags := by
  unfold fsop_open_core at h
  obtain ⟨s1, e1, _, h⟩ := normal_of_bind h
  obtain ⟨s2, ⟨e2, f2⟩, h2, h⟩ := normal_of_bind h
  simp only [run_fsm_return, List.mem_singleton, monad_state.Normal_state.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  unfold fsop_open_core_truncate at h2
  obtain ⟨s3, x3, _, h2⟩ := normal_of_bind h2
  have ha : architecture_of_ty_arch env.env_arch = linux_arch := by rw [harch]; rfl
  simp only [ha] at h2
  rw [show linux_arch.arch_open_flags_of_int 0 = rdFlags from rfl, rdFlags_trunc] at h2
  simp only [Bool.false_eq_true, if_false, run_fsm_return, List.mem_singleton,
    monad_state.Normal_state.injEq, Prod.mk.injEq] at h2
  exact h2.2.2

theorem fsop_open_flags {env : environment δ φ ι} (harch : env.env_arch = .ARCH_LINUX)
    {rpath : res_name δ φ} {s s' : ι} {ent : entry δ φ} {fl : Finset open_flag}
    (h : .Normal_state s' (ent, fl) ∈ run_fsmonad (fsop_open env rpath 0 none) s) :
    fl = rdFlags := by
  unfold fsop_open at h
  obtain ⟨s1, x1, _, h⟩ := normal_of_bind h
  obtain ⟨s2, x2, _, h⟩ := normal_of_bind h
  obtain ⟨s3, x3, _, h⟩ := normal_of_bind h
  exact core_flags harch h


end RV64.User.Env.Sibyl

namespace RV64.User.Env

open Sibyl

/-! ## The tables of the initial state -/

/-- the state the initial world starts from, before the file tree is built -/
def I0 : dh_os_state := dh_init_state .ARCH_LINUX true

/-- process 1 in the initial state -/
def pps0 : per_process_state dh_dir_ref := lookup_per_process_state I0 pid1

/-- the tables of `os` are those of the initial state; its file system may be any -/
structure InitTables (os : dh_os_state) : Prop where
  pid : os.oss_pid_table = I0.oss_pid_table
  fid : os.oss_fid_table = I0.oss_fid_table
  env : os.oss_env = I0.oss_env

theorem I0_pid : I0.oss_pid_table = ⟨[(pid1, pps0)]⟩ := rfl
theorem pps0_running : pps0.pps_pid_run_state = .RUNNING := rfl

theorem InitTables.solo {os : dh_os_state} (h : InitTables os) : Solo os pps0 :=
  ⟨by rw [h.pid]; rfl, rfl⟩

/-- the path `in` -/
def inPath : ByteSeq := [105, 110]

/-- the `open` of the two programs, as SibylFS sees it -/
def openCmd : ty_os_command := .OS_OPEN (.CS_Some inPath) 0 none

/-- process 1 after the `open`: fd 3 is `FID 1` -/
def pps3 : per_process_state dh_dir_ref :=
  { pps0 with pps_fd_table := fmap_update pps0.pps_fd_table (.FD 3, { fds_fid := .FID 1, fds_FD_CLOEXEC := false }) }

/-- the open file description of the `open`: entry `ent` at offset 0, for reading -/
def fst0 (ent : entry dh_dir_ref dh_file_ref) : fid_state dh_dir_ref dh_file_ref :=
  { fids_offset := 0, fids_entry := ent, fids_oflags := rdFlags, fids_open_or_closed := .FID_OPEN }

/-- the state after an `open` that succeeded with the entry `ent` and file system `fs` -/
def opened (os : dh_os_state) (ent : entry dh_dir_ref dh_file_ref) (fs : dir_heap_state) : dh_os_state :=
  { os with oss_fs_state := fs, oss_pid_table := ⟨[(pid1, pps3)]⟩,
            oss_fid_table := fmap_update I0.oss_fid_table (.FID 1, fst0 ent) }

theorem fd3_eq : smallest_free_nat (fun n => !fmap_in_dom (ty_fd.FD n) pps0.pps_fd_table) 0
    (fmap_size pps0.pps_fd_table) = 3 := by
  have hs : fmap_size pps0.pps_fd_table = 3 := rfl
  rw [hs, smallest_free_nat, if_neg (by decide), smallest_free_nat, if_neg (by decide), smallest_free_nat,
    if_neg (by decide), smallest_free_nat, if_pos (by decide)]

/-! ## The outcomes of the `open` -/

theorem open_outcomes {os : dh_os_state} (h : InitTables os)
    {x : Option (error_or_value ret_value × dh_os_state)} (hx : x ∈ sibylOutcomes os openCmd) :
    x = none ∨ (∃ e os1, x = some (.Error e, os1)) ∨
      ∃ ent fs1, x = some (.Value (.RV_num 3), opened os ent fs1) := by
  rcases x with _ | ⟨ev, s3⟩
  · exact Or.inl rfl
  right
  obtain ⟨s1, s2, h1, h2, h3, h4⟩ := mem_sibylOutcomes.mp hx
  rw [trans_call h.solo] at h1
  simp only [List.mem_singleton, os_state_or_special.OS_normal.injEq] at h1
  subst h1
  rw [trans_tau rfl rfl] at h2
  rw [List.mem_reverse] at h2
  simp only [os_trans_pid_core] at h2
  have hc : ((paths_of_ty_os_command openCmd).any path_starts_with_exactly_two_slashes &&
      !(architecture_of_ty_arch os.oss_env.env_arch).arch_abs_path_slash_slash) = false := by
    rw [h.env]; decide
  rw [hc, if_neg (by simp)] at h2
  simp only [os_run_os_command, openCmd, os_open, mem_finset_image] at h2
  obtain ⟨y, hy, hys⟩ := h2
  rcases y with ⟨fs1, ⟨ent, fl⟩⟩ | ⟨fs1, e⟩ | ⟨sp, msg⟩
  · -- success
    have hfl := fsop_open_flags (by simp only [update_env_permissions_for_pid]; rw [h.env]; rfl) hy
    subst hfl
    obtain ⟨tp, tf, te⟩ := h
    cases os
    simp only at tp tf te
    subst tp tf te
    clear hx hc hy
    simp only [os_state_or_special.OS_normal.injEq, create_fd, lookup_per_process_state,
      fmap_lookup_single, Option.getD_some, fmap_update_single] at hys
    have e1 : ∀ S : dh_os_state, S.oss_pid_table = ⟨[(pid1, { pps0 with pps_pid_run_state := .BLOCKED_CALL openCmd })]⟩ →
        get_smallest_free_fd pid1 S = .FD 3 := by
      intro S hS; simp only [get_smallest_free_fd, lookup_per_process_state, hS, fmap_lookup_single, Option.getD_some]; rw [fd3_eq]
    have e2 : ∀ (S : dh_os_state), S.oss_fid_table = I0.oss_fid_table → get_free_fid S = .FID 1 := by
      intro S hS; unfold get_free_fid; rw [hS]; rfl
    rw [e1 _ rfl] at hys
    simp only [e2] at hys
    simp only [dest_FD] at hys
    subst hys
    simp [dh_allowed_results_for_pid, allowed_results_for_pid, finset_singleton] at h3
    subst h3
    simp [dh_trans, os_trans, os_trans_pid, lookup_per_process_state, update_run_state,
      finset_bigunion_image, os_trans_pcreate_destroy, os_trans_tau, finset_union, finset_singleton,
      finset_empty] at h4
    subst h4
    refine Or.inr ⟨ent, fs1, ?_⟩
    rw [show finset_mem open_flag.O_CLOEXEC rdFlags = false by decide]
    rfl
  · -- error
    clear hx hc hy
    simp only [os_state_or_special.OS_normal.injEq] at hys
    subst hys
    simp [dh_allowed_results_for_pid, allowed_results_for_pid, finset_singleton,
      update_pending_return_and_fs_state, lookup_per_process_state] at h3
    subst h3
    exact Or.inl ⟨e, s3, rfl⟩
  · cases hys
/-! ## `close`, and `read` of a directory -/

theorem sibylOutcomes_close {os : dh_os_state} {pps : per_process_state dh_dir_ref} (h : Solo os pps)
    {fd : Nat} {fds : fd_state} (hfd : fmap_lookup pps.pps_fd_table (.FD fd) = some fds) :
    sibylOutcomes os (.OS_CLOSE (.FD fd)) =
      [some (.Value .RV_none, { os with oss_pid_table :=
        ⟨[(pid1, { pps with pps_fd_table := fmap_remove pps.pps_fd_table (.FD fd) })]⟩ })] := by
  unfold sibylOutcomes
  rw [trans_call h]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau rfl rfl]
  simp only [os_trans_pid_core, paths_of_ty_os_command, List.any_nil,
    Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command, os_close, lookup_per_process_state,
    fmap_lookup_single, Option.getD_some, hfd, fmap_update_single]
  simp only [finset_singleton, List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  obtain ⟨hal, hret⟩ := trans_return (os := { os with oss_pid_table := ⟨[(pid1, { pps with
    pps_pid_run_state := .PENDING_RETURN (.Value .RV_none),
    pps_fd_table := fmap_remove pps.pps_fd_table (.FD fd) })]⟩ }) rfl rfl
  rw [hal, List.flatMap_singleton, hret]
  simp only [List.filterMap_cons, List.filterMap_nil]
  rw [← h.running]


theorem run_pread_dir {env : dh_environment} (harch : env.env_arch = .ARCH_LINUX) {fs : dir_heap_state}
    {d : dh_dir_ref} {len o : Nat} :
    run_fsmonad (fsop_pread env (.Dir_ref_entry d) len (Int.ofNat o)) fs = [.Error_state fs .EISDIR] := by
  have ha : architecture_of_ty_arch env.env_arch = linux_arch := by rw [harch]; rfl
  unfold fsop_pread fsop_pread_checks
  simp only [ha]
  rfl


theorem sibylOutcomes_read_dir {os : dh_os_state} {pps : per_process_state dh_dir_ref} (h : Solo os pps)
    (harch : os.oss_env.env_arch = .ARCH_LINUX)
    {fd : Nat} {fds : fd_state} (hfd : fmap_lookup pps.pps_fd_table (.FD fd) = some fds)
    {fst : fid_state dh_dir_ref dh_file_ref} (hfid : fmap_lookup os.oss_fid_table fds.fds_fid = some fst)
    {d : dh_dir_ref} (hent : fst.fids_entry = .Dir_ref_entry d) (hr : Readable fst) (len : Nat) :
    sibylOutcomes os (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd) len)) = [some (.Error .EISDIR, os)] := by
  unfold sibylOutcomes
  rw [trans_call h]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau rfl rfl]
  have hl : ∀ q : per_process_state dh_dir_ref, q.pps_fd_table = pps.pps_fd_table →
      lookup_fid_of_fd { os with oss_pid_table := ⟨[(pid1, q)]⟩ } pid1 (.FD fd) =
      some (fds.fds_fid, fst) := by
    intro q hq
    simp [lookup_fid_of_fd, lookup_per_process_state, hq, hfd, hfid]
  simp only [os_trans_pid_core, paths_of_ty_os_command, paths_of_ty_os_ext_command, List.any_nil,
    Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command, os_read]
  rw [hl { pps with pps_pid_run_state := .BLOCKED_CALL (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd) len)) } rfl]
  simp only
  simp only [show (finset_mem open_flag.O_RDONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true from hr,
    Bool.true_or, Bool.not_true, Bool.false_eq_true, if_false, hent]
  rw [run_pread_dir (by simp only [update_env_permissions_for_pid]; exact harch)]
  simp only [finset_image, List.map_cons, List.map_nil, os_determinise, finset_is_empty, finset_any, List.any_cons, List.any_nil]
  simp [update_pending_return_and_fs_state, lookup_per_process_state, get_run_state]
  obtain ⟨hal, hret⟩ := trans_return (os := { os with oss_pid_table := ⟨[(pid1, { pps with
    pps_pid_run_state := .PENDING_RETURN (.Error .EISDIR) })]⟩ }) rfl rfl
  rw [hal, List.flatMap_singleton, hret]
  simp only [List.filterMap_cons, List.filterMap_nil]
  obtain ⟨ht, hrun⟩ := h
  rw [← hrun]
  cases os; cases ht; rfl

end RV64.User.Env
