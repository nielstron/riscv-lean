import RISCV.User.Env.Sibyl.Operations

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_fs_spec.lem_cppo`, modules `Os_operations` (lines 4502-5353) and
`Os_transition_system` (lines 5367-5752), with `-D aspect_perms`. ISC license; see `Prelude.lean`
for the notice.
-/

/-!
# OS-level operations and the OS transition system

Operations that interact with the OS through file descriptors and directory handles (`open`,
`close`, `read`, `write`, `lseek`, `opendir`/`readdir`/..., `umask`, `chdir`), and the labelled
transition system `os_trans` over `ty_os_state`.

**Translation notes.**
* Lem `failwith` in `lookup_per_process_state` (unknown pid) and in `fromJust` on the root
  directory: these are unreachable under SibylFS's invariants (callers check the pid first; the
  file system always has a root). Lean functions are total, so we return a `default` value there,
  which needs `[Inhabited δ]`. Every other Lem `failwith` site becomes an `OS_special Impossible`
  outcome, so a broken invariant shows up as "unsupported" rather than a wrong verdict.
* `lookup_fid_of_fd` fails in Lem when an fd names a fid missing from the fid table (invariant:
  never). We return `none` there (EBADF); noted at the definition.
* `foldl1` in `os_determinise` is only called on a non-empty list; we match on the list.
-/

namespace RV64.User.Env.Sibyl

open open_flag error monad_special_state ty_pps_pid_run_state

section
variable {δ φ ι : Type} [Inhabited δ]

instance : Inhabited (per_process_state δ) :=
  ⟨{ pps_cwd := default, pps_fd_table := fmap_empty (), pps_dh_table := fmap_empty (),
     pps_pid_run_state := .RUNNING, pps_file_creation_mask := default,
     pps_effective_uid := default, pps_real_uid := default, pps_saved_uid := default,
     pps_effective_gid := default, pps_real_gid := default, pps_saved_gid := default }⟩

/-! ## Auxiliary functions -/

/-- Lem fails hard if the process does not exist; preceding checks guarantee that this won't
happen. We return `default` instead (see module doc). -/
-- SibylFS t_fs_spec.lem_cppo:4526
def lookup_per_process_state (s0 : ty_os_state δ φ ι) (pid : ty_pid) : per_process_state δ :=
  (fmap_lookup s0.oss_pid_table pid).getD default

/-- [lookup_fid_of_fd s0 pid fd] looks up the [fid] and its state for file-descriptor [fd] of
process [pid] in state [s0]. If no such file-descriptor exists, [none] is returned. (Lem fails
if the fid is missing from the fid table, "impossible: 1601"; we return `none`.) -/
-- SibylFS t_fs_spec.lem_cppo:4543
def lookup_fid_of_fd (s0 : ty_os_state δ φ ι) (pid : ty_pid) (fd : ty_fd) :
    Option (ty_fid × fid_state δ φ) :=
  let pps := lookup_per_process_state s0 pid
  match fmap_lookup pps.pps_fd_table fd with
  | none => none
  | some fd_st =>
    let fid := fd_st.fds_fid
    match fmap_lookup s0.oss_fid_table fid with
    | none => none
    | some fid_st => some (fid, fid_st)

-- SibylFS t_fs_spec.lem_cppo:4563
def get_run_state (s0 : ty_os_state δ φ ι) (pid : ty_pid) : ty_pps_pid_run_state :=
  (lookup_per_process_state s0 pid).pps_pid_run_state

-- SibylFS t_fs_spec.lem_cppo:4576
def update_run_state (s0 : ty_os_state δ φ ι) (pid : ty_pid) (rs : ty_pps_pid_run_state) :
    ty_os_state δ φ ι :=
  let ppstate := lookup_per_process_state s0 pid
  let ppstate' := { ppstate with pps_pid_run_state := rs }
  { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, ppstate') }

-- SibylFS t_fs_spec.lem_cppo:4589
def update_pending_return (s0 : ty_os_state δ φ ι) (pid : ty_pid) (ev : error_or_value ret_value) :
    ty_os_state δ φ ι :=
  update_run_state s0 pid (PENDING_RETURN ev)

-- SibylFS t_fs_spec.lem_cppo:4602
def update_pending_return_and_fs_state (s0 : ty_os_state δ φ ι) (pid : ty_pid)
    (ev : error_or_value ret_value) (fs_state : ι) : ty_os_state δ φ ι :=
  let ppstate := lookup_per_process_state s0 pid
  let ppstate' := { ppstate with pps_pid_run_state := PENDING_RETURN ev }
  { s0 with oss_fs_state := fs_state, oss_pid_table := fmap_update s0.oss_pid_table (pid, ppstate') }

/-! ## create_fd -/

/-- [smallest_free_nat p current max] finds the smallest number between [current] (including) and
[max] (excluding) that satisfies [p]. If no such number exists [max] is returned. -/
-- SibylFS t_fs_spec.lem_cppo:4617
def smallest_free_nat (p : Nat → Bool) (current_num max_num : Nat) : Nat :=
  if p current_num || current_num ≥ max_num then current_num
  else smallest_free_nat p (current_num + 1) max_num
termination_by max_num - current_num
decreasing_by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at *
  omega

/-- Posix specifies that always the smallest free fd is used. -/
-- SibylFS t_fs_spec.lem_cppo:4630
def get_smallest_free_fd (pid : ty_pid) (s0 : ty_os_state δ φ ι) : ty_fd :=
  let pps := lookup_per_process_state s0 pid
  let fdt := pps.pps_fd_table
  let free_check (n : Nat) := !(fmap_in_dom (ty_fd.FD n) fdt)
  .FD (smallest_free_nat free_check 0 (fmap_size fdt))

/-- In contrast to fds, we don't care which free fid is returned (max + 1). -/
-- SibylFS t_fs_spec.lem_cppo:4644
def get_free_fid (s0 : ty_os_state δ φ ι) : ty_fid :=
  .FID (fmap_fold (fun fid _ m => let k := dest_FID fid; if k ≥ m then k + 1 else m)
    s0.oss_fid_table 0)

-- SibylFS t_fs_spec.lem_cppo:4662
def create_fd (_ops : fs_ops δ φ ι) (pid : ty_pid) (ent : entry δ φ) (oflags : Finset open_flag)
    (s0 : ty_os_state δ φ ι) : ty_os_state δ φ ι × ty_fd × ty_fid :=
  -- get free fd and fid
  let new_fd := get_smallest_free_fd pid s0
  let new_fid := get_free_fid s0
  -- get initial states for them
  let fd_state : fd_state := { fds_fid := new_fid, fds_FD_CLOEXEC := finset_mem O_CLOEXEC oflags }
  let fid_state : fid_state δ φ :=
    { fids_offset := 0, fids_entry := ent, fids_oflags := oflags, fids_open_or_closed := .FID_OPEN }
  -- store it
  let pps := lookup_per_process_state s0 pid
  let pps := { pps with pps_fd_table := fmap_update pps.pps_fd_table (new_fd, fd_state) }
  let s0 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, pps) }
  let s0 := { s0 with oss_fid_table := fmap_update s0.oss_fid_table (new_fid, fid_state) }
  (s0, new_fd, new_fid)

/-! ## create_dh -/

/-- For predictability in testing traces, always the smallest free dir-handle (from 1). -/
-- SibylFS t_fs_spec.lem_cppo:4693
def get_smallest_free_dh (pid : ty_pid) (s0 : ty_os_state δ φ ι) : ty_dh :=
  let pps := lookup_per_process_state s0 pid
  let dht := pps.pps_dh_table
  let free_check (n : Nat) := !(fmap_in_dom (ty_dh.DH n) dht)
  .DH (smallest_free_nat free_check 1 (fmap_size dht + 1))

/-- [rewind_dhs ops dhs fs0] rewinds directory handle state [dhs] in fs-state [fs0]. -/
-- SibylFS t_fs_spec.lem_cppo:4709
def rewind_dhs (ops : fs_ops δ φ ι) (dhs : dh_state δ) (fs_st : ι) : dh_state δ × ι :=
  -- reset the observer
  let (fs_st', _) := ops.fops_observe_dir fs_st dhs.dhs_observe_handle
  -- reset the dh_state
  let (fs_st'', current_entries) := ops.fops_readdir fs_st' dhs.dhs_dir_ref
  let dhs' := { dhs with dhs_must_report := lstr "." :: lstr ".." :: current_entries,
                         dhs_may_report := [] }
  (dhs', fs_st'')

/-- Lem stores `fs_st'` (not the `fs_st''` returned by `rewind_dhs`) in the new state; kept. -/
-- SibylFS t_fs_spec.lem_cppo:4727
def create_dh (ops : fs_ops δ φ ι) (pid : ty_pid) (d0_ref : δ) (s0 : ty_os_state δ φ ι) :
    ty_os_state δ φ ι × ty_dh :=
  let new_dh := get_smallest_free_dh pid s0
  -- start observing the directory
  let (fs_st', oh) := ops.fops_observe_dir_register s0.oss_fs_state d0_ref
  let (dh_st, _fs_st'') := rewind_dhs ops
    { dhs_dir_ref := d0_ref, dhs_observe_handle := oh, dhs_must_report := [], dhs_may_report := [] }
    fs_st'
  let pps := lookup_per_process_state s0 pid
  let pps := { pps with pps_dh_table := fmap_update pps.pps_dh_table (new_dh, dh_st) }
  let s0 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, pps), oss_fs_state := fs_st' }
  (s0, new_dh)

/-! ## os_close -/

/-- FIXME (SibylFS) os_close is a complete hack currently - just to get open tests to go
through. (The fid is not removed from the fid table.) -/
-- SibylFS t_fs_spec.lem_cppo:4759
def os_close (_env : environment δ φ ι) (pid : ty_pid) (fd : ty_fd) (s0 : ty_os_state δ φ ι) :
    Finset (os_state_or_special δ φ ι) :=
  let ppstate := lookup_per_process_state s0 pid
  -- check that fd is valid
  match fmap_lookup ppstate.pps_fd_table fd with
  | none =>
    let ppstate := { ppstate with pps_pid_run_state := PENDING_RETURN (.Error EBADF) }
    let s0 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, ppstate) }
    finset_singleton (.OS_normal s0)
  | some _ =>
    let ppstate := { ppstate with pps_pid_run_state := PENDING_RETURN (.Value .RV_none) }
    let new_fdt := fmap_remove ppstate.pps_fd_table fd
    let ppstate := { ppstate with pps_fd_table := new_fdt }
    let s0 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, ppstate) }
    finset_singleton (.OS_normal s0)

/-! ## os_open -/

-- SibylFS t_fs_spec.lem_cppo:4787
def os_open (env : environment δ φ ι) (pid : ty_pid) (rpath : res_name δ φ)
    (oflag : int_open_flags) (mode_opt : Option file_perm) (s0 : ty_os_state δ φ ι) :
    Finset (os_state_or_special δ φ ι) :=
  -- run fs-level open
  let rs := run_fsmonad (fsop_open env rpath oflag mode_opt) s0.oss_fs_state
  let process_fs_result : monad_state ι (entry δ φ × Finset open_flag) → os_state_or_special δ φ ι
    | .Special_state ss msg => .OS_special ss msg  -- just forward special results
    | .Error_state fs_st e =>
      -- forward the error and fs_state (which should not have been changed, though)
      .OS_normal (update_pending_return_and_fs_state s0 pid (.Error e) fs_st)
    | .Normal_state fs_st (ent, oflags) =>
      -- for a normal result, create a corresponding fd and return it
      let s0 := { s0 with oss_fs_state := fs_st }
      let (s0, fd, _fid) := create_fd env.env_ops pid ent oflags s0
      let ppstate := lookup_per_process_state s0 pid
      let ev := error_or_value.Value (ret_value.RV_num (dest_FD fd))
      let ppstate' := { ppstate with pps_pid_run_state := PENDING_RETURN ev }
      let s0 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, ppstate') }
      .OS_normal s0
  finset_image process_fs_result rs

/-! ## os_read -/

-- SibylFS t_fs_spec.lem_cppo:4849
def os_read (env : environment δ φ ι) (pid : ty_pid) (fd : ty_fd) (sz : size_t)
    (ofsopt : Option off_t) (s0 : ty_os_state δ φ ι) : Finset (os_state_or_special δ φ ι) :=
  match lookup_fid_of_fd s0 pid fd with
  | none => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EBADF)))
    -- posix/read.md EBADF:1
  | some (fid, fid_st) =>
    -- check that fid is open for reading
    let oflags := fid_st.fids_oflags
    let can_read :=
      (finset_mem O_RDONLY oflags || finset_mem O_RDWR oflags) ||
      (is_freebsd_arch env && finset_mem O_EXEC oflags)  -- freebsd non-posix behaviour?
    if !can_read then
      finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EBADF)))
      -- posix/read.md EBADF:1
    else
      let rs :=
        let ofs : off_t := match ofsopt with | none => Int.ofNat fid_st.fids_offset | some ofs => ofs
        run_fsmonad (fsop_pread env fid_st.fids_entry sz ofs) s0.oss_fs_state
      let process_fs_result : monad_state ι ret_value → os_state_or_special δ φ ι
        | .Special_state ss msg => .OS_special ss msg
        | .Error_state fs_st e => .OS_normal (update_pending_return_and_fs_state s0 pid (.Error e) fs_st)
        | .Normal_state fs_st (.RV_bytes bs) =>
          let s0 := update_pending_return_and_fs_state s0 pid (.Value (.RV_bytes bs)) fs_st
          -- update fids_offset with bytes read, but only if we model read (no offset given)
          let fid_st := match ofsopt with
            | some _ => fid_st
            | none => { fid_st with fids_offset := fid_st.fids_offset + T_list_array.dim bs }
          let s0 := { s0 with oss_fid_table := fmap_update s0.oss_fid_table (fid, fid_st) }
          .OS_normal s0
        | .Normal_state _ _ =>
          .OS_special Impossible "os_read: impossible, value from fsop_read is RV_bytes"
      finset_image process_fs_result rs

/-! ## os_write -/

-- SibylFS t_fs_spec.lem_cppo:4909
def os_write (env : environment δ φ ι) (pid : ty_pid) (fd : ty_fd) (bs : ty_bytes) (sz : size_t)
    (ofsopt : Option off_t) (s0 : ty_os_state δ φ ι) : Finset (os_state_or_special δ φ ι) :=
  match lookup_fid_of_fd s0 pid fd with
  | none => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EBADF)))
    -- posix/write.md EBADF:1
  | some (fid, fid_st) =>
    let oflags := fid_st.fids_oflags
    if !(finset_mem O_WRONLY oflags || finset_mem O_RDWR oflags) then
      finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EBADF)))
      -- posix/write.md EBADF:1
    else if finset_mem O_APPEND oflags &&
        (match ofsopt with | some ofs => ofs < 0 | none => false) then
      -- handle pwrite with append and negative offset
      finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EINVAL)))
    else
      -- compute offset
      let ofs : off_t :=
        if !(finset_mem O_APPEND oflags) then
          match ofsopt with | some ofs => ofs | none => Int.ofNat fid_st.fids_offset
        else -- jump to very end of file
          match fid_st.fids_entry with
          | .Dir_ref_entry _ => Int.ofNat fid_st.fids_offset  -- will fail anyhow
          | .File_ref_entry i0_ref => Int.ofNat (file_get_size env.env_ops s0.oss_fs_state i0_ref)
      -- execute fs-level operation
      let rs := run_fsmonad (fsop_pwrite env.env_ops fid_st.fids_entry bs sz ofs) s0.oss_fs_state
      let process_fs_result : monad_state ι ret_value → os_state_or_special δ φ ι
        | .Special_state ss msg => .OS_special ss msg
        | .Error_state fs_st e => .OS_normal (update_pending_return_and_fs_state s0 pid (.Error e) fs_st)
        | .Normal_state fs_st (.RV_num len_written) =>
          let s0 := update_pending_return_and_fs_state s0 pid (.Value (.RV_num len_written)) fs_st
          -- update fids_offset with bytes written, but only if we model write (no offset given)
          let fid_st := match ofsopt with
            | some _ => fid_st
            | none => { fid_st with fids_offset := ofs.toNat + len_written }
          let s0 := { s0 with oss_fid_table := fmap_update s0.oss_fid_table (fid, fid_st) }
          .OS_normal s0
        | .Normal_state _ _ =>
          .OS_special Impossible "os_write: impossible, value from fsop_write is RV_num"
      finset_image process_fs_result rs

/-! ## os_lseek -/

open seek_command in
-- SibylFS t_fs_spec.lem_cppo:4976
def os_lseek (env : environment δ φ ι) (pid : ty_pid) (fd : ty_fd) (ofs : off_t)
    (int_command : int_seek_command) (s0 : ty_os_state δ φ ι) : Finset (os_state_or_special δ φ ι) :=
  -- check fid
  let fid_eov : error_or_value (ty_fid × fid_state δ φ) :=
    match lookup_fid_of_fd s0 pid fd with
    | none => .Error EBADF  -- posix/lseek.md EBADF:1
    | some (fid, fid_st) => .Value (fid, fid_st)
  -- check int_command
  let seek_c_eov : error_or_value seek_command :=
    let arch := architecture_of_ty_arch env.env_arch
    match arch.arch_seek_command_of_int int_command with
    | none => .Error EINVAL  -- posix/lseek.md EINVAL:1
    | some seek_c => .Value seek_c
  -- raise errors of fd and int_command
  match fid_eov, seek_c_eov with
  | .Error e1, .Error e2 =>
    finset_from_list [.OS_normal (update_pending_return s0 pid (.Error e1)),
                      .OS_normal (update_pending_return s0 pid (.Error e2))]
  | .Error e1, .Value _ => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error e1)))
  | .Value _, .Error e2 => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error e2)))
  | .Value (fid, fid_st), .Value seek_c =>
    if seek_c == SEEK_DATA || seek_c == SEEK_HOLE then
      finset_singleton (.OS_special FIXME "lseek: SEEK_DATA and SEEK_HOLE are unsupported by this spec")
    else
      -- compute new offset (SEEK_DATA/SEEK_HOLE: Lem failwith, excluded just above)
      let new_ofs_o_e : error_or_value off_t :=
        match seek_c with
        | SEEK_SET => .Value ofs
        | SEEK_CUR => .Value (Int.ofNat fid_st.fids_offset + ofs)
        | SEEK_END =>
          match fid_st.fids_entry with
          | .Dir_ref_entry _ => .Error EOVERFLOW
          | .File_ref_entry i0_ref =>
            .Value (Int.ofNat (file_get_size env.env_ops s0.oss_fs_state i0_ref) + ofs)
        | SEEK_DATA | SEEK_HOLE => .Error EINVAL  -- unreachable
      match new_ofs_o_e with
      | .Error e => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error e)))
      | .Value new_ofs =>
        if new_ofs < 0 then
          finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EINVAL)))
          -- posix/lseek.md EINVAL:2
        else
          let new_ofs_nat := new_ofs.toNat
          let s1 := update_pending_return s0 pid (.Value (.RV_num new_ofs_nat))
          let fid_st := { fid_st with fids_offset := new_ofs_nat }
          let s2 := { s1 with oss_fid_table := fmap_update s0.oss_fid_table (fid, fid_st) }
          finset_singleton (.OS_normal s2)

/-! ## os_add_user_to_group -/

-- SibylFS t_fs_spec.lem_cppo:5048
def os_add_user_to_group (pid : ty_pid) (u : uid) (g : gid) (s0 : ty_os_state δ φ ι) :
    Finset (os_state_or_special δ φ ι) :=
  let s0 := add_uid_to_gid s0 u g
  let s0 := update_pending_return s0 pid (.Value .RV_none)
  finset_singleton (.OS_normal s0)

/-! ## os_umask -/

-- SibylFS t_fs_spec.lem_cppo:5066
def os_umask (pid : ty_pid) (new_mask : file_perm) (s0 : ty_os_state δ φ ι) :
    Finset (os_state_or_special δ φ ι) :=
  let ppstate := lookup_per_process_state s0 pid
  let old_mask := ppstate.pps_file_creation_mask
  let ppstate' := { ppstate with pps_file_creation_mask := new_mask,
                                 pps_pid_run_state := PENDING_RETURN (.Value (.RV_file_perm old_mask)) }
  let s0' := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, ppstate') }
  finset_singleton (.OS_normal s0')

/-! ## os_chdir -/

-- SibylFS t_fs_spec.lem_cppo:5086
def os_chdir (env : environment δ φ ι) (pid : ty_pid) (path : res_name δ φ)
    (s0 : ty_os_state δ φ ι) : Finset (os_state_or_special δ φ ι) :=
  let (cwd'_opt, ret) : Option δ × error_or_value ret_value :=
    match path with
    | .RN_error e _ => (none, .Error e)
    | .RN_none .. => (none, .Error ENOENT)
    | .RN_file .. => (none, .Error ENOTDIR)
    | .RN_dir d0_ref _ =>
      let perm_checks := env.env_prms.cp_has_dir_search_permission s0.oss_fs_state d0_ref
      if perm_checks then (some d0_ref, .Value .RV_none) else (none, .Error EACCES)
  let ppstate := lookup_per_process_state s0 pid
  let new_cwd := cwd'_opt.getD ppstate.pps_cwd
  let ppstate' := { ppstate with pps_cwd := new_cwd, pps_pid_run_state := PENDING_RETURN ret }
  let s0' := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, ppstate') }
  finset_singleton (.OS_normal s0')

/-! ## os_opendir -/

-- SibylFS t_fs_spec.lem_cppo:5123
def os_opendir (env : environment δ φ ι) (pid : ty_pid) (rpath : res_name δ φ)
    (s0 : ty_os_state δ φ ι) : Finset (os_state_or_special δ φ ι) :=
  let rs := run_fsmonad (fsop_opendir env rpath) s0.oss_fs_state
  let process_fs_result : monad_state ι δ → os_state_or_special δ φ ι
    | .Special_state ss msg => .OS_special ss msg
    | .Error_state fs_st e => .OS_normal (update_pending_return_and_fs_state s0 pid (.Error e) fs_st)
    | .Normal_state fs_st d0_ref =>
      -- for a normal result, create a corresponding dir-handle and return it
      let s0 := { s0 with oss_fs_state := fs_st }
      let (s0, dh) := create_dh env.env_ops pid d0_ref s0
      .OS_normal (update_pending_return s0 pid (.Value (.RV_num (dest_DH dh))))
  finset_image process_fs_result rs

/-! ## os_readdir -/

/-- Lem's `ret_none_state` builds a state `s2` with the updated dir-handle table and then
returns `update_pending_return s1 ...` (dropping `s2`); kept as is. -/
-- SibylFS t_fs_spec.lem_cppo:5165
def os_readdir (env : environment δ φ ι) (pid : ty_pid) (dh : ty_dh) (s0 : ty_os_state δ φ ι) :
    Finset (os_state_or_special δ φ ι) :=
  let pps := lookup_per_process_state s0 pid
  match fmap_lookup pps.pps_dh_table dh with
  | none => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EBADF)))
    -- posix/readdir.md EBADF:1
  | some dh_st =>
    -- get the changes to the directory since last readdir
    let (fs_st', changes) := env.env_ops.fops_observe_dir s0.oss_fs_state dh_st.dhs_observe_handle
    let s1 := { s0 with oss_fs_state := fs_st' }
    -- incorporate the changes into the current state
    let apply_change (dhs : dh_state δ) : ty_od_entry → dh_state δ
      | .OD_added n =>
        -- add it to the list that might be reported on, even if already there
        { dhs with dhs_may_report := n :: dhs.dhs_may_report }
      | .OD_removed n =>
        -- if [n] needed to be reported, weaken that need into a maybe report
        if dhs.dhs_must_report.contains n then
          { dhs with dhs_must_report := dhs.dhs_must_report.erase n,
                     dhs_may_report := n :: dhs.dhs_may_report }
        else dhs
    let dh_st' := changes.foldl apply_change dh_st
    -- prepare a list of all possible return values / notice none is added later
    let ret_names := removeDuplicates (dh_st'.dhs_must_report ++ dh_st'.dhs_may_report)
    let ret_state_from_name (n : name) : os_state_or_special δ φ ι :=
      -- we need to remove the name we are returning from the list
      let dh_st'' :=
        if dh_st'.dhs_must_report.contains n then
          { dh_st' with dhs_must_report := dh_st'.dhs_must_report.erase n }
        else { dh_st' with dhs_may_report := dh_st'.dhs_may_report.erase n }
      let pps' := { pps with pps_dh_table := fmap_update pps.pps_dh_table (dh, dh_st'') }
      let s2 := { s1 with oss_pid_table := fmap_update s0.oss_pid_table (pid, pps') }
      .OS_normal (update_pending_return s2 pid (.Value (.RV_bytes (T_list_array.of_string n))))
    let ret_name_states := ret_names.map ret_state_from_name
    -- if there is nothing left we definitely have to report, add RV_none
    let ret_none_state : os_state_or_special δ φ ι :=
      .OS_normal (update_pending_return s1 pid (.Value .RV_none))
    let ret_states :=
      if dh_st'.dhs_must_report.isEmpty then ret_none_state :: ret_name_states else ret_name_states
    finset_from_list ret_states

/-! ## os_closedir -/

-- SibylFS t_fs_spec.lem_cppo:5237
def os_closedir (env : environment δ φ ι) (pid : ty_pid) (dh : ty_dh) (s0 : ty_os_state δ φ ι) :
    Finset (os_state_or_special δ φ ι) :=
  let pps := lookup_per_process_state s0 pid
  match fmap_lookup pps.pps_dh_table dh with
  | none => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EBADF)))
    -- posix/closedir.md EBADF:1
  | some dh_st =>
    -- unregister the observe_handle
    let fs_st' := env.env_ops.fops_observe_dir_unregister s0.oss_fs_state dh_st.dhs_observe_handle
    let pps' := { pps with pps_pid_run_state := PENDING_RETURN (.Value .RV_none),
                           pps_dh_table := fmap_remove pps.pps_dh_table dh }
    let s1 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, pps'), oss_fs_state := fs_st' }
    finset_singleton (.OS_normal s1)

/-! ## os_rewinddir -/

-- SibylFS t_fs_spec.lem_cppo:5268
def os_rewinddir (env : environment δ φ ι) (pid : ty_pid) (dh : ty_dh) (s0 : ty_os_state δ φ ι) :
    Finset (os_state_or_special δ φ ι) :=
  let pps := lookup_per_process_state s0 pid
  match fmap_lookup pps.pps_dh_table dh with
  | none => finset_singleton (.OS_normal (update_pending_return s0 pid (.Error EBADF)))
    -- guessing here
  | some dh_st =>
    -- reset the observe handle
    let (dh_st', fs_st') := rewind_dhs env.env_ops dh_st s0.oss_fs_state
    let pps' := { pps with pps_pid_run_state := PENDING_RETURN (.Value .RV_none),
                           pps_dh_table := fmap_update pps.pps_dh_table (dh, dh_st') }
    let s1 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, pps'), oss_fs_state := fs_st' }
    finset_singleton (.OS_normal s1)

/-! ## os_determinise

[os_determinise rv_less pid ss] tries to pick only one state from [ss]. If [ss] contains states
that are special, aren't in run state PENDING_RETURN, or are not about to return a value, the full
set is returned. Otherwise a state returning a maximum according to [rv_less] is picked. -/

-- SibylFS t_fs_spec.lem_cppo:5313
def os_determinise (rv_less : ret_value → ret_value → Bool) (pid : ty_pid)
    (ss : Finset (os_state_or_special δ φ ι)) : Finset (os_state_or_special δ φ ι) :=
  let extract_rv : os_state_or_special δ φ ι → Option ret_value
    | .OS_special .. => none
    | .OS_normal s =>
      match get_run_state s pid with
      | PENDING_RETURN (.Value v) => some v
      | _ => none
  if finset_is_empty ss || finset_any (fun sos => (extract_rv sos).isNone) ss then
    -- we have a set of states we can't determinise; so do nothing with it
    ss
  else
    match list_from_finset ss with
    | [] => ss  -- excluded by the test above (Lem foldl1)
    | s :: rest =>
      let picked_s := rest.foldl (fun s1 s2 =>
        match extract_rv s1, extract_rv s2 with
        | some rv1, some rv2 => if rv_less rv1 rv2 then s2 else s1
        | _, _ => s1) s
      finset_singleton picked_s

/-- maximises the read/written data -/
-- SibylFS t_fs_spec.lem_cppo:5346
def os_determinise_less_read_write : ret_value → ret_value → Bool
  | .RV_num n1, .RV_num n2 => n1 < n2
  | .RV_bytes bs1, .RV_bytes bs2 => T_list_array.dim bs1 < T_list_array.dim bs2
  | _, _ => false

/-! ## Os_transition_system -/

/-- run fs-level commands -/
-- SibylFS t_fs_spec.lem_cppo:5390
def os_run_fs_command (env : environment δ φ ι) (pid : ty_pid) (cmd : ty_fs_command δ φ)
    (s0 : ty_os_state δ φ ι) : Finset (os_state_or_special δ φ ι) :=
  let rs := fs_trans env s0.oss_fs_state cmd
  let monad_state_to_os_state : monad_state ι ret_value → os_state_or_special δ φ ι
    | .Normal_state fs_st v => .OS_normal (update_pending_return_and_fs_state s0 pid (.Value v) fs_st)
    | .Error_state fs_st e => .OS_normal (update_pending_return_and_fs_state s0 pid (.Error e) fs_st)
    | .Special_state spcial s => .OS_special spcial s
  finset_image monad_state_to_os_state rs

/-- run an OS-level command -/
-- SibylFS t_fs_spec.lem_cppo:5411
def os_run_os_command (env : environment δ φ ι) (pid : ty_pid) (cmd : ty_os_command)
    (s0 : ty_os_state δ φ ι) : Finset (os_state_or_special δ φ ι) :=
  let ppstate := lookup_per_process_state s0 pid
  let pp (path : cstring) : res_name δ φ := process_path env s0.oss_fs_state ppstate.pps_cwd cmd path
  let run_fs_cmd (fs_cmd : ty_fs_command δ φ) := os_run_fs_command env pid fs_cmd s0
  -- determinise output of read or write commands
  let det_rw (ss : Finset (os_state_or_special δ φ ι)) :=
    os_determinise os_determinise_less_read_write pid ss
  match cmd with
  -- real os-commands
  | .OS_CLOSE fd => os_close env pid fd s0
  | .OS_OPEN p fs mo => os_open env pid (pp p) fs mo s0
  | .OS_UMASK p => os_umask pid p s0
  | .OS_CHDIR s => os_chdir env pid (pp s) s0
  | .OS_LSEEK fd ofs c => os_lseek env pid fd ofs c s0
  | .OS_OPENDIR p => os_opendir env pid (pp p) s0
  | .OS_READDIR dh => os_readdir env pid dh s0
  | .OS_CLOSEDIR dh => os_closedir env pid dh s0
  | .OS_REWINDDIR dh => os_rewinddir env pid dh s0
  -- read and write commands
  | .OS_PREAD fd sz ofs => os_read env pid fd sz (some ofs) s0
  | .OS_EXTENDED_CMD (.OS_DET_PREAD fd sz ofs) => det_rw (os_read env pid fd sz (some ofs) s0)
  | .OS_READ fd sz => os_read env pid fd sz none s0
  | .OS_EXTENDED_CMD (.OS_DET_READ fd sz) => det_rw (os_read env pid fd sz none s0)
  | .OS_PWRITE fd bs sz ofs => os_write env pid fd bs sz (some ofs) s0
  | .OS_EXTENDED_CMD (.OS_DET_PWRITE fd bs sz ofs) => det_rw (os_write env pid fd bs sz (some ofs) s0)
  | .OS_WRITE fd bs sz => os_write env pid fd bs sz none s0
  | .OS_EXTENDED_CMD (.OS_DET_WRITE fd bs sz) => det_rw (os_write env pid fd bs sz none s0)
  -- extended commands
  | .OS_EXTENDED_CMD (.OS_ADD_USER_TO_GROUP u g) => os_add_user_to_group pid u g s0
  | .OS_EXTENDED_CMD (.OS_OPEN_CLOSE p fs p') =>
    run_fs_cmd (.FS_EXTENDED_CMD (.FS_OPEN_CLOSE (pp p) fs p'))
  -- direct mapping to fs-commands
  | .OS_LINK s d => run_fs_cmd (.FS_LINK (pp s) (pp d))
  | .OS_MKDIR s p => run_fs_cmd (.FS_MKDIR (pp s) p)
  | .OS_READLINK p => run_fs_cmd (.FS_READLINK (pp p))
  | .OS_RENAME s d => run_fs_cmd (.FS_RENAME (pp s) (pp d))
  | .OS_RMDIR p => run_fs_cmd (.FS_RMDIR (pp p))
  | .OS_STAT p => run_fs_cmd (.FS_STAT (pp p))
  | .OS_LSTAT p => run_fs_cmd (.FS_LSTAT (pp p))
  | .OS_SYMLINK s d => run_fs_cmd (.FS_SYMLINK (bytes_of_cstring s) (pp d))
  | .OS_TRUNCATE p l => run_fs_cmd (.FS_TRUNCATE (pp p) l)
  | .OS_UNLINK p => run_fs_cmd (.FS_UNLINK (pp p))
  | .OS_CHMOD s p => run_fs_cmd (.FS_CHMOD (pp s) p)
  | .OS_CHOWN s u g => run_fs_cmd (.FS_CHOWN (pp s) u g)

/-- [update_env_permissions_for_pid s0 pid env] changes the permission record field [env_prms]
in [env] to be appropriate for running commands for process [pid] in state [s0]. -/
-- SibylFS t_fs_spec.lem_cppo:5481
def update_env_permissions_for_pid (s0 : ty_os_state δ φ ι) (pid : ty_pid)
    (env : environment δ φ ι) : environment δ φ ι :=
  let ppstate := lookup_per_process_state s0 pid
  let uid := ppstate.pps_effective_uid
  let gid := ppstate.pps_effective_gid
  let prms :=
    if env.env_perm_ops.pops_uid_is_superuser s0.oss_fs_state uid then
      superuser_permissions env.env_ops uid gid ppstate.pps_file_creation_mask
    else uid_permissions env (is_uid_in_gid s0) uid gid ppstate.pps_file_creation_mask
  { env with env_prms := prms }

/-- the core of [os_trans_pid]: run if the process is blocked and a tau-transition occurs -/
-- SibylFS t_fs_spec.lem_cppo:5506
def os_trans_pid_core (env : environment δ φ ι) (s0 : ty_os_state δ φ ι) (pid : ty_pid)
    (cmd : ty_os_command) : Finset (os_state_or_special δ φ ι) :=
  -- check that none of the paths in the command starts with exactly two slashes
  let unsupported_double_slash :=
    let archi := architecture_of_ty_arch env.env_arch
    (paths_of_ty_os_command cmd).any path_starts_with_exactly_two_slashes &&
      !archi.arch_abs_path_slash_slash
  if unsupported_double_slash then
    finset_singleton (.OS_special Implementation_defined "path starts with exactly two slashes")
  else
    -- update environment for process (FIXME in SibylFS: per-process permissions live in env)
    let env := update_env_permissions_for_pid s0 pid env
    os_run_os_command env pid cmd s0

-- SibylFS t_fs_spec.lem_cppo:5535
def os_trans_pid (env : environment δ φ ι) (s0 : ty_os_state δ φ ι) (pid : ty_pid)
    (lbl : os_label) : Finset (os_state_or_special δ φ ι) :=
  let ppstate := lookup_per_process_state s0 pid
  match ppstate.pps_pid_run_state, lbl with
  | RUNNING, .OS_CALL pid' cmd =>
    if pid' != pid then finset_empty ()
    else finset_singleton (.OS_normal (update_run_state s0 pid (BLOCKED_CALL cmd)))
  | BLOCKED_CALL cmd, .OS_TAU => os_trans_pid_core env s0 pid cmd
  | PENDING_RETURN ev, .OS_RETURN pid' ev' =>
    let success := finset_singleton (.OS_normal (update_run_state s0 pid RUNNING))
    let failure := finset_empty ()
    -- if the label is for pid', then we cannot do a transition for process pid
    if pid' != pid then failure
    else if ev' == ev then success
    else
      -- we would typically not allow a transition; however, sometimes we are very
      -- nondeterministic (eg size of a stat'ed directory), in which case we allow it
      match ev, ev' with
      | .Value (.RV_stats s), .Value (.RV_stats s') =>
        -- for a file, we are not interested in st_dev, st_ino (FIXME), st_rdev
        let mask_file (s : ty_stats) : ty_stats := { s with st_dev := 0, st_rdev := 0, st_ino := .Inode 0 }
        match s.st_kind with
        | .S_IFREG => if mask_file s == mask_file s' then success else failure
        | .S_IFLNK => if mask_file s == mask_file s' then success else failure
        | .S_IFDIR =>
          let mask_dir (s : ty_stats) : ty_stats := { mask_file s with st_size := 0 }
          if mask_dir s == mask_dir s' then success else failure
        | _ => failure
      | _, _ => failure
  | _, _ => finset_empty ()

/-! ## os_trans_pcreate_destroy -/

/-- dummy file-descriptors for stdin, stdout and stderr, all mapped to [FID 0], so the next free
FD is 3 -/
-- SibylFS t_fs_spec.lem_cppo:5595
def default_pps_fd_table : Fmap ty_fd fd_state :=
  let stdin_etc := [ty_fd.FD 0, .FD 1, .FD 2]
  let dummy_fds : fd_state := { fds_fid := .FID 0, fds_FD_CLOEXEC := true }
  stdin_etc.foldl (fun fdt fd => fmap_update fdt (fd, dummy_fds)) (fmap_empty ())

/-- 022 seems to be the default umask on most unix systems. -/
-- SibylFS t_fs_spec.lem_cppo:5607
def default_pps (u : uid) (g : gid) (cwd : δ) : per_process_state δ where
  pps_cwd := cwd
  pps_fd_table := default_pps_fd_table
  pps_dh_table := fmap_empty ()
  pps_pid_run_state := RUNNING
  pps_file_creation_mask := .File_perm 0o022
  pps_effective_uid := u
  pps_real_uid := u
  pps_saved_uid := u
  pps_effective_gid := g
  pps_real_gid := g
  pps_saved_gid := g

-- SibylFS t_fs_spec.lem_cppo:5631
def create_pps_for_pid (env : environment δ φ ι) (u : uid) (g : gid) (s0 : ι) (_pid : ty_pid) :
    per_process_state δ :=
  default_pps u g ((env.env_ops.fops_get_root s0).getD default)

-- SibylFS t_fs_spec.lem_cppo:5639
def os_trans_pcreate_destroy (env : environment δ φ ι) (s0 : ty_os_state δ φ ι) (lbl : os_label) :
    Finset (os_state_or_special δ φ ι) :=
  match lbl with
  | .OS_CREATE pid u g =>
    if finset_mem pid (fmap_dom s0.oss_pid_table) then finset_empty ()
    else
      let pps := create_pps_for_pid env u g s0.oss_fs_state pid
      let s0 := { s0 with oss_pid_table := fmap_update s0.oss_pid_table (pid, pps) }
      finset_singleton (.OS_normal s0)
  | .OS_DESTROY pid =>
    match fmap_lookup s0.oss_pid_table pid with
    | none => finset_empty ()
    | some ppstate =>
      match ppstate.pps_pid_run_state with
      | RUNNING =>
        let s0 := { s0 with oss_pid_table := fmap_remove s0.oss_pid_table pid }
        finset_singleton (.OS_normal s0)
      | _ => finset_empty ()  -- processes cannot be destroyed while in the kernel
  | _ => finset_empty ()

/-- Tau steps represent internal actions only; for testing SibylFS limits nondeterminism. -/
-- SibylFS t_fs_spec.lem_cppo:5669
def os_trans_tau (_env : environment δ φ ι) (_s0 : ty_os_state δ φ ι) (_lbl : os_label) :
    Finset (os_state_or_special δ φ ι) :=
  finset_empty ()

-- SibylFS t_fs_spec.lem_cppo:5683
def os_trans (s0 : ty_os_state δ φ ι) (lbl : os_label) : Finset (os_state_or_special δ φ ι) :=
  let env := s0.oss_env
  -- process transitions
  let pids := fmap_dom s0.oss_pid_table
  let ss := finset_bigunion_image (fun pid => os_trans_pid env s0 pid lbl) pids
  -- create/destroy transitions
  let ss := finset_union ss (os_trans_pcreate_destroy env s0 lbl)
  -- tau transitions
  finset_union ss (os_trans_tau env s0 lbl)

/-- convenience initial state with a single process -/
-- SibylFS t_fs_spec.lem_cppo:5704
def os_init_state (no_root : Bool) (env : environment δ φ ι) : ty_os_state δ φ ι :=
  let fs0 := env.env_ops.fops_get_init_state ()
  let root := (env.env_ops.fops_get_root fs0).getD default
  -- dummy fid table used by fds for stdin, stdout, stderr
  let dummy_fid_state : fid_state δ φ :=
    { fids_offset := 0, fids_entry := .Dir_ref_entry root, fids_oflags := finset_empty (),
      fids_open_or_closed := .FID_OPEN }
  let fid_table := fmap_update (fmap_empty ()) (ty_fid.FID 0, dummy_fid_state)
  let ppstate :=
    if no_root then default_pps (.User_id 1) (.Group_id 1) root  -- a "normal" user
    else default_pps root_uid root_gid root
  let pid_table := fmap_update (fmap_empty ()) (ty_pid.Pid 1, ppstate)
  { oss_pid_table := pid_table, oss_fid_table := fid_table, oss_group_table := fmap_empty (),
    oss_fs_state := fs0, oss_env := env }

/-- convenience function used by the testing code -/
-- SibylFS t_fs_spec.lem_cppo:5744
def allowed_results_for_pid (pid : ty_pid) (s0 : ty_os_state δ φ ι) :
    Finset (error_or_value ret_value) :=
  match fmap_lookup s0.oss_pid_table pid with
  | none => finset_empty ()
  | some pps =>
    match pps.pps_pid_run_state with
    | PENDING_RETURN ev => finset_singleton ev
    | _ => finset_empty ()

end

end RV64.User.Env.Sibyl
