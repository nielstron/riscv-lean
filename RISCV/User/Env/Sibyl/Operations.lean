import RISCV.User.Env.Sibyl.Monad

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_fs_spec.lem_cppo`, module `Fs_operations` (lines 2639-4405, `aspect_perms`).
ISC license; see `Prelude.lean` for the notice.
-/

/-!
# File-system operations (`Fs_operations`)

The models of the operations at file-system level, one `fsop_<cmd>` per command, each split into
`_checks` (which errors may be raised) and `_core` (the state change).

Conventions: Lem's `-->` (boolean implication) is `implies`; `isJust`/`isNothing` are
`Option.isSome`/`Option.isNone`; `|||` is `∥` (see `Monad.lean`).
-/

namespace RV64.User.Env.Sibyl

/-- Lem `-->` on booleans. -/
@[inline] def implies (a b : Bool) : Bool := !a || b

open open_flag error monad_special_state

section
variable {δ φ ι : Type}

/-! ## Auxiliary functions -/

/-- [dir_is_empty env.env_ops s0 d0_ref] checks that a directory [d0_ref] is empty in state [s0]. -/
-- SibylFS t_fs_spec.lem_cppo:2657
def dir_is_empty (ops : fs_ops δ φ ι) (s0 : ι) (d0_ref : δ) : Bool :=
  match ops.fops_readdir s0 d0_ref with
  | (_, []) => true
  | _ => false

/-- get the size of a file quickly -/
-- SibylFS t_fs_spec.lem_cppo:2664
def file_get_size (ops : fs_ops δ φ ι) (s0 : ι) (i0_ref : φ) : Nat :=
  let (_, ret) := ops.fops_read s0 i0_ref
  let bs := dest_RV_bytes ret
  T_list_array.dim bs

/-- [parent_dir_of_res_name] tries to return the parent directory of the resolved name. For
[RN_error] and the root directory, [Nothing] is returned. -/
-- SibylFS t_fs_spec.lem_cppo:2679
def parent_dir_of_res_name (ops : fs_ops δ φ ι) (s0 : ι) : res_name δ φ → Option δ
  | .RN_file d0_ref _ _ _ => some d0_ref
  | .RN_none d0_ref _ _ => some d0_ref
  | .RN_error .. => none
  | .RN_dir d0_ref _ =>
    match ops.fops_get_parent s0 d0_ref with
    | none => none  -- src is the root dir, catched by subdir check
    | some (d1_ref, _) => some d1_ref

-- SibylFS t_fs_spec.lem_cppo:2696
def res_name_has_restricted_delete_privilege (env : environment δ φ ι) (s0 : ι) :
    res_name δ φ → Bool
  | rn =>
    let arch := architecture_of_ty_arch env.env_arch
    let arch_allows_removing_writable := arch.arch_allows_removing_from_protected_dir_if_writeable
    match rn with
    | .RN_file d0_ref _ i0_ref _ =>
      env.env_prms.cp_has_file_restricted_delete_privilege arch_allows_removing_writable s0 d0_ref i0_ref
    | .RN_dir d0_ref _ =>
      match env.env_ops.fops_get_parent s0 d0_ref with
      | none => true  -- src is the root dir, better return true to be conservative
      | some (d1_ref, _) =>
        env.env_prms.cp_has_dir_restricted_delete_privilege arch_allows_removing_writable s0 d1_ref d0_ref
    | _ => true  -- we can't check, because there is no source file

/-- mac os x non-POSIX behaviour on symlinks to files with a trailing slash -/
-- SibylFS t_fs_spec.lem_cppo:2715
def mac_os_x_map_rpath (env : environment δ φ ι) (s0 : ι) (rpath : res_name δ φ) : res_name δ φ :=
  match is_mac_os_x_arch env with
  | false => rpath
  | true =>
    match rpath with
    | .RN_error .ENOTDIR (.mk cwd (some nl) (some fopt)) =>
      let path := cstring.CS_Some (ty_name_list_to_string nl)
      let b := res_name_is_symlink env.env_ops s0
        (process_path_no_follow_no_trailing_slash env s0 cwd path)
      if b then fopt else rpath
    | _ => rpath

/-! ## link -/

-- SibylFS t_fs_spec.lem_cppo:2736
def fsop_link_checks_perms (env : environment δ φ ι) (_spath dpath : res_name δ φ) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match dpath with
  | .RN_none d0_ref _ _ =>
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref))
    -- posix/link.md EACCES:2
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:2748
def fsop_link_checks (env : environment δ φ ι) (spath dpath : res_name δ φ) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  -- sanity check spath in parallel with dpath
  (match dpath with
   | .RN_error e x =>
     let fopt := x.re_rn
     fsm_cond_raises [
       (e, true),
       -- tr/23 probable non-POSIX Linux behaviour (path should not resolve)
       (EEXIST, is_linux_arch env && fopt.isSome && e == ENOTDIR),
       -- tr/27 apparent non-POSIX behaviour - symlink is followed but a different error results
       (EEXIST, is_mac_os_x_arch env && fopt.isSome && e == ENOTDIR)]
   | .RN_file .. => fsm_raise EEXIST  -- posix/link.md EEXIST:1
   | .RN_dir .. => fsm_raise EEXIST  -- posix/link.md EEXIST:1
   | .RN_none _ _ rp =>
     let cwd := rp.rp_cwd
     let nl := rp.rp_nl
     let path := cstring.CS_Some (ty_name_list_to_string nl)
     let b0 := res_name_is_symlink env.env_ops s0
       (process_path_no_follow_no_trailing_slash env s0 cwd path)
     (if (is_linux_arch env || (is_mac_os_x_arch env && !b0) || is_freebsd_arch env) &&
          rn_ends_with_slash dpath then
        fsm_raise ENOENT  -- tr/24
      else fsm_do_nothing)
     ∥ (if (is_mac_os_x_arch env || is_freebsd_arch env) && b0 && !(rn_ends_with_slash dpath) then
          fsm_raise EEXIST
        else fsm_do_nothing))
  ∥ (match spath with
     | .RN_error e _ => fsm_raise e
     | .RN_none .. => fsm_raise ENOENT  -- posix/link.md ENOENT:2
     | .RN_file .. =>
       let cond := is_linux_arch env && res_name_is_symlink env.env_ops s0 spath &&
         rn_ends_with_slash spath
       fsm_cond_raises
         [(ENOTDIR, is_RN_none dpath && rn_ends_with_slash dpath && !(is_mac_os_x_arch env)),
          -- posix/link.md ENOTDIR:4
          (ENOTDIR, cond),  -- FIXME tr/??
          (EPERM, cond),  -- FIXME tr/??
          (ENOENT, cond)]  -- FIXME tr/??
     | .RN_dir d0_ref _ =>
       -- FIXME we should check link /a/exist_dir /b/f1.txt/
       if env.env_prms.cp_has_dir_link_create_privilege s0 d0_ref && arch_allows_dir_links env then
         fsm_special FIXME "link: directory links unsupported in this spec"
       else fsm_raise EPERM)  -- posix/link.md EPERM:2
  ∥ fsop_link_checks_perms env spath dpath

-- SibylFS t_fs_spec.lem_cppo:2805
def fsop_link_core (env : environment δ φ ι) (spath dpath : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match spath, dpath with
  | .RN_file _ _ i0_ref _, .RN_none d0_ref n _ =>
    let s0 := env.env_ops.fops_link_file s0 i0_ref d0_ref n
    fsm_put_state s0
  | _, _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:2820
def fsop_link (env : environment δ φ ι) (spath dpath : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  let spath := if is_mac_os_x_arch env then mac_os_x_map_rpath env s0 spath else spath
  fsop_link_checks env spath dpath >>= fun _ => fsop_link_core env spath dpath

/-! ## mkdir -/

-- SibylFS t_fs_spec.lem_cppo:2835
def fsop_mkdir_checks_perms (env : environment δ φ ι) (rpath : res_name δ φ) (mode : file_perm) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  (fsm_cond_special Implementation_defined "mkdir: additional file permission bits"
     (contains_implementation_specific_file_perms mode))
  ∥ (match rpath with
     | .RN_none d0_ref _ _ =>
       fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref))
       -- posix/mkdir.md EACCES:2
     | _ => fsm_do_nothing)

-- SibylFS t_fs_spec.lem_cppo:2846
def fsop_mkdir_checks (env : environment δ φ ι) (rpath : res_name δ φ) (mode : file_perm) :
    fsmonad ι ret_value :=
  (match rpath with
   | .RN_none .. => fsm_do_nothing
   | .RN_error e x =>
     let fopt := x.re_rn
     fsm_cond_raises [
       (e, true),
       (ENOENT, e == ENOTDIR),  -- posix/mkdir.md ENOENT:4; probable POSIX spec error
       (EEXIST, is_linux_arch env && fopt.isSome && e == ENOTDIR),  -- tr/22
       (EEXIST, is_mac_os_x_arch env && fopt.isSome && e == ENOTDIR)]  -- tr/26
   | .RN_dir .. => fsm_raise EEXIST  -- posix/mkdir.md EEXIST:1
   | .RN_file .. => fsm_raise EEXIST)  -- posix/mkdir.md EEXIST:1
  -- additionally check for permissions
  ∥ fsop_mkdir_checks_perms env rpath mode

/-- mkdir_core_perms is the permission concerned part of mkdir. It sets the correct permissions
and owner for the new directory. -/
-- SibylFS t_fs_spec.lem_cppo:2869
def fsop_mkdir_core_perms (env : environment δ φ ι) (mode : file_perm) (s1 : ι) (d0_ref d1_ref : δ) :
    ι :=
  -- set the permissions of new dir
  let mode' := unset_file_perms mode (env.env_prms.cp_get_umask s1)
  let s2 := env.env_perm_ops.pops_set_perm_dir s1 mode' d1_ref
  -- set owner of the new file
  let arch := architecture_of_ty_arch env.env_arch
  let new_uid := env.env_prms.cp_get_euid ()
  let new_gid :=
    if arch.arch_group_from_parent_dir then (env.env_ops.fops_stat_dir s2 d0_ref).st_gid
    else env.env_prms.cp_get_egid ()
  env.env_perm_ops.pops_chown_dir s2 (new_uid, new_gid) d1_ref

-- SibylFS t_fs_spec.lem_cppo:2888
def fsop_mkdir_core (env : environment δ φ ι) (rpath : res_name δ φ) (mode : file_perm) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_none d0_ref n _ =>
    -- create the new directory and get a reference to it back
    let (s1, d1_ref) := env.env_ops.fops_mkdir s0 d0_ref n
    let s1 := fsop_mkdir_core_perms env mode s1 d0_ref d1_ref
    fsm_put_state s1
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:2907
def fsop_mkdir (env : environment δ φ ι) (rpath : res_name δ φ) (mode : file_perm) :
    fsmonad ι ret_value :=
  fsop_mkdir_checks env rpath mode >>= fun _ => fsop_mkdir_core env rpath mode

/-! ## open -/

-- SibylFS t_fs_spec.lem_cppo:2920
def fsop_open_checks_perms (env : environment δ φ ι) (rpath : res_name δ φ)
    (oflags : Finset open_flag) (mode : Option file_perm) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  -- check for posix/open.md EACCES:2
  (match rpath with
   | .RN_file _ _ i0_ref _ =>
     fsm_get_state >>= fun s0 =>
     let o_exec_ok := is_freebsd_arch env ||
       implies (finset_mem O_EXEC oflags) (env.env_prms.cp_has_file_execute_permission s0 i0_ref)
     let o_rdonly_ok :=
       implies (finset_mem O_RDONLY oflags) (env.env_prms.cp_has_file_read_permission s0 i0_ref)
     let o_rdwr_ok := implies (finset_mem O_RDWR oflags)
       (env.env_prms.cp_has_file_read_permission s0 i0_ref &&
        env.env_prms.cp_has_file_write_permission s0 i0_ref)
     let o_wronly_ok :=
       implies (finset_mem O_WRONLY oflags) (env.env_prms.cp_has_file_write_permission s0 i0_ref)
     let o_trunc_ok :=  -- posix/open.md EACCES:4
       implies (finset_mem O_TRUNC oflags) (env.env_prms.cp_has_file_write_permission s0 i0_ref)
     fsm_cond_raise EACCES (!(o_exec_ok && o_rdonly_ok && o_rdwr_ok && o_wronly_ok && o_trunc_ok))
   | .RN_dir d0_ref _ =>
     fsm_get_state >>= fun s0 =>
     let o_search_ok :=
       implies (finset_mem O_SEARCH oflags) (env.env_prms.cp_has_dir_search_permission s0 d0_ref)
     let o_rdonly_ok :=
       implies (finset_mem O_RDONLY oflags) (env.env_prms.cp_has_dir_read_permission s0 d0_ref)
     -- write permissions on dirs don't make sense; EISDIR:1 is raised anyhow.
     let o_rdwr_ok := implies (finset_mem O_RDWR oflags)
       (env.env_prms.cp_has_dir_read_permission s0 d0_ref &&
        env.env_prms.cp_has_dir_write_permission s0 d0_ref)
     let o_wronly_ok :=
       implies (finset_mem O_WRONLY oflags) (env.env_prms.cp_has_dir_write_permission s0 d0_ref)
     fsm_cond_raise EACCES (!(o_search_ok && o_rdonly_ok && o_rdwr_ok && o_wronly_ok))
   | _ => fsm_do_nothing)  -- only check for existing files
  ∥ (match rpath with
     | .RN_none d0_ref _ _ =>
       if finset_mem O_CREAT oflags then
         -- check that mode is OK
         (fsm_cond_special Undefined "open: extra permissions bit for newly created file"
            (match mode with
             | some m => contains_implementation_specific_file_perms m
             | none => false))
         ∥ fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref))
         -- posix/open.md EACCES:3
       else fsm_do_nothing
     | _ => fsm_do_nothing)

-- SibylFS t_fs_spec.lem_cppo:2966
def fsop_open_checks_flags (env : environment δ φ ι) (_rpath : res_name δ φ)
    (oflags : Finset open_flag) (_mode_opt : Option file_perm) : fsmonad ι ret_value :=
  (if is_linux_arch env || is_mac_os_x_arch env || is_freebsd_arch env then fsm_do_nothing
   else  -- tr/15
     fsm_cond_special Undefined "open: O_EXCL, no O_CREAT, posix/open.md D:1"
       (finset_mem O_EXCL oflags && !(finset_mem O_CREAT oflags)))
  ∥ (if is_linux_arch env then fsm_do_nothing  -- tr/16
     else if is_mac_os_x_arch env || is_freebsd_arch env then fsm_do_nothing
     else
       fsm_cond_special Undefined "open: O_TRUNC, no O_RDWR or O_WRONLY, posix/open.md O_TRUNC:4"
         (finset_mem O_TRUNC oflags && !(finset_mem O_RDWR oflags || finset_mem O_WRONLY oflags)))
  -- check that exactly one file access mode is provided
  ∥ (if is_linux_arch env then fsm_do_nothing  -- tr/17
     else fsm_cond_special Undefined "open: not exactly one file access mode"
       (!(open_flag_set_access_mode_ok oflags)))
  ∥ (if is_mac_os_x_arch env && finset_mem O_CREAT oflags && finset_mem O_DIRECTORY oflags then
       fsm_raise EINVAL
     else fsm_do_nothing)

-- SibylFS t_fs_spec.lem_cppo:2998
def fsop_open_checks_rpath (env : environment δ φ ι) (rpath : res_name δ φ)
    (oflags : Finset open_flag) (mode_opt : Option file_perm) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  -- RN_error
  (match rpath with
   | .RN_error e _ => fsm_raise e
   | _ => fsm_do_nothing)
  -- RN_none
  ∥ (match rpath with
     | .RN_none .. => fsm_cond_raise ENOENT (!(finset_mem O_CREAT oflags))  -- posix/open.md ENOENT:1
     | _ => fsm_do_nothing)
  -- RN_dir
  ∥ fsm_cond_raise EISDIR
      ((finset_mem O_RDWR oflags || finset_mem O_WRONLY oflags) && is_RN_dir rpath)
      -- posix/open.md EISDIR:1
  ∥ (let cond := finset_mem O_TRUNC oflags && is_RN_dir rpath
     if cond && (is_linux_arch env || is_mac_os_x_arch env || is_freebsd_arch env) then
       fsm_raise EISDIR  -- tr/19
     else
       fsm_cond_special Implementation_defined "open: O_TRUNC, directory, posix/open.md O_TRUNC:3"
         cond)
  ∥ (if is_linux_arch env || is_freebsd_arch env then fsm_do_nothing
     else fsm_cond_special Unspecified "open: O_EXEC on directory"  -- posix/open.md O_EXEC:1
       (finset_mem O_EXEC oflags && is_RN_dir rpath))
  -- RN_file
  ∥ (let cond := finset_mem O_DIRECTORY oflags && is_RN_file rpath
     fsm_cond_raise ENOTDIR cond)  -- posix/open.md ENOTDIR:1
  ∥ (if is_linux_arch env then fsm_do_nothing
     else fsm_cond_special Unspecified "open: O_SEARCH on non-directory"  -- posix/open.md O_SEARCH:1
       (finset_mem O_SEARCH oflags && is_RN_file rpath))
  ∥ fsm_cond_raise ELOOP
      (finset_mem O_NOFOLLOW oflags && res_name_is_symlink env.env_ops s0 rpath)
      -- posix/open.md ELOOP:1
  ∥ fsm_cond_raise EMLINK
      (is_freebsd_arch env && finset_mem O_NOFOLLOW oflags && res_name_is_symlink env.env_ops s0 rpath)
  -- O_CREAT
  ∥ fsm_cond_raise EEXIST
      (finset_mem O_EXCL oflags && finset_mem O_CREAT oflags && (is_RN_dir rpath || is_RN_file rpath))
      -- posix/open.md EEXIST:1
  ∥ fsm_cond_raise ENOTDIR
      (finset_mem O_CREAT oflags && rn_ends_with_slash rpath &&
        !(is_mac_os_x_arch env || is_freebsd_arch env))
      -- posix/open.md ENOTDIR:2
  ∥ fsm_cond_raise ENOTDIR
      (finset_mem O_CREAT oflags && finset_mem O_DIRECTORY oflags && is_RN_none rpath &&
        is_freebsd_arch env)
  ∥ fsm_cond_raise EISDIR
      (is_linux_arch env && finset_mem O_CREAT oflags && (is_RN_dir rpath || rn_ends_with_slash rpath))
      -- tr/21 FIXME possible non-posix Linux behaviour
  ∥ fsm_cond_raise ENOENT
      (finset_mem O_CREAT oflags && rn_ends_with_slash rpath && (is_RN_none rpath || is_RN_error rpath) &&
        !(is_mac_os_x_arch env &&
          (match rpath with
           | .RN_none _ _ rp =>
             let cwd := rp.rp_cwd
             let nl := rp.rp_nl
             let path := cstring.CS_Some (ty_name_list_to_string nl)
             res_name_is_symlink env.env_ops s0 (process_path_no_follow_no_trailing_slash env s0 cwd path)
           | _ => false)))
      -- posix/open.md ENOENT:3
  ∥ (if is_linux_arch env then fsm_do_nothing  -- FIXME 2118
     else fsm_cond_special FIXME "open with create-flag but without mode argument"
       (finset_mem O_CREAT oflags && is_RN_none rpath && mode_opt.isNone))

-- SibylFS t_fs_spec.lem_cppo:3095
def fsop_open_checks (env : environment δ φ ι) (rpath : res_name δ φ) (oflag : int_open_flags)
    (mode_opt : Option file_perm) : fsmonad ι ret_value :=
  let arch := architecture_of_ty_arch env.env_arch
  let oflags := arch.arch_open_flags_of_int oflag
  fsop_open_checks_rpath env rpath oflags mode_opt
  ∥ fsop_open_checks_flags env rpath oflags mode_opt
  ∥ fsop_open_checks_perms env rpath oflags mode_opt

-- SibylFS t_fs_spec.lem_cppo:3112
def fsop_open_core_create_perms (env : environment δ φ ι) (_rpath : res_name δ φ) (mode : file_perm)
    (d0_ref : δ) (i0_ref : φ) (s1 : ι) : ι :=
  -- set the permissions of new file
  let mode' := unset_file_perms mode (env.env_prms.cp_get_umask s1)
  let s2 := env.env_perm_ops.pops_set_perm_file s1 mode' i0_ref
  -- set owner of the new file
  let arch := architecture_of_ty_arch env.env_arch
  let new_uid := env.env_prms.cp_get_euid ()
  let new_gid :=
    if arch.arch_group_from_parent_dir then (env.env_ops.fops_stat_dir s2 d0_ref).st_gid
    else env.env_prms.cp_get_egid ()
  env.env_perm_ops.pops_chown_file s2 (new_uid, new_gid) i0_ref

-- SibylFS t_fs_spec.lem_cppo:3134
def fsop_open_core_create_if_not_exists (env : environment δ φ ι) (rpath : res_name δ φ)
    (mode_opt : Option file_perm) : fsmonad ι (entry δ φ) :=
  match rpath with
  | .RN_error .. => fsm_special Impossible "error raised before"
  | .RN_dir d0_ref _ => fsm_return (.Dir_ref_entry d0_ref)  -- we can open a dir
  | .RN_file _ _ i0_ref _ => fsm_return (.File_ref_entry i0_ref)
  | .RN_none d0_ref n _ =>
    let mode_opt :=
      match mode_opt with
      | none => if is_linux_arch env then some (file_perm.File_perm 0o101) else none
        -- FIXME Linux called with no mode, but with O_CREAT, creates the file
      | some _ => mode_opt
    match mode_opt with
    | none => fsm_special Impossible "error raised before"
    | some mode =>
      fsm_get_state >>= fun s0 =>
      -- We are sure we want to create a new regular file.
      let (s1, i0_ref) := env.env_ops.fops_mkfile s0 d0_ref n
      let s1 := fsop_open_core_create_perms env rpath mode d0_ref i0_ref s1
      fsm_put_state_return s1 (.File_ref_entry i0_ref)

-- SibylFS t_fs_spec.lem_cppo:3163
def fsop_open_core_truncate (env : environment δ φ ι) (_rpath : res_name δ φ) (oflag : int_open_flags)
    (ent : entry δ φ) : fsmonad ι (entry δ φ × Finset open_flag) :=
  fsm_get_state >>= fun s0 =>
  let arch := architecture_of_ty_arch env.env_arch
  let oflags := arch.arch_open_flags_of_int oflag
  -- truncate if necessary; at this point, rpath can only be a file.
  if finset_mem O_TRUNC oflags then
    match ent with
    | .Dir_ref_entry _ => fsm_special Impossible "error raised before"
    | .File_ref_entry i0_ref =>
      let zero_bytes := T_list_array.of_string (lstr "")
      let s0 := env.env_ops.fops_write s0 i0_ref zero_bytes
      fsm_put_state_return s0 (ent, oflags)
  else fsm_return (ent, oflags)

-- SibylFS t_fs_spec.lem_cppo:3182
def fsop_open_core (env : environment δ φ ι) (rpath : res_name δ φ) (oflag : int_open_flags)
    (mode_opt : Option file_perm) : fsmonad ι (entry δ φ × Finset open_flag) :=
  fsop_open_core_create_if_not_exists env rpath mode_opt >>= fun ent =>
  fsop_open_core_truncate env rpath oflag ent >>= fun (ent, oflags) =>
  fsm_return (ent, oflags)

/-- FreeBSD only (unreachable under `ARCH_LINUX`). The Lem pattern `RN_None` (capital N) names no
constructor; we translate the evident intent (`RN_none` or `RN_error` → `true`). -/
-- SibylFS t_fs_spec.lem_cppo:3196
def open_is_broken_symlink (env : environment δ φ ι) (s0 : ι) (d0_ref : δ) (i0_ref : φ)
    (oflag_mode : int_open_flags × Option file_perm) : Bool :=
  let (oflag, mode) := oflag_mode
  let s := read_symlink_as_string env s0 i0_ref
  let cs := cstring.CS_Some s
  let cmd := ty_os_command.OS_OPEN cs oflag mode
  let rpath : res_name δ φ := process_path env s0 d0_ref cmd cs
  match rpath with
  | .RN_none .. => true
  | .RN_error .. => true
  | _ => false

/-- FreeBSD strangeness with O_CREAT and O_DIRECTORY -/
-- SibylFS t_fs_spec.lem_cppo:3219
def fsop_open_freebsd_strange_check (env : environment δ φ ι) (s0 : ι) (rpath : res_name δ φ)
    (oflag : int_open_flags) (mode : Option file_perm) : Bool :=
  let arch := architecture_of_ty_arch env.env_arch
  let oflags := arch.arch_open_flags_of_int oflag
  finset_mem O_CREAT oflags && finset_mem O_DIRECTORY oflags &&
    (is_RN_none rpath || res_name_is_symlink env.env_ops s0 rpath) &&
    (match rpath with
     | .RN_file d0_ref _ i0_ref _ =>
       let is_broken_symlink := open_is_broken_symlink env s0 d0_ref i0_ref (oflag, mode)
       !(finset_mem O_NOFOLLOW oflags && is_broken_symlink) &&
         !(finset_mem O_EXCL oflags && is_broken_symlink)
     | _ => true) &&
    !(rn_ends_with_slash rpath)

/-- Lem `failwith "impossible 3b1"`: we keep `rpath` unchanged there (unreachable: guarded by the
match above it). -/
-- SibylFS t_fs_spec.lem_cppo:3242
def fsop_open_freebsd_strange (env : environment δ φ ι) (rpath : res_name δ φ) (oflag : int_open_flags)
    (mode : Option file_perm) : fsmonad ι ret_value :=
  let fsop_unlink_core (rpath : res_name δ φ) : fsmonad ι ret_value :=
    fsm_get_state >>= fun s0 =>
    match rpath with
    | .RN_file d0_ref n _ _ =>
      let s0 := env.env_ops.fops_unlink s0 d0_ref n
      fsm_put_state s0
    | _ => fsm_special Impossible "error raised before 2kp"
  fsm_get_state >>= fun s0 =>
  match is_freebsd_arch env && fsop_open_freebsd_strange_check env s0 rpath oflag mode with
  | true =>
    -- if rpath is a symlink, remove it
    (match rpath with
     | .RN_file .. => fsop_unlink_core rpath
     | .RN_none .. => fsm_do_nothing
     | _ => fsm_special Impossible "error raised before bvt")
    >>= fun _ =>
    -- create empty file where symlink (or nonexist) was
    let rpath := match rpath with
      | .RN_file d0_ref n _ rp => res_name.RN_none d0_ref n rp
      | _ => rpath
    fsop_open_core_create_if_not_exists env rpath mode >>= fun _ => fsm_do_nothing
  | false => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:3278
def fsop_open (env : environment δ φ ι) (rpath : res_name δ φ) (oflag : int_open_flags)
    (mode : Option file_perm) : fsmonad ι (entry δ φ × Finset open_flag) :=
  fsm_get_state >>= fun s0 =>
  let rpath := if is_mac_os_x_arch env then mac_os_x_map_rpath env s0 rpath else rpath
  fsop_open_freebsd_strange env rpath oflag mode >>= fun _ =>
  fsop_open_checks env rpath oflag mode >>= fun _ =>
  fsop_open_core env rpath oflag mode

/-! ## open_close -/

-- SibylFS t_fs_spec.lem_cppo:3295
def fsop_open_close_checks (env : environment δ φ ι) (rpath : res_name δ φ) (oflag : int_open_flags)
    (mode : Option file_perm) : fsmonad ι ret_value :=
  fsop_open_checks env rpath oflag mode

-- SibylFS t_fs_spec.lem_cppo:3303
def fsop_open_close_core (env : environment δ φ ι) (rpath : res_name δ φ) (oflag : int_open_flags)
    (mode : Option file_perm) : fsmonad ι ret_value :=
  fsop_open_core env rpath oflag mode >>= fun _ => fsm_return .RV_none

-- SibylFS t_fs_spec.lem_cppo:3312
def fsop_open_close (env : environment δ φ ι) (rpath : res_name δ φ) (oflag : int_open_flags)
    (mode : Option file_perm) : fsmonad ι ret_value :=
  fsop_open_close_checks env rpath oflag mode >>= fun _ =>
  fsop_open_close_core env rpath oflag mode

/-! ## pread -/

-- SibylFS t_fs_spec.lem_cppo:3337
def fsop_pread_checks (env : environment δ φ ι) (ent : entry δ φ) (_len : Nat) (ofs : off_t) :
    fsmonad ι ret_value :=
  fsm_cond_raise EINVAL (ofs < 0)  -- posix/read.md EINVAL:2
  ∥ (-- check we read a regular file
     match ent with
     | .Dir_ref_entry _ =>
       let arch := architecture_of_ty_arch env.env_arch
       if arch.arch_allows_dir_read then
         fsm_special FIXME "read: directory reads unsupported in this spec"
       else fsm_raise EISDIR  -- posix/read.md EISDIR:1
     | .File_ref_entry _ => fsm_do_nothing)

-- SibylFS t_fs_spec.lem_cppo:3359
def fsop_pread_core (env : environment δ φ ι) (ent : entry δ φ) (len : Nat) (ofs : off_t) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match ent with
  | .Dir_ref_entry _ => fsm_special Impossible "error raised before"
  | .File_ref_entry i0_ref =>
    let ofs := ofs.toNat
    let (s1, res) := env.env_ops.fops_read s0 i0_ref
    fsm_put_state s1 >>= fun _ =>
    let bs := dest_RV_bytes res
    let len_bs := T_list_array.dim bs
    let len_max := if ofs + len ≤ len_bs then len else len_bs - ofs
    -- non-deterministically choose the amount of data to read: if an interrupt occurs during
    -- reading or when reading from a FIFO that has not enough data yet, read might not read up to
    -- the given length.
    fsm_choose_nat len_max >>= fun len_to_read =>
    let bs' := T_list_array.sub bs ofs len_to_read
    fsm_return (.RV_bytes bs')

/-- Notice that pre_fs_read does not perform any checks for permissions. This is done by the
calling functions, fs_read and os_read. -/
-- SibylFS t_fs_spec.lem_cppo:3385
def fsop_pread (env : environment δ φ ι) (ent : entry δ φ) (len : Nat) (ofs : off_t) :
    fsmonad ι ret_value :=
  fsop_pread_checks env ent len ofs >>= fun _ => fsop_pread_core env ent len ofs

/-! ## pread with resolved name -/

-- SibylFS t_fs_spec.lem_cppo:3403
def fsop_pread_rn_checks_perms (env : environment δ φ ι) (rn : res_name δ φ) (_len : Nat)
    (_ofs : off_t) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rn with
  | .RN_dir d0_ref _ =>
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_read_permission s0 d0_ref))  -- guessing here
  | .RN_file _ _ i0_ref _ =>
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_file_read_permission s0 i0_ref))  -- guessing here
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:3418
def fsop_pread_rn_checks (env : environment δ φ ι) (rn : res_name δ φ) (len : Nat) (ofs : off_t) :
    fsmonad ι ret_value :=
  fsm_cond_raise EINVAL (ofs < 0)
  ∥ (match rn with
     | .RN_dir d0_ref _ => fsop_pread_checks env (.Dir_ref_entry d0_ref) len ofs
     | .RN_file _ _ i0_ref _ => fsop_pread_checks env (.File_ref_entry i0_ref) len ofs
     | .RN_none .. => fsm_raise ENOENT
     | .RN_error e _ => fsm_raise e)
  ∥ fsop_pread_rn_checks_perms env rn len ofs

/-- The Lem definition names its parameters `ofs len` but is called as `len ofs` and passes them on
to `fsop_pread_core` as `ofs len`; the two swaps cancel. We name them by position. -/
-- SibylFS t_fs_spec.lem_cppo:3438
def fsop_pread_rn_core (env : environment δ φ ι) (rn : res_name δ φ) (len : Nat) (ofs : off_t) :
    fsmonad ι ret_value :=
  match rn with
  | .RN_dir d0_ref _ => fsop_pread_core env (.Dir_ref_entry d0_ref) len ofs
  | .RN_file _ _ i0_ref _ => fsop_pread_core env (.File_ref_entry i0_ref) len ofs
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:3454
def fsop_pread_rn (env : environment δ φ ι) (rn : res_name δ φ) (len : Nat) (ofs : off_t) :
    fsmonad ι ret_value :=
  fsop_pread_rn_checks env rn len ofs >>= fun _ => fsop_pread_rn_core env rn len ofs

/-! ## opendir -/

-- SibylFS t_fs_spec.lem_cppo:3469
def fsop_opendir_checks_perms (env : environment δ φ ι) (rn : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rn with
  | .RN_dir d0_ref _ =>
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_read_permission s0 d0_ref))
    -- posix/opendir.md EACCES:2
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:3480
def fsop_opendir_checks (env : environment δ φ ι) (rn : res_name δ φ) : fsmonad ι ret_value :=
  (match rn with
   | .RN_error e _ => fsm_raise e
   | .RN_none .. => fsm_raise ENOENT  -- posix/opendir.md ENOENT:1
   | .RN_file .. => fsm_raise ENOTDIR  -- posix/opendir.md ENOTDIR:1
   | .RN_dir .. => fsm_do_nothing)
  ∥ fsop_opendir_checks_perms env rn

-- SibylFS t_fs_spec.lem_cppo:3497
def fsop_opendir_core (_env : environment δ φ ι) (rn : res_name δ φ) : fsmonad ι δ :=
  match rn with
  | .RN_dir d0_ref _ => fsm_return d0_ref
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:3508
def fsop_opendir (env : environment δ φ ι) (rn : res_name δ φ) : fsmonad ι δ :=
  fsop_opendir_checks env rn >>= fun _ => fsop_opendir_core env rn

/-! ## rename -/

-- SibylFS t_fs_spec.lem_cppo:3528
def fsop_rename_checks_rsrc_rdst (env : environment δ φ ι) (rsrc rdst : res_name δ φ) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  fsm_cond_raise ENOENT (is_RN_none rsrc)  -- no src file; posix/rename.md ENOENT:1
  ∥ (match rsrc with
     | .RN_error e _ => fsm_raise e  -- tr/2
     | _ => fsm_do_nothing)
  ∥ (match rdst with
     | .RN_error e _ => fsm_raise e  -- tr/1
     | _ => fsm_do_nothing)
  -- renaming files into non-files
  ∥ fsm_cond_raise EISDIR (is_RN_file rsrc && is_RN_dir rdst)  -- posix/rename.md EISDIR:1
  ∥ fsm_cond_raise ENOTDIR
      (is_RN_file rsrc && is_RN_none rdst && rn_ends_with_slash rdst && !(is_mac_os_x_arch env))
      -- tr/3 similar to tr/5; posix/rename.md ENOTDIR:4
  ∥ fsm_cond_raise ENOENT
      (is_RN_file rsrc && is_RN_none rdst && rn_ends_with_slash rdst &&
        -- Lem: `let rp = (match rdst with RN_none(_,_,rp) -> rp end)`, guarded by `is_RN_none rdst`
        (match rdst with
         | .RN_none _ _ rp =>
           let b0 :=
             let cwd := rp.rp_cwd
             let path := cstring.CS_Some (ty_name_list_to_string rp.rp_nl)
             res_name_is_symlink env.env_ops s0
               (process_path_no_follow_no_trailing_slash env s0 cwd path)
           (is_mac_os_x_arch env && !b0) || is_freebsd_arch env
         | _ => false))
  ∥ fsm_cond_raise ENOTDIR
      (is_RN_file rsrc && is_RN_dir rdst && is_linux_arch env && rn_ends_with_slash rdst)
      -- tr/5 even if empty; arguably a Linux bug? Confirmed non-posix behaviour
  ∥ fsm_cond_raise ENOTDIR (is_RN_dir rsrc && (is_RN_file rdst || is_RN_error rdst))
      -- posix/rename.md ENOTDIR:2
  ∥ fsm_cond_raise ENOTDIR
      (is_linux_arch env && res_name_is_symlink env.env_ops s0 rsrc && rn_ends_with_slash rsrc)
  ∥ fsm_cond_raise ENOTDIR
      (is_linux_arch env && res_name_is_symlink env.env_ops s0 rdst && rn_ends_with_slash rdst)
  ∥ (-- link to a non-empty directory
     match rdst with
     | .RN_dir d0_ref _ =>
       if !(dir_is_empty env.env_ops s0 d0_ref) then fsm_raises [ENOTEMPTY, EEXIST]  -- tr/6 ENOTEMPTY:1
       else fsm_do_nothing
     | _ => fsm_do_nothing)

/-- attempt to rename root? -/
-- SibylFS t_fs_spec.lem_cppo:3590
def fsop_rename_checks_root (env : environment δ φ ι) (rsrc : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rsrc with
  | .RN_dir d0_ref _ =>
    if is_root_dir env.env_ops s0 d0_ref then
      fsm_cond_raises [
        (EBUSY, is_linux_arch env || is_mac_os_x_arch env),
        (EISDIR, is_mac_os_x_arch env || is_freebsd_arch env)]
    else fsm_do_nothing
  | _ => fsm_do_nothing

/-- check that a directory is not renamed into a subdir of itself -/
-- SibylFS t_fs_spec.lem_cppo:3608
def fsop_rename_checks_subdir (_env : environment δ φ ι) (rsrc rdst : res_name δ φ) :
    fsmonad ι ret_value :=
  let rps_opt := match rsrc with | .RN_dir _ rps => some rps | _ => none
  let rpd_opt := match rdst with
    | .RN_dir _ rpd => some rpd
    | .RN_file _ _ _ rpd => some rpd
    | .RN_none _ _ rpd => some rpd
    | .RN_error _ (.mk _ _ (some (.RN_file _ _ _ rpd))) => some rpd
      -- on Linux, this presumably captures rename /tmp/a /tmp/a/f1.txt/
    | .RN_error .. => none
  match rps_opt, rpd_opt with
  | some rps, some rpd => fsm_cond_raise EINVAL (realpath_proper_subdir rps rpd)
    -- posix/rename.md EINVAL:1 ; similar to tr/7
  | _, _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:3630
def fsop_rename_checks_parentdirs (env : environment δ φ ι) (rsrc rdst : res_name δ φ) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  (-- ensure we can get the parent of rsrc (hack: raise EINVAL as in the subdir check)
   match rsrc with
   | .RN_dir d0_ref _ => fsm_cond_raise EINVAL (env.env_ops.fops_get_parent s0 d0_ref).isNone
   | _ => fsm_do_nothing)
  ∥ (-- ensure we can get the parent of rdst (hack: raise a proper error)
     match rdst with
     | .RN_dir d0_ref _ =>
       fsm_cond_raises [
         (ENOTEMPTY, (env.env_ops.fops_get_parent s0 d0_ref).isNone && is_RN_dir rsrc),
         (EEXIST, (env.env_ops.fops_get_parent s0 d0_ref).isNone && is_RN_dir rsrc)]
     | _ => fsm_do_nothing)

-- SibylFS t_fs_spec.lem_cppo:3662
def fsop_rename_checks_perms (env : environment δ φ ι) (rsrc rdst : res_name δ φ) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  (-- write permission for dir of rsrc
   match parent_dir_of_res_name env.env_ops s0 rsrc with
   | none => fsm_do_nothing
   | some d0_ref => fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref)))
     -- posix/rename.md EACCES:2
  ∥ (-- write permission for dir of rdst
     match parent_dir_of_res_name env.env_ops s0 rdst with
     | none => fsm_do_nothing
     | some d0_ref => fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref)))
       -- posix/rename.md EACCES:3
  ∥ (-- restricted delete/rename permission for dir of rsrc
     if res_name_has_restricted_delete_privilege env s0 rsrc then fsm_do_nothing
     else fsm_raises [EPERM, EACCES])  -- posix/rename.md EPERM:1 EACCES:6
  ∥ (-- restricted delete/rename permission for dir of rdst
     if res_name_has_restricted_delete_privilege env s0 rdst then fsm_do_nothing
     else fsm_raises [EPERM, EACCES])
  ∥ (-- write permission for dir rsrc
     match rsrc with
     | .RN_dir d0_ref _ => fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref))
       -- posix/rename.md EACCES:4
     | _ => fsm_do_nothing)
  ∥ (-- write permission for dir rdst
     match rdst with
     | .RN_dir d0_ref _ => fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref))
       -- posix/rename.md EACCES:5
     | _ => fsm_do_nothing)

-- SibylFS t_fs_spec.lem_cppo:3707
def fsop_rename_same_rsrc_rdst (env : environment δ φ ι) (rsrc rdst : res_name δ φ) (s0 : ι) : Bool :=
  match rsrc, rdst with
  | .RN_file .., .RN_file .. =>
    if is_linux_arch env &&
        ((res_name_is_symlink env.env_ops s0 rsrc && rn_ends_with_slash rsrc) ||
         (res_name_is_symlink env.env_ops s0 rdst && rn_ends_with_slash rdst)) then
      -- under linux, eg nonempty_dir1/d2/sl_dotdot_f1.txt/ is not the same as itself!
      false
    else
      res_name_is_symlink env.env_ops s0 rsrc && rn_ends_with_slash rdst
      -- FIXME this isn't right - surely we should check i0_ref and i1_ref
  | .RN_dir d0_ref _, .RN_dir d1_ref _ => env.env_ops.fops_dir_ref_eq s0 d1_ref d0_ref
  | _, _ => false

-- SibylFS t_fs_spec.lem_cppo:3728
def fsop_rename_checks (env : environment δ φ ι) (rsrc rdst : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  if fsop_rename_same_rsrc_rdst env rsrc rdst s0 then fsm_do_nothing  -- posix/rename.md RENAME:3
  else
    fsop_rename_checks_rsrc_rdst env rsrc rdst
    ∥ fsop_rename_checks_root env rsrc
    ∥ fsop_rename_checks_subdir env rsrc rdst
    ∥ fsop_rename_checks_parentdirs env rsrc rdst
    ∥ fsop_rename_checks_perms env rsrc rdst

-- SibylFS t_fs_spec.lem_cppo:3751
def fsop_rename_core (env : environment δ φ ι) (rsrc rdst : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rsrc, rdst with
  | .RN_file d0_ref nsrc _ _, .RN_none d1_ref ndst _ =>
    -- do the move; there is no file ns_dst
    fsm_put_state (env.env_ops.fops_mvfile s0 d0_ref nsrc d1_ref ndst)
  | .RN_file d0_ref nsrc i0_ref _, .RN_file d1_ref ndst i1_ref _ =>
    -- do the move; there is a file name ns_dst
    if env.env_ops.fops_file_ref_eq s0 i1_ref i0_ref then fsm_return .RV_none
      -- tr/4; posix/rename.md RENAME:3
    else fsm_put_state (env.env_ops.fops_mvfile s0 d0_ref nsrc d1_ref ndst)
  | .RN_dir d0_ref _, .RN_none d1_ref ndst _ =>
    -- do the move; there is no file ns_dst
    match env.env_ops.fops_get_parent s0 d0_ref with
    | none => fsm_special Impossible "src was root; can not happen because subdir would be true"
    | some (d0_ref, nsrc) => fsm_put_state (env.env_ops.fops_mvdir s0 d0_ref nsrc d1_ref ndst)
  | .RN_dir d0_ref _, .RN_dir d1_ref _ =>
    -- if same dir, return silently
    if env.env_ops.fops_dir_ref_eq s0 d1_ref d0_ref then fsm_return .RV_none
      -- tr/8 posix/rename.md RENAME:3
    else
      let x := env.env_ops.fops_get_parent s0 d0_ref
      let y := env.env_ops.fops_get_parent s0 d1_ref
      match x, y with
      | none, _ => fsm_special Impossible "impossible 1763"
      | _, none => fsm_special Impossible
          "impossible 1765 rename of dir onto root; can not happen because dst must be nonempty"
      | some (d0_ref', nsrc), some (d1_ref', ndst) =>
        fsm_put_state (env.env_ops.fops_mvdir s0 d0_ref' nsrc d1_ref' ndst)
  | _, _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:3792
def fsop_rename (env : environment δ φ ι) (rsrc rdst : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  let (rsrc, rdst) :=
    if is_mac_os_x_arch env then (mac_os_x_map_rpath env s0 rsrc, mac_os_x_map_rpath env s0 rdst)
    else (rsrc, rdst)
  fsop_rename_checks env rsrc rdst >>= fun _ => fsop_rename_core env rsrc rdst

/-! ## rmdir -/

/-- we want to remove d0_ref, which lives in dir d1_ref -/
-- SibylFS t_fs_spec.lem_cppo:3809
def fsop_rmdir_checks_perms (env : environment δ φ ι) (d0_ref d1_ref : δ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d1_ref))
    -- posix/rmdir.md EACCES:2
  ∥ (let arch := architecture_of_ty_arch env.env_arch
     let arch_allows_removing_writable := arch.arch_allows_removing_from_protected_dir_if_writeable
     let delete_ok :=
       env.env_prms.cp_has_dir_restricted_delete_privilege arch_allows_removing_writable s0 d1_ref d0_ref
     if delete_ok then fsm_do_nothing
     else fsm_raises [EPERM, EACCES])  -- posix/rmdir.md EPERM:1 EACCES:3

-- SibylFS t_fs_spec.lem_cppo:3829
def fsop_rmdir_checks (env : environment δ φ ι) (rpath : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file .. => fsm_raise ENOTDIR  -- posix/rmdir.md ENOTDIR:1
  | .RN_none .. => fsm_raise ENOENT  -- posix/rmdir.md ENOENT:1
  | .RN_error e _ => fsm_raise e
  | .RN_dir d0_ref _ =>
    (if !(dir_is_empty env.env_ops s0 d0_ref) then fsm_raises [ENOTEMPTY, EEXIST]
     else fsm_do_nothing)
    ∥ (match env.env_ops.fops_get_parent s0 d0_ref with
       | none =>
         if is_linux_arch env || is_mac_os_x_arch env then fsm_raise EBUSY
         else fsm_special Implementation_defined
           "rmdir: attempt to remove root; implementation defined behaviour; may throw EBUSY or remove the root directory; see posix/rmdir.md EBUSY:1"
       | some (d1_ref, _) => fsop_rmdir_checks_perms env d0_ref d1_ref)

-- SibylFS t_fs_spec.lem_cppo:3859
def fsop_rmdir_core (env : environment δ φ ι) (rpath : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_dir d0_ref _ =>
    match env.env_ops.fops_get_parent s0 d0_ref with
    | none => fsm_special Impossible "error raised before"
    | some (d1_ref, n) =>
      let s1 := env.env_ops.fops_unlink s0 d1_ref n
      fsm_put_state s1
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:3876
def fsop_rmdir (env : environment δ φ ι) (rpath : res_name δ φ) : fsmonad ι ret_value :=
  fsop_rmdir_checks env rpath >>= fun _ => fsop_rmdir_core env rpath

/-! ## stat -/

-- SibylFS t_fs_spec.lem_cppo:3890
def fsop_stat_checks (_ops : fs_ops δ φ ι) (rn : res_name δ φ) : fsmonad ι ret_value :=
  match rn with
  | .RN_error e _ => fsm_raise e
  | .RN_none .. => fsm_raise ENOENT
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:3902
def fsop_stat_core (ops : fs_ops δ φ ι) (rn : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rn with
  | .RN_file _ _ i0_ref _ => fsm_return (.RV_stats (ops.fops_stat_file s0 i0_ref))
  | .RN_dir d0_ref _ => fsm_return (.RV_stats (ops.fops_stat_dir s0 d0_ref))
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:3913
def fsop_stat (ops : fs_ops δ φ ι) (rn : res_name δ φ) : fsmonad ι ret_value :=
  fsop_stat_checks ops rn >>= fun _ => fsop_stat_core ops rn

/-! ## lstat -/

-- SibylFS t_fs_spec.lem_cppo:3927
def fsop_lstat (ops : fs_ops δ φ ι) (rn : res_name δ φ) : fsmonad ι ret_value :=
  fsop_stat_checks ops rn >>= fun _ => fsop_stat_core ops rn

/-! ## truncate -/

-- SibylFS t_fs_spec.lem_cppo:3939
def fsop_truncate_checks_perms (env : environment δ φ ι) (rpath : res_name δ φ) (_len : Int) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file _ _ i0_ref _ =>
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_file_write_permission s0 i0_ref))
    -- posix/truncate.md EACCES:2
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:3949
def fsop_truncate_checks (env : environment δ φ ι) (rpath : res_name δ φ) (len : Int) :
    fsmonad ι ret_value :=
  fsm_cond_raise EINVAL (len < 0)  -- posix/truncate.md EINVAL:1
  ∥ (match rpath with
     | .RN_error e _ => fsm_raise e
     | .RN_none .. => fsm_raise ENOENT  -- posix/truncate.md ENOENT:1
     | .RN_dir .. => fsm_raise EISDIR  -- posix/truncate.md EISDIR:1
     | .RN_file .. => fsm_do_nothing)
  ∥ fsop_truncate_checks_perms env rpath len

-- SibylFS t_fs_spec.lem_cppo:3966
def fsop_truncate_core (env : environment δ φ ι) (rpath : res_name δ φ) (len : Int) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file _ _ i0_ref _ =>
    let len := len.toNat
    let (s0, res) := env.env_ops.fops_read s0 i0_ref
    let bs := dest_RV_bytes res
    -- create a new array, of length len, with same contents
    let bs' := T_list_array.resize bs len
    let s0 := env.env_ops.fops_write s0 i0_ref bs'
    fsm_put_state s0
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:3987
def fsop_truncate (env : environment δ φ ι) (rpath : res_name δ φ) (len : Int) : fsmonad ι ret_value :=
  let default (rpath : res_name δ φ) :=
    fsop_truncate_checks env rpath len >>= fun _ => fsop_truncate_core env rpath len
  match rpath, is_mac_os_x_arch env with
  | .RN_error .ENOTDIR (.mk _ (some _) (some fopt)), true =>
    -- mac os x can resolve nonempty_dir1/d2/sl_dotdot_f1.txt/ to a file FIXME non-posix behaviour
    fsm_choice (default fopt) (default rpath)
  | _, _ => default rpath

/-! ## unlink -/

-- SibylFS t_fs_spec.lem_cppo:4008
def fsop_unlink_checks_perms (env : environment δ φ ι) (rpath : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file d0_ref _ i0_ref _ =>
    -- check permissions
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref))
      -- posix/unlink.md EACCES:2
    ∥ (let arch := architecture_of_ty_arch env.env_arch
       let arch_allows_removing_writable := arch.arch_allows_removing_from_protected_dir_if_writeable
       let delete_ok :=
         env.env_prms.cp_has_file_restricted_delete_privilege arch_allows_removing_writable s0 d0_ref i0_ref
       if delete_ok then fsm_do_nothing
       else fsm_raises [EPERM, EACCES])  -- posix/unlink.md EPERM:2 EACCES:3
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:4030
def fsop_unlink_checks (env : environment δ φ ι) (rpath : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  (match rpath with
   | .RN_error e _ => fsm_raise e
   | .RN_none .. =>
     fsm_cond_raises [(ENOENT, true),  -- posix/unlink.md ENOENT:1
       (ENOTDIR, is_linux_arch env && rn_ends_with_slash rpath)]  -- FIXME tr/25
   | .RN_dir .. =>
     fsm_cond_raises [(EISDIR, is_linux_arch env), (EPERM, true)]  -- posix/unlink.md EPERM:1
   | .RN_file .. =>
     fsm_cond_raise ENOTDIR
       (is_linux_arch env && res_name_is_symlink env.env_ops s0 rpath && rn_ends_with_slash rpath))
  ∥ fsop_unlink_checks_perms env rpath

-- SibylFS t_fs_spec.lem_cppo:4050
def fsop_unlink_core (env : environment δ φ ι) (rpath : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file d0_ref n _ _ =>
    let s0 := env.env_ops.fops_unlink s0 d0_ref n
    fsm_put_state s0
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:4063
def fsop_unlink (env : environment δ φ ι) (rpath : res_name δ φ) : fsmonad ι ret_value :=
  let default (rpath : res_name δ φ) :=
    fsop_unlink_checks env rpath >>= fun _ => fsop_unlink_core env rpath
  match rpath, is_mac_os_x_arch env with
  | .RN_error .ENOTDIR (.mk _ (some _) (some fopt)), true =>
    -- mac os x can resolve sl_f1.txt/ to a file FIXME non-posix behaviour
    fsm_choice (default fopt) (default rpath)
  | _, _ => default rpath

/-! ## chmod -/

-- SibylFS t_fs_spec.lem_cppo:4082
def fsop_chmod_checks_perms (env : environment δ φ ι) (rpath : res_name δ φ) (_perm : file_perm) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file _ _ i0_ref _ => fsm_cond_raise EPERM (!(env.env_prms.cp_has_file_chmod_permission s0 i0_ref))
  | .RN_dir d0_ref _ => fsm_cond_raise EPERM (!(env.env_prms.cp_has_dir_chmod_permission s0 d0_ref))
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:4095
def fsop_chmod_checks (env : environment δ φ ι) (rpath : res_name δ φ) (perm : file_perm) :
    fsmonad ι ret_value :=
  (match rpath with
   | .RN_error e _ => fsm_raise e
   | .RN_none .. => fsm_raise ENOENT  -- posix/chmod.md ENOENT:1
   | .RN_dir .. => fsm_do_nothing
   | .RN_file .. => fsm_do_nothing)
  ∥ fsop_chmod_checks_perms env rpath perm

-- SibylFS t_fs_spec.lem_cppo:4109
def fsop_chmod_core (env : environment δ φ ι) (rpath : res_name δ φ) (perm : file_perm) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file _ _ i0_ref _ =>
    let s1 := env.env_perm_ops.pops_set_perm_file s0 perm i0_ref
    fsm_put_state s1
  | .RN_dir d0_ref _ =>
    let s1 := env.env_perm_ops.pops_set_perm_dir s0 perm d0_ref
    fsm_put_state s1
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:4130
def fsop_chmod (env : environment δ φ ι) (rpath : res_name δ φ) (perm : file_perm) :
    fsmonad ι ret_value :=
  fsop_chmod_checks env rpath perm >>= fun _ => fsop_chmod_core env rpath perm

/-! ## chown -/

-- SibylFS t_fs_spec.lem_cppo:4143
def fsop_chown_checks_perms (env : environment δ φ ι) (rpath : res_name δ φ) (_u : uid) (_g : gid) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file _ _ i0_ref _ => fsm_cond_raise EPERM (!(env.env_prms.cp_has_file_chown_permission s0 i0_ref))
  | .RN_dir d0_ref _ => fsm_cond_raise EPERM (!(env.env_prms.cp_has_dir_chown_permission s0 d0_ref))
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:4156
def fsop_chown_checks (env : environment δ φ ι) (rpath : res_name δ φ) (u : uid) (g : gid) :
    fsmonad ι ret_value :=
  (match rpath with
   | .RN_error e _ => fsm_raise e
   | .RN_none .. => fsm_raise ENOENT  -- posix/chown.md ENOENT:1
   | .RN_dir .. => fsm_do_nothing
   | .RN_file .. => fsm_do_nothing)
  ∥ fsop_chown_checks_perms env rpath u g

-- SibylFS t_fs_spec.lem_cppo:4170
def fsop_chown_core (env : environment δ φ ι) (rpath : res_name δ φ) (u : uid) (g : gid) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rpath with
  | .RN_file _ _ i0_ref _ =>
    let s1 := env.env_perm_ops.pops_chown_file s0 (u, g) i0_ref
    fsm_put_state s1
  | .RN_dir d0_ref _ =>
    let s1 := env.env_perm_ops.pops_chown_dir s0 (u, g) d0_ref
    fsm_put_state s1
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:4191
def fsop_chown (env : environment δ φ ι) (rpath : res_name δ φ) (u : uid) (g : gid) :
    fsmonad ι ret_value :=
  fsop_chown_checks env rpath u g >>= fun _ => fsop_chown_core env rpath u g

/-! ## pwrite -/

-- SibylFS t_fs_spec.lem_cppo:4202
def fsop_pwrite_checks (_ops : fs_ops δ φ ι) (ent : entry δ φ) (_bs : ty_bytes) (_len : Nat)
    (ofs : off_t) : fsmonad ι ret_value :=
  fsm_cond_raise EINVAL (ofs < 0)  -- invariant: offsets can never be < 0
  ∥ fsm_cond_raise EISDIR (is_dir_ref_entry ent)
    -- posix does not allow writing to a dir (write.md EBADF:1 + open.md EISDIR:1)

/-- Lem's `list_array_write` fails (`failwith`) when asked to copy more bytes than `bs` holds
(`len > dim bs`); we report that as `Impossible` (see `T_list_array.list_array_write`). -/
-- SibylFS t_fs_spec.lem_cppo:4216
def fsop_pwrite_core (ops : fs_ops δ φ ι) (ent : entry δ φ) (bs : ty_bytes) (len : Nat)
    (ofs : off_t) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match ent with
  | .Dir_ref_entry _ => fsm_special Impossible "error raised before"
  | .File_ref_entry i0_ref =>
    if len = 0 then
      -- Gidon Ernst: a write of 0 bytes beyond the size of the file is a no-op
      fsm_return (.RV_num 0)
    else
      let (s1, res) := ops.fops_read s0 i0_ref
      let bs' := dest_RV_bytes res
      -- non-deterministically choose the amount of data to write, if an interrupt occurs during
      -- writing or the file-size reaches some limit write might not write all the data given.
      fsm_choose_nat len >>= fun len_written =>
      match T_list_array.list_array_write (bs, 0, len_written) (bs', ofs.toNat) with
      | none => fsm_special Impossible "list_array_write: source shorter than len"
      | some bs'' =>
        let s2 := ops.fops_write s1 i0_ref bs''
        fsm_put_state_return s2 (.RV_num len_written)

-- SibylFS t_fs_spec.lem_cppo:4243
def fsop_pwrite (ops : fs_ops δ φ ι) (ent : entry δ φ) (bs : ty_bytes) (len : Nat) (ofs : off_t) :
    fsmonad ι ret_value :=
  fsop_pwrite_checks ops ent bs len ofs >>= fun _ => fsop_pwrite_core ops ent bs len ofs

/-! ## pwrite with resolved name -/

-- SibylFS t_fs_spec.lem_cppo:4258
def fsop_pwrite_rn_checks_perms (env : environment δ φ ι) (rn : res_name δ φ) (_bs : ty_bytes)
    (_len : Nat) (_ofs : off_t) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match rn with
  | .RN_file _ _ i0_ref _ =>
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_file_write_permission s0 i0_ref))  -- guessing here
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:4268
def fsop_pwrite_rn_checks (env : environment δ φ ι) (rn : res_name δ φ) (bs : ty_bytes) (len : Nat)
    (ofs : off_t) : fsmonad ι ret_value :=
  fsm_cond_raise EINVAL (ofs < 0)
  ∥ (match rn with
     | .RN_error e _ => fsm_raise e
     | .RN_none .. => fsm_raise ENOENT
     | .RN_dir .. => fsm_raise EISDIR
     | .RN_file _ _ i0_ref _ => fsop_pwrite_checks env.env_ops (.File_ref_entry i0_ref) bs len ofs)
  ∥ fsop_pwrite_rn_checks_perms env rn bs len ofs

-- SibylFS t_fs_spec.lem_cppo:4288
def fsop_pwrite_rn_core (env : environment δ φ ι) (rn : res_name δ φ) (bs : ty_bytes) (len : Nat)
    (ofs : off_t) : fsmonad ι ret_value :=
  fsm_get_state >>= fun _ =>
  match rn with
  | .RN_file _ _ i0_ref _ => fsop_pwrite_core env.env_ops (.File_ref_entry i0_ref) bs len ofs
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:4303
def fsop_pwrite_rn (env : environment δ φ ι) (rn : res_name δ φ) (bs : ty_bytes) (len : Nat)
    (ofs : off_t) : fsmonad ι ret_value :=
  fsop_pwrite_rn_checks env rn bs len ofs >>= fun _ => fsop_pwrite_rn_core env rn bs len ofs

/-! ## symlink -/

-- SibylFS t_fs_spec.lem_cppo:4316
def fsop_symlink_checks_perms (env : environment δ φ ι) (_src : ty_bytes) (dst : res_name δ φ) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match dst with
  | .RN_none d0_ref _ _ =>
    fsm_cond_raise EACCES (!(env.env_prms.cp_has_dir_write_permission s0 d0_ref))
    -- posix/symlink.md EACCES:1
  | _ => fsm_do_nothing

-- SibylFS t_fs_spec.lem_cppo:4326
def fsop_symlink_checks (env : environment δ φ ι) (src : ty_bytes) (dst : res_name δ φ) :
    fsmonad ι ret_value :=
  (match dst with
   | .RN_error e _ => fsm_raise e
   | .RN_dir .. => fsm_raise EEXIST  -- posix/symlink.md EEXISTS:1
   | .RN_file .. => fsm_raise EEXIST  -- posix/symlink.md EEXISTS:1
   | .RN_none .. =>
     -- mac: symlink xyz /slink_2/ returns ENOENT; FIXME non-posix behaviour?
     if (is_linux_arch env || is_mac_os_x_arch env) && rn_ends_with_slash dst then
       fsm_raise ENOENT  -- adhoc_symlink_tests
     else fsm_do_nothing)
  ∥ fsop_symlink_checks_perms env src dst

-- SibylFS t_fs_spec.lem_cppo:4347
def fsop_symlink_core (env : environment δ φ ι) (src : ty_bytes) (dst : res_name δ φ) :
    fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match dst with
  | .RN_none d0_ref n _ =>
    let perm : file_perm := if is_freebsd_arch env then .File_perm 0o755 else .File_perm 0o777
    let s1 := env.env_ops.fops_symlink s0 d0_ref n src perm
    fsm_put_state s1
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:4361
def fsop_symlink (env : environment δ φ ι) (src : ty_bytes) (dst : res_name δ φ) :
    fsmonad ι ret_value :=
  fsop_symlink_checks env src dst >>= fun _ => fsop_symlink_core env src dst

/-! ## readlink

Notice, that readlink does not check for any read permission on the link itself. readlinkat
however does. -/

-- SibylFS t_fs_spec.lem_cppo:4375
def fsop_readlink_checks (env : environment δ φ ι) (src : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match src with
  | .RN_error e _ => fsm_raise e
  | .RN_dir .. => fsm_raise EINVAL
  | .RN_none .. => fsm_raise ENOENT
  | .RN_file _ _ i0_ref _ =>
    let ss := env.env_ops.fops_stat_file s0 i0_ref
    fsm_cond_raise EINVAL (ss.st_kind != .S_IFLNK)

-- SibylFS t_fs_spec.lem_cppo:4388
def fsop_readlink_core (env : environment δ φ ι) (src : res_name δ φ) : fsmonad ι ret_value :=
  fsm_get_state >>= fun s0 =>
  match src with
  | .RN_file _ _ i0_ref _ =>
    let bs := env.env_ops.fops_readlink s0 i0_ref
    fsm_return (.RV_bytes bs)
  | _ => fsm_special Impossible "error raised before"

-- SibylFS t_fs_spec.lem_cppo:4401
def fsop_readlink (env : environment δ φ ι) (src : res_name δ φ) : fsmonad ι ret_value :=
  fsop_readlink_checks env src >>= fun _ => fsop_readlink_core env src

/-! ## Fs_commands (a kind of interface to Fs_operations) -/

-- SibylFS t_fs_spec.lem_cppo:4422
abbrev fs_link := @fsop_link δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4423
abbrev fs_mkdir := @fsop_mkdir δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4424
abbrev fs_open_close := @fsop_open_close δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4425
abbrev fs_pread := @fsop_pread_rn δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4426
abbrev fs_pwrite := @fsop_pwrite_rn δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4427
abbrev fs_readlink := @fsop_readlink δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4428
abbrev fs_rename := @fsop_rename δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4429
abbrev fs_rmdir := @fsop_rmdir δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4430
abbrev fs_stat := @fsop_stat δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4431
abbrev fs_lstat := @fsop_lstat δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4432
abbrev fs_symlink := @fsop_symlink δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4433
abbrev fs_truncate := @fsop_truncate δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4434
abbrev fs_unlink := @fsop_unlink δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4435
abbrev fs_chown := @fsop_chown δ φ ι
-- SibylFS t_fs_spec.lem_cppo:4436
abbrev fs_chmod := @fsop_chmod δ φ ι

/-! ## Fs_transition_system -/

-- SibylFS t_fs_spec.lem_cppo:4455
def ty_fs_ext_command_to_fsmonad (env : environment δ φ ι) :
    ty_fs_ext_command δ φ → fsmonad ι ret_value
  | .FS_OPEN_CLOSE p fs mo => fs_open_close env p fs mo
  | .FS_PREAD p len_ ofs => fs_pread env p len_ ofs
  | .FS_PWRITE p bs len_ ofs => fs_pwrite env p bs len_ ofs

/-- [ty_fs_command_to_fsmonad env cmd] returns the monad operation for command [cmd] in
environment [env]. -/
-- SibylFS t_fs_spec.lem_cppo:4467
def ty_fs_command_to_fsmonad (env : environment δ φ ι) : ty_fs_command δ φ → fsmonad ι ret_value
  | .FS_LINK s d => fs_link env s d
  | .FS_MKDIR s p => fs_mkdir env s p
  | .FS_READLINK p => fs_readlink env p
  | .FS_RENAME s d => fs_rename env s d
  | .FS_RMDIR p => fs_rmdir env p
  | .FS_STAT p => fs_stat env.env_ops p
  | .FS_LSTAT p => fs_lstat env.env_ops p
  | .FS_SYMLINK s d => fs_symlink env s d
  | .FS_TRUNCATE p l => fs_truncate env p l
  | .FS_UNLINK p => fs_unlink env p
  | .FS_CHMOD s p => fs_chmod env s p
  | .FS_CHOWN s u g => fs_chown env s u g
  | .FS_EXTENDED_CMD cmd' => ty_fs_ext_command_to_fsmonad env cmd'

-- SibylFS t_fs_spec.lem_cppo:4488
def fs_trans (env : environment δ φ ι) (s0 : ι) (cmd : ty_fs_command δ φ) :
    Finset (monad_state ι ret_value) :=
  let m := ty_fs_command_to_fsmonad env cmd
  run_fsmonad m s0


end

end RV64.User.Env.Sibyl
