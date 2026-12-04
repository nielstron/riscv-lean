import RISCV.User.Env.Sibyl.Arch

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_fs_spec.lem_cppo`, module `Fs_permissions` (lines 1620-1934, `aspect_perms`).
ISC license; see `Prelude.lean` for the notice.
-/

/-! # Operations concerned with file permissions (`Fs_permissions`) -/

namespace RV64.User.Env.Sibyl

/-! ## Constants for file permissions -/

/-- Read, write, execute/search by owner. -/
-- SibylFS t_fs_spec.lem_cppo:1627
def S_IRWXU : file_perm := .File_perm 0o0700
/-- Read permission, owner. -/
-- SibylFS t_fs_spec.lem_cppo:1628
def S_IRUSR : file_perm := .File_perm 0o0400
/-- Write permission, owner. -/
-- SibylFS t_fs_spec.lem_cppo:1629
def S_IWUSR : file_perm := .File_perm 0o0200
/-- Execute/search permission, owner. -/
-- SibylFS t_fs_spec.lem_cppo:1630
def S_IXUSR : file_perm := .File_perm 0o0100
-- SibylFS t_fs_spec.lem_cppo:1632
def S_IRWXG : file_perm := .File_perm 0o0070
-- SibylFS t_fs_spec.lem_cppo:1633
def S_IRGRP : file_perm := .File_perm 0o0040
-- SibylFS t_fs_spec.lem_cppo:1634
def S_IWGRP : file_perm := .File_perm 0o0020
-- SibylFS t_fs_spec.lem_cppo:1635
def S_IXGRP : file_perm := .File_perm 0o0010
-- SibylFS t_fs_spec.lem_cppo:1637
def S_IRWXO : file_perm := .File_perm 0o0007
-- SibylFS t_fs_spec.lem_cppo:1638
def S_IROTH : file_perm := .File_perm 0o0004
-- SibylFS t_fs_spec.lem_cppo:1639
def S_IWOTH : file_perm := .File_perm 0o0002
-- SibylFS t_fs_spec.lem_cppo:1640
def S_IXOTH : file_perm := .File_perm 0o0001
/-- Set-user-ID on execution. -/
-- SibylFS t_fs_spec.lem_cppo:1642
def S_ISUID : file_perm := .File_perm 0o4000
/-- Set-group-ID on execution. -/
-- SibylFS t_fs_spec.lem_cppo:1643
def S_ISGID : file_perm := .File_perm 0o2000
/-- On directories, restricted deletion flag -/
-- SibylFS t_fs_spec.lem_cppo:1644
def S_ISVTX : file_perm := .File_perm 0o1000

/-! ## Some operations on file permissions -/

-- SibylFS t_fs_spec.lem_cppo:1652
def combine_file_perms (pl : List file_perm) : file_perm :=
  .File_perm (pl.foldl (fun i p => i ||| dest_file_perm p) 0)

/-- the Posix defined file permissions only use the lower 12 bits. Some functions need to be able
to check, whether further (implementation specific) bits are present. -/
-- SibylFS t_fs_spec.lem_cppo:1659
def contains_implementation_specific_file_perms (p : file_perm) : Bool :=
  !((dest_file_perm p &&& ~~~0o07777) = 0)

/-- [set_file_perms org_perm new_perm] updates the permission [org_perm] to now contain also the
permissions [new_perm] -/
-- SibylFS t_fs_spec.lem_cppo:1664
def set_file_perms (org_perm new_perm : file_perm) : file_perm :=
  .File_perm (dest_file_perm org_perm ||| dest_file_perm new_perm)

/-- [unset_file_perms org_perm new_perm] updates the permission [org_perm] to remove the
permissions [new_perm] -/
-- SibylFS t_fs_spec.lem_cppo:1668
def unset_file_perms (org_perm new_perm : file_perm) : file_perm :=
  .File_perm (dest_file_perm org_perm &&& ~~~(dest_file_perm new_perm))

/-- [check_file_perms perm check_perm] checks whether the permission [perm] contains permissions
[check_perm] -/
-- SibylFS t_fs_spec.lem_cppo:1672
def check_file_perms (perm check_perm : file_perm) : Bool :=
  (dest_file_perm perm &&& dest_file_perm check_perm) = dest_file_perm check_perm

/-! ## Check whether a user has certain permissions -/

-- SibylFS t_fs_spec.lem_cppo:1680
inductive permission_type | Perm_read | Perm_write | Perm_execute_search
  deriving DecidableEq, Repr

-- SibylFS t_fs_spec.lem_cppo:1684
def permission_type_to_user_perm : permission_type → file_perm
  | .Perm_read => S_IRUSR
  | .Perm_write => S_IWUSR
  | .Perm_execute_search => S_IXUSR

-- SibylFS t_fs_spec.lem_cppo:1691
def permission_type_to_group_perm : permission_type → file_perm
  | .Perm_read => S_IRGRP
  | .Perm_write => S_IWGRP
  | .Perm_execute_search => S_IXGRP

-- SibylFS t_fs_spec.lem_cppo:1698
def permission_type_to_other_perm : permission_type → file_perm
  | .Perm_read => S_IROTH
  | .Perm_write => S_IWOTH
  | .Perm_execute_search => S_IXOTH

section
variable {δ φ ι : Type}

/-- [uid_check_permission ops s0 uid pt stat] checks whether in the state [s0] the user [uid] has
permission of type [pt] on a file or directory with stats [stat]. -/
-- SibylFS t_fs_spec.lem_cppo:1714
def uid_check_permission (_env : environment δ φ ι) (is_user_in_group : uid → gid → Bool)
    (u : uid) (pt : permission_type) (stat : ty_stats) : Bool :=
  let perm_check :=
    if u = stat.st_uid then permission_type_to_user_perm pt
    else if is_user_in_group u stat.st_gid then permission_type_to_group_perm pt
    else permission_type_to_other_perm pt
  check_file_perms stat.st_perm perm_check

/-! ## Check-permission records -/

/-- full_permissions grants all permissions, effectively, it turns off permission checking -/
-- SibylFS t_fs_spec.lem_cppo:1737
def full_permissions : check_permissions δ φ ι where
  cp_get_umask _ := .File_perm 0o0000  -- don't restrict anything
  cp_get_euid _ := root_uid
  cp_get_egid _ := root_gid
  cp_has_dir_search_permission _ _ := true
  cp_has_dir_read_permission _ _ := true
  cp_has_dir_write_permission _ _ := true
  cp_has_dir_chmod_permission _ _ := true
  cp_has_dir_chown_permission _ _ := true
  cp_has_file_execute_permission _ _ := true
  cp_has_file_read_permission _ _ := true
  cp_has_file_write_permission _ _ := true
  cp_has_file_chmod_permission _ _ := true
  cp_has_file_chown_permission _ _ := true
  cp_has_dir_link_create_privilege _ _ := true
  cp_has_dir_restricted_delete_privilege _ _ _ _ := true
  cp_has_file_restricted_delete_privilege _ _ _ _ := true

/-- check whether anyone is allowed to execute the file -/
-- SibylFS t_fs_spec.lem_cppo:1772
def anyone_has_file_execute_permission (ops : fs_ops δ φ ι) (s0 : ι) (i0_ref : φ) : Bool :=
  let i0_stats := ops.fops_stat_file s0 i0_ref
  let i0_perms := i0_stats.st_perm
  check_file_perms i0_perms S_IXUSR || check_file_perms i0_perms S_IXGRP ||
    check_file_perms i0_perms S_IXOTH

/-- superuser_permissions models the permissions of a superuser. Only a tiny bit more restrictive
than full_permissions (e.g. when asking for execute permission) -/
-- SibylFS t_fs_spec.lem_cppo:1785
def superuser_permissions (ops : fs_ops δ φ ι) (u : uid) (g : gid) (umask : file_perm) :
    check_permissions δ φ ι :=
  { (full_permissions : check_permissions δ φ ι) with
    cp_get_euid := fun _ => u
    cp_get_egid := fun _ => g
    cp_has_file_execute_permission := anyone_has_file_execute_permission ops
    -- allow superusers to create links to dirs, posix/link.md EPERM:1
    cp_has_dir_link_create_privilege := fun _ _ => true
    cp_get_umask := fun _ => umask }

/-! ## uid_permissions -/

-- SibylFS t_fs_spec.lem_cppo:1805
def uid_has_dir_permission (env : environment δ φ ι) (in_group : uid → gid → Bool) (u : uid)
    (pt : permission_type) (s0 : ι) (d0_ref : δ) : Bool :=
  let d0_stats := env.env_ops.fops_stat_dir s0 d0_ref
  uid_check_permission env in_group u pt d0_stats

-- SibylFS t_fs_spec.lem_cppo:1813
def uid_has_file_permission (env : environment δ φ ι) (in_group : uid → gid → Bool) (u : uid)
    (pt : permission_type) (s0 : ι) (i0_ref : φ) : Bool :=
  let i0_stats := env.env_ops.fops_stat_file s0 i0_ref
  uid_check_permission env in_group u pt i0_stats

/-- implements the check, whether a file or directory can be deleted from a protected directory
(see posix/dir_protect.md). -/
-- SibylFS t_fs_spec.lem_cppo:1827
def uid_has_restricted_delete_privilege (env : environment δ φ ι) (in_group : uid → gid → Bool)
    (u : uid) (allow_write : Bool) (dir_stats file_stats : ty_stats) : Bool :=
  -- abort if there is no write permission on the directory (see e.g. posix/rename.md EACCES:2
  -- EPERM:1).
  if !(uid_check_permission env in_group u .Perm_write dir_stats) then true else
  -- Similarly abort, if the parent directory is not protected.
  let dir_is_protected := check_file_perms dir_stats.st_perm S_ISVTX
  if !dir_is_protected then true else
    (u = file_stats.st_uid) || (u = dir_stats.st_uid) ||
      (allow_write && uid_check_permission env in_group u .Perm_write file_stats)

-- SibylFS t_fs_spec.lem_cppo:1849
def uid_has_dir_restricted_delete_privilege (env : environment δ φ ι)
    (in_group : uid → gid → Bool) (u : uid) (allow_write : Bool) (s0 : ι)
    (parent_dir_ref dir_ref : δ) : Bool :=
  let parent_dir_stats := env.env_ops.fops_stat_dir s0 parent_dir_ref
  let dir_stats := env.env_ops.fops_stat_dir s0 dir_ref
  uid_has_restricted_delete_privilege env in_group u allow_write parent_dir_stats dir_stats

-- SibylFS t_fs_spec.lem_cppo:1859
def uid_has_file_restricted_delete_privilege (env : environment δ φ ι)
    (in_group : uid → gid → Bool) (u : uid) (allow_write : Bool) (s0 : ι)
    (parent_dir_ref : δ) (file_ref : φ) : Bool :=
  let parent_dir_stats := env.env_ops.fops_stat_dir s0 parent_dir_ref
  let file_stats := env.env_ops.fops_stat_file s0 file_ref
  uid_has_restricted_delete_privilege env in_group u allow_write parent_dir_stats file_stats

-- SibylFS t_fs_spec.lem_cppo:1869
def uid_owns_file (env : environment δ φ ι) (u : uid) (s0 : ι) (file_ref : φ) : Bool :=
  let file_stats := env.env_ops.fops_stat_file s0 file_ref
  file_stats.st_uid = u

-- SibylFS t_fs_spec.lem_cppo:1878
def uid_owns_dir (env : environment δ φ ι) (u : uid) (s0 : ι) (dir_ref : δ) : Bool :=
  let file_stats := env.env_ops.fops_stat_dir s0 dir_ref
  file_stats.st_uid = u

-- SibylFS t_fs_spec.lem_cppo:1887
def uid_permissions (env : environment δ φ ι) (in_group : uid → gid → Bool) (u : uid) (g : gid)
    (umask : file_perm) : check_permissions δ φ ι where
  cp_get_umask _ := umask
  cp_get_euid _ := u
  cp_get_egid _ := g
  cp_has_dir_search_permission := uid_has_dir_permission env in_group u .Perm_execute_search
  cp_has_dir_read_permission := uid_has_dir_permission env in_group u .Perm_read
  cp_has_dir_write_permission := uid_has_dir_permission env in_group u .Perm_write
  cp_has_dir_chmod_permission := uid_owns_dir env u
  cp_has_dir_chown_permission := uid_owns_dir env u
  cp_has_file_execute_permission := uid_has_file_permission env in_group u .Perm_execute_search
  cp_has_file_read_permission := uid_has_file_permission env in_group u .Perm_read
  cp_has_file_write_permission := uid_has_file_permission env in_group u .Perm_write
  cp_has_file_chmod_permission := uid_owns_file env u
  cp_has_file_chown_permission := uid_owns_file env u
  cp_has_dir_link_create_privilege _ _ := false
  cp_has_dir_restricted_delete_privilege := uid_has_dir_restricted_delete_privilege env in_group u
  cp_has_file_restricted_delete_privilege := uid_has_file_restricted_delete_privilege env in_group u

/-! ## User management -/

-- SibylFS t_fs_spec.lem_cppo:1916
def get_uids_in_gid (s : ty_os_state δ φ ι) (g : gid) : Finset uid :=
  match fmap_lookup s.oss_group_table g with
  | none => finset_empty ()
  | some uids => uids

-- SibylFS t_fs_spec.lem_cppo:1923
def is_uid_in_gid (s : ty_os_state δ φ ι) (u : uid) (g : gid) : Bool :=
  finset_mem u (get_uids_in_gid s g)

-- SibylFS t_fs_spec.lem_cppo:1927
def add_uid_to_gid (s : ty_os_state δ φ ι) (u : uid) (g : gid) : ty_os_state δ φ ι :=
  let current_uids := get_uids_in_gid s g
  let new_uids := finset_insert u current_uids
  let new_groups := fmap_update s.oss_group_table (g, new_uids)
  { s with oss_group_table := new_groups }

end

end RV64.User.Env.Sibyl
