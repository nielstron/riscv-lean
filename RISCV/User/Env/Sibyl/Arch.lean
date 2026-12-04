import RISCV.User.Env.Sibyl.Types

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_fs_spec.lem_cppo`, module `Fs_arch` (lines 1292-1611). ISC license; see
`Prelude.lean` for the notice.
-/

/-! # Architecture-specific definitions (`Fs_arch`) -/

namespace RV64.User.Env.Sibyl

open open_flag

/-! ## Encoding of open-flags -/

/-- taken from Linux/include/uapi/asm-generic/fcntl.h -/
-- SibylFS t_fs_spec.lem_cppo:1302
def linux_int_of_open_flag : open_flag → Option int_open_flags
  | O_EXEC => none
  -- non-posix: O_RDONLY is represented by the absence of other bits
  | O_RDONLY => none
  | O_WRONLY => some 0o00000001
  | O_RDWR => some 0o00000002
  | O_SEARCH => none
  | O_CREAT => some 0o00000100
  | O_EXCL => some 0o00000200
  | O_NOCTTY => some 0o00000400
  | O_TRUNC => some 0o00001000
  | O_APPEND => some 0o00002000
  | O_NONBLOCK => some 0o00004000
  | O_RSYNC => none
  | O_SYNC => none
  | O_DSYNC => some 0o00010000
  | O_DIRECTORY => some 0o00200000
  | O_NOFOLLOW => some 0o00400000
  | O_CLOEXEC => some 0o02000000
  | O_TTY_INIT => none

/-- taken from Xcode/.../usr/include/sys/fcntl.h -/
-- SibylFS t_fs_spec.lem_cppo:1331
def mac_int_of_open_flag : open_flag → Option int_open_flags
  | O_EXEC => none
  | O_RDONLY => none
  | O_WRONLY => some 0x0001
  | O_RDWR => some 0x0002
  | O_SEARCH => none
  | O_NONBLOCK => some 0x0004
  | O_APPEND => some 0x0008
  | O_CREAT => some 0x0200
  | O_EXCL => some 0x0800
  | O_NOCTTY => some 0x20000
  | O_TRUNC => some 0x0400
  | O_RSYNC => none
  | O_SYNC => some 0x0080
  | O_DSYNC => some 0x400000
  | O_DIRECTORY => some 0x100000
  | O_NOFOLLOW => some 0x0100
  | O_CLOEXEC => some 0x1000000
  | O_TTY_INIT => none

/-- From </usr/include/fcntl.h>. -/
-- SibylFS t_fs_spec.lem_cppo:1363
def freebsd_int_of_open_flag : open_flag → Option int_open_flags
  | O_EXEC => some 0x00040000
  | O_RDONLY => none
  | O_WRONLY => some 0x0001
  | O_RDWR => some 0x0002
  | O_SEARCH => none
  | O_NONBLOCK => some 0x0004
  | O_APPEND => some 0x0008
  | O_CREAT => some 0x0200
  | O_EXCL => some 0x0800
  | O_NOCTTY => some 0x8000
  | O_TRUNC => some 0x0400
  | O_RSYNC => none
  | O_SYNC => some 0x0080
  | O_DSYNC => none
  | O_DIRECTORY => some 0x00020000
  | O_NOFOLLOW => some 0x0100
  | O_CLOEXEC => some 0x00100000
  | O_TTY_INIT => some 0x00080000

/-- A dummy one that encodes (in contrast to Linux) really everything -/
-- SibylFS t_fs_spec.lem_cppo:1390
def posix_int_of_open_flag : open_flag → Option int_open_flags
  | O_EXEC => some 0o000000001
  | O_RDONLY => some 0o000000002
  | O_WRONLY => some 0o000000004
  | O_RDWR => some 0o000000010
  | O_SEARCH => some 0o000000020
  | O_CREAT => some 0o000000040
  | O_EXCL => some 0o000000100
  | O_NOCTTY => some 0o000000200
  | O_TRUNC => some 0o000000400
  | O_APPEND => some 0o000001000
  | O_NONBLOCK => some 0o000002000
  | O_RSYNC => some 0o000004000
  | O_SYNC => some 0o000010000
  | O_DSYNC => some 0o000020000
  | O_DIRECTORY => some 0o000040000
  | O_NOFOLLOW => some 0o000100000
  | O_CLOEXEC => some 0o000200000
  | O_TTY_INIT => some 0o000400000

/-- convert an oflag int argument to a set of flags -/
-- SibylFS t_fs_spec.lem_cppo:1414
def gen_arch_open_flags_of_int (int_of_open_flag : open_flag → Option int_open_flags)
    (oflag : int_open_flags) : Finset open_flag :=
  let is_flag_in_oflag (flag : open_flag) : Bool :=
    match int_of_open_flag flag with
    | none => false
    | some i => (i &&& oflag) != 0
  let fs := finset_filter is_flag_in_oflag open_flags
  -- if no access mode, then the access mode is O_RDONLY! this arises because Linux (and Mac)
  -- defines O_RDONLY=0
  if finset_all (fun flag => !(finset_mem flag fs)) access_mode_flags then
    finset_insert O_RDONLY fs
  else fs

-- SibylFS t_fs_spec.lem_cppo:1430
def linux_arch_open_flags_of_int := gen_arch_open_flags_of_int linux_int_of_open_flag
-- SibylFS t_fs_spec.lem_cppo:1433
def mac_arch_open_flags_of_int := gen_arch_open_flags_of_int mac_int_of_open_flag
-- SibylFS t_fs_spec.lem_cppo:1436
def freebsd_arch_open_flags_of_int := gen_arch_open_flags_of_int freebsd_int_of_open_flag
-- SibylFS t_fs_spec.lem_cppo:1440
def posix_arch_open_flags_of_int := gen_arch_open_flags_of_int posix_int_of_open_flag

-- SibylFS t_fs_spec.lem_cppo:1443
def gen_arch_int_of_open_flags (int_of_open_flag : open_flag → Option int_open_flags)
    (fs : Finset open_flag) : int_open_flags :=
  (list_from_finset fs).foldl (fun sum f =>
    match int_of_open_flag f with
    | none => sum
    | some i => sum ||| i) 0

-- SibylFS t_fs_spec.lem_cppo:1452
def linux_arch_int_of_open_flags := gen_arch_int_of_open_flags linux_int_of_open_flag
-- SibylFS t_fs_spec.lem_cppo:1455
def mac_arch_int_of_open_flags := gen_arch_int_of_open_flags mac_int_of_open_flag
-- SibylFS t_fs_spec.lem_cppo:1458
def freebsd_arch_int_of_open_flags := gen_arch_int_of_open_flags freebsd_int_of_open_flag
-- SibylFS t_fs_spec.lem_cppo:1462
def posix_arch_int_of_open_flags := gen_arch_int_of_open_flags posix_int_of_open_flag

/-! ## Encoding of seek-commands -/

open seek_command in
/-- values copied from linux stdio.h -/
-- SibylFS t_fs_spec.lem_cppo:1471
def linux_arch_int_of_seek_command : seek_command → int_seek_command
  | SEEK_SET => 0
  | SEEK_CUR => 1
  | SEEK_END => 2
  | SEEK_DATA => 3
  | SEEK_HOLE => 4

-- SibylFS t_fs_spec.lem_cppo:1480
def posix_arch_int_of_seek_command (c : seek_command) : int_seek_command :=
  linux_arch_int_of_seek_command c

open seek_command in
-- SibylFS t_fs_spec.lem_cppo:1484
def linux_arch_seek_command_of_int (i : int_seek_command) : Option seek_command :=
  if i = 0 then some SEEK_SET
  else if i = 1 then some SEEK_CUR
  else if i = 2 then some SEEK_END
  else if i = 3 then some SEEK_DATA
  else if i = 4 then some SEEK_HOLE
  else none

open seek_command in
-- SibylFS t_fs_spec.lem_cppo:1503
def posix_arch_seek_command_of_int (i : int_seek_command) : Option seek_command :=
  if i = 0 then some SEEK_SET else
  if i = 1 then some SEEK_CUR else
  if i = 2 then some SEEK_END else
  none

/-! ## Architecture records -/

-- SibylFS t_fs_spec.lem_cppo:1516
def linux_arch : architecture where
  arch_abs_path_slash_slash := true
  arch_linux_non_posix := true
  arch_link_directories := false  -- this is not supported
  arch_open_flags_of_int := linux_arch_open_flags_of_int
  arch_int_of_open_flags := linux_arch_int_of_open_flags
  arch_seek_command_of_int := linux_arch_seek_command_of_int
  arch_int_of_seek_command := linux_arch_int_of_seek_command
  arch_allows_dir_read := false
  arch_group_from_parent_dir := false  -- use effective gid of process for new dirs
  arch_allows_removing_from_protected_dir_if_writeable := false

-- SibylFS t_fs_spec.lem_cppo:1534
def posix_test_arch : architecture where
  arch_abs_path_slash_slash := true
  arch_linux_non_posix := false
  arch_link_directories := false
  arch_open_flags_of_int := posix_arch_open_flags_of_int
  arch_int_of_open_flags := posix_arch_int_of_open_flags
  arch_seek_command_of_int := posix_arch_seek_command_of_int
  arch_int_of_seek_command := posix_arch_int_of_seek_command
  arch_allows_dir_read := false
  arch_group_from_parent_dir := false
  arch_allows_removing_from_protected_dir_if_writeable := false

-- SibylFS t_fs_spec.lem_cppo:1550
def mac_os_x_test_arch : architecture where
  arch_abs_path_slash_slash := true
  arch_linux_non_posix := false
  arch_link_directories := false
  arch_open_flags_of_int := mac_arch_open_flags_of_int
  arch_int_of_open_flags := mac_arch_int_of_open_flags
  arch_seek_command_of_int := posix_arch_seek_command_of_int
  arch_int_of_seek_command := posix_arch_int_of_seek_command
  arch_allows_dir_read := false
  arch_group_from_parent_dir := false
  arch_allows_removing_from_protected_dir_if_writeable := false

-- SibylFS t_fs_spec.lem_cppo:1565
def freebsd_test_arch : architecture where
  arch_abs_path_slash_slash := true
  arch_linux_non_posix := false
  arch_link_directories := false
  arch_open_flags_of_int := freebsd_arch_open_flags_of_int
  arch_int_of_open_flags := freebsd_arch_int_of_open_flags
  arch_seek_command_of_int := linux_arch_seek_command_of_int
  arch_int_of_seek_command := linux_arch_int_of_seek_command
  arch_allows_dir_read := false
  arch_group_from_parent_dir := false
  arch_allows_removing_from_protected_dir_if_writeable := false

-- SibylFS t_fs_spec.lem_cppo:1578
def architecture_of_ty_arch : ty_arch → architecture
  | .ARCH_LINUX => linux_arch
  | .ARCH_POSIX => posix_test_arch
  | .ARCH_MAC_OS_X => mac_os_x_test_arch
  | .ARCH_FREEBSD => freebsd_test_arch

-- SibylFS t_fs_spec.lem_cppo:1586
def default_arch : ty_arch := .ARCH_POSIX

/-! ## Auxiliary functions to access architecture records -/

section
variable {δ φ ι : Type}
-- SibylFS t_fs_spec.lem_cppo:1596
def is_linux_arch (env : environment δ φ ι) : Bool := env.env_arch = .ARCH_LINUX
-- SibylFS t_fs_spec.lem_cppo:1600
def is_mac_os_x_arch (env : environment δ φ ι) : Bool := env.env_arch = .ARCH_MAC_OS_X
-- SibylFS t_fs_spec.lem_cppo:1604
def is_freebsd_arch (env : environment δ φ ι) : Bool := env.env_arch = .ARCH_FREEBSD
-- SibylFS t_fs_spec.lem_cppo:1608
def arch_allows_dir_links (env : environment δ φ ι) : Bool :=
  (architecture_of_ty_arch env.env_arch).arch_link_directories
end

end RV64.User.Env.Sibyl
