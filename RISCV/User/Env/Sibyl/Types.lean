import RISCV.User.Env.Sibyl.Prelude

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_fs_spec.lem_cppo`, module `Fs_types` (lines 35-1283), with `aspect_perms` on (as in
SibylFS's own build, `fs_spec/src/bash_env.sh`). ISC license; see `Prelude.lean` for the notice.
-/

/-!
# SibylFS types (`Fs_types`)

Type parameters: Lem's `'dir_ref`, `'file_ref`, `'jimpl` are `δ`, `φ`, `ι`.
Numeric types: `nat` → `Nat`, `int`/`int64` → `Int`, `int32` → `UInt32`.
Lem's `unsafe_structural_equality` instances become derived `DecidableEq`.
-/

namespace RV64.User.Env.Sibyl

/-! ## Miscellaneous types -/

-- SibylFS t_fs_spec.lem_cppo:43
abbrev ty_bytes := T_list_array.t
-- SibylFS t_fs_spec.lem_cppo:45
abbrev file_contents := ty_bytes
/-- shortest component of a filename - doesn't include /; may be empty; may be . or .. -/
-- SibylFS t_fs_spec.lem_cppo:46
abbrev name := LStr
-- SibylFS t_fs_spec.lem_cppo:50
abbrev size_t := Nat
-- SibylFS t_fs_spec.lem_cppo:52
abbrev off_t := Int
-- SibylFS t_fs_spec.lem_cppo:54
inductive float_t | Float (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## cstring -/

-- SibylFS t_fs_spec.lem_cppo:61
inductive cstring | CS_Null | CS_Some (s : LStr)
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:64
def string_of_cstring : cstring → LStr
  | .CS_Null => lstr ""
  | .CS_Some s => s

-- SibylFS t_fs_spec.lem_cppo:70
def bytes_of_cstring : cstring → ty_bytes
  | .CS_Null => T_list_array.of_string (lstr "")
  | .CS_Some s => T_list_array.of_string s

-- SibylFS t_fs_spec.lem_cppo:76
def cstring_of_bytes (bs : ty_bytes) : cstring := .CS_Some (T_list_array.to_string bs)

/-! ## File descriptors, directory handles, inodes -/

-- SibylFS t_fs_spec.lem_cppo:82
inductive ty_fd | FD (n : Nat)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:90
def dest_FD : ty_fd → Nat | .FD n => n
-- SibylFS t_fs_spec.lem_cppo:83
instance : Ord ty_fd := ⟨fun a b => compare (dest_FD a) (dest_FD b)⟩

-- SibylFS t_fs_spec.lem_cppo:97
inductive ty_dh | DH (n : Nat)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:104
def dest_DH : ty_dh → Nat | .DH n => n
-- SibylFS t_fs_spec.lem_cppo:98
instance : Ord ty_dh := ⟨fun a b => compare (dest_DH a) (dest_DH b)⟩

-- SibylFS t_fs_spec.lem_cppo:111
inductive inode | Inode (n : Nat)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:119
def dest_Inode : inode → Nat | .Inode n => n
-- SibylFS t_fs_spec.lem_cppo:112
instance : Ord inode := ⟨fun a b => compare (dest_Inode a) (dest_Inode b)⟩

/-! ## Errors -/

-- SibylFS t_fs_spec.lem_cppo:127
inductive error
  | E2BIG | EACCES | EAGAIN | EBADF | EBUSY | ECHILD | EDEADLK | EDOM | EEXIST | EFAULT | EFBIG
  | EINTR | EINVAL | EIO | EISDIR | EMFILE | EMLINK | ENAMETOOLONG | ENFILE | ENODEV | ENOENT
  | ENOEXEC | ENOLCK | ENOMEM | ENOSPC | ENOSYS | ENOTDIR | ENOTEMPTY | ENOTTY | ENXIO | EPERM
  | EPIPE | ERANGE | EROFS | ESPIPE | ESRCH | EXDEV | EWOULDBLOCK | EINPROGRESS | EALREADY
  | ENOTSOCK | EDESTADDRREQ | EMSGSIZE | EPROTOTYPE | ENOPROTOOPT | EPROTONOSUPPORT
  | ESOCKTNOSUPPORT | EOPNOTSUPP | EPFNOSUPPORT | EAFNOSUPPORT | EADDRINUSE | EADDRNOTAVAIL
  | ENETDOWN | ENETUNREACH | ENETRESET | ECONNABORTED | ECONNRESET | ENOBUFS | EISCONN | ENOTCONN
  | ESHUTDOWN | ETOOMANYREFS | ETIMEDOUT | ECONNREFUSED | EHOSTDOWN | EHOSTUNREACH | ELOOP
  | EOVERFLOW
  | EUNKNOWNERR (i : Int)
  deriving DecidableEq, Repr, Inhabited

/-! ## Errors or values -/

-- SibylFS t_fs_spec.lem_cppo:208
inductive error_or_value (α : Type) | Error (e : error) | Value (v : α)
  deriving DecidableEq, Repr

-- SibylFS t_fs_spec.lem_cppo:224
def is_Error {α} : error_or_value α → Bool | .Error _ => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:227
def is_Value {α} : error_or_value α → Bool | .Value _ => true | _ => false

/-! ## Open flags -/

-- SibylFS t_fs_spec.lem_cppo:234
abbrev int_open_flags := UInt32

-- SibylFS t_fs_spec.lem_cppo:238
inductive open_flag
  | O_EXEC | O_RDONLY | O_RDWR | O_SEARCH | O_WRONLY | O_APPEND | O_CLOEXEC | O_CREAT
  | O_DIRECTORY | O_DSYNC | O_EXCL | O_NOCTTY | O_NOFOLLOW | O_NONBLOCK | O_RSYNC | O_SYNC
  | O_TRUNC | O_TTY_INIT
  deriving DecidableEq, Repr, Inhabited

open open_flag in
/-- N.B. this should be the complete set of flags -/
-- SibylFS t_fs_spec.lem_cppo:267
def open_flags : Finset open_flag := finset_from_list
  [O_EXEC, O_RDONLY, O_RDWR, O_SEARCH, O_WRONLY, O_APPEND, O_CLOEXEC, O_CREAT, O_DIRECTORY,
   O_DSYNC, O_EXCL, O_NOCTTY, O_NOFOLLOW, O_NONBLOCK, O_RSYNC, O_SYNC, O_TRUNC, O_TTY_INIT]

open open_flag in
/-- a subset of the flags; exactly one must be provided for an open call -/
-- SibylFS t_fs_spec.lem_cppo:290
def access_mode_flags : Finset open_flag :=
  finset_from_list [O_EXEC, O_RDONLY, O_RDWR, O_SEARCH, O_WRONLY]

-- SibylFS t_fs_spec.lem_cppo:295
def open_flag_set_access_mode_ok (oflags : Finset open_flag) : Bool :=
  let acc_flgs := finset_filter (fun flag => finset_mem flag access_mode_flags) oflags
  finset_size acc_flgs = 1

/-! ## File permissions -/

-- SibylFS t_fs_spec.lem_cppo:304
inductive file_perm | File_perm (p : UInt32)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:307
def dest_file_perm : file_perm → UInt32 | .File_perm p => p

/-! ## Seek commands -/

-- SibylFS t_fs_spec.lem_cppo:314
abbrev int_seek_command := Int

-- SibylFS t_fs_spec.lem_cppo:317
inductive seek_command | SEEK_SET | SEEK_CUR | SEEK_END | SEEK_DATA | SEEK_HOLE
  deriving DecidableEq, Repr, Inhabited

/-! ## Kinds of files -/

-- SibylFS t_fs_spec.lem_cppo:334
inductive file_kind | S_IFBLK | S_IFCHR | S_IFIFO | S_IFREG | S_IFDIR | S_IFLNK | S_IFSOCK
  deriving DecidableEq, Repr, Inhabited

/-! ## User and group ids -/

-- SibylFS t_fs_spec.lem_cppo:353
inductive uid | User_id (n : Nat)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:354
instance : Ord uid := ⟨fun a b => match a, b with | .User_id m, .User_id n => compare m n⟩
-- SibylFS t_fs_spec.lem_cppo:362
def root_uid : uid := .User_id 0

-- SibylFS t_fs_spec.lem_cppo:364
inductive gid | Group_id (n : Nat)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:365
instance : Ord gid := ⟨fun a b => match a, b with | .Group_id m, .Group_id n => compare m n⟩
-- SibylFS t_fs_spec.lem_cppo:370
def root_gid : gid := .Group_id 0

/-! ## Result record for stat -/

-- SibylFS t_fs_spec.lem_cppo:378
structure ty_stats where
  st_dev : Int
  st_ino : inode
  st_kind : file_kind
  st_perm : file_perm
  st_nlink : Int
  st_uid : uid
  st_gid : gid
  st_rdev : Int
  /-- Size in bytes; no sensible meaning for directories -/
  st_size : Int
  st_atime : float_t
  st_mtime : float_t
  st_ctime : float_t
  deriving DecidableEq, Repr, Inhabited

/-! ## Return values -/

-- SibylFS t_fs_spec.lem_cppo:398
inductive ret_value
  | RV_none
  | RV_num (n : Nat)
  | RV_bytes (bs : ty_bytes)
  | RV_names (ns : List name)
  | RV_stats (st : ty_stats)
  | RV_file_perm (p : file_perm)
  deriving DecidableEq, Repr, Inhabited

/-- Lem's `dest_RV_bytes` is partial (fails on other constructors); we return `[]` there. -/
-- SibylFS t_fs_spec.lem_cppo:412
def dest_RV_bytes : ret_value → ty_bytes | .RV_bytes bs => bs | _ => []

/-- a dummy value, that is expected to never matter -/
-- SibylFS t_fs_spec.lem_cppo:416
def dummy_return_value : ret_value := .RV_none

/-! ## Entries -/

-- SibylFS t_fs_spec.lem_cppo:427
inductive entry (δ φ : Type) | Dir_ref_entry (d : δ) | File_ref_entry (f : φ)
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:430
def is_dir_ref_entry {δ φ} : entry δ φ → Bool | .Dir_ref_entry _ => true | .File_ref_entry _ => false
-- SibylFS t_fs_spec.lem_cppo:436
def is_file_ref_entry {δ φ} : entry δ φ → Bool | .Dir_ref_entry _ => false | .File_ref_entry _ => true

/-! ## Non empty lists of names -/

/-- A non-empty list of names. "/" ~ Name_list("",[""]); "" ~ Name_list("",[]) -/
-- SibylFS t_fs_spec.lem_cppo:457
inductive ty_name_list | Name_list (n : name) (nl : List name)
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:460
def ty_name_list_to_list : ty_name_list → List name | .Name_list n nl => n :: nl

/-- invariant nl not empty. Lem fails on `[]`; we return `Name_list ("", [])` there. -/
-- SibylFS t_fs_spec.lem_cppo:467
def make_ty_name_list : List name → ty_name_list
  | [] => .Name_list [] []
  | n :: nl' => .Name_list n nl'

-- SibylFS t_fs_spec.lem_cppo:475
def nl_starts_with_slash : ty_name_list → Bool
  | .Name_list [] [] => false
  | .Name_list x _ => x = []

-- SibylFS t_fs_spec.lem_cppo:481
def nl_only_slash : ty_name_list → Bool
  | .Name_list [] [[]] => true
  | _ => false

-- SibylFS t_fs_spec.lem_cppo:487
def name_list_ends_with_slash (nl : List name) : Bool :=
  nl != [[]] && nl.getLast? = some []

/-! ## Predicates for paths seen as lists of names -/

/-- check whether a path is an absolute one by counting the number of slashes stripped -/
-- SibylFS t_fs_spec.lem_cppo:496
def is_absolute_path_aux (c : Nat) : List name → Bool
  | [] :: ns => is_absolute_path_aux (c + 1) ns
  | _ => c > 0 && !(c = 2)

-- SibylFS t_fs_spec.lem_cppo:504
def is_absolute_path (p : List name) : Bool := is_absolute_path_aux 0 p

-- SibylFS t_fs_spec.lem_cppo:507
def is_root_path (p : List name) : Bool :=
  p.all (fun n => n = []) && p.length > 0 && !(p.length = 2)

-- SibylFS t_fs_spec.lem_cppo:510
def is_simple_path (p : List name) : Bool :=
  p.all (fun n => !(n = [] || n = lstr "." || n = lstr ".."))

/-- check that a path is a simple, absolute path. It is so, if it starts with a _single_ slash and
containing no ".", ".." or "//". -/
-- SibylFS t_fs_spec.lem_cppo:515
def is_simple_absolute_path (p : List name) : Bool :=
  match p with
  | [] :: ns => is_simple_path ns
  | _ => false

/-! ## Results of path resolution (real paths) -/

-- SibylFS t_fs_spec.lem_cppo:529
structure ty_realpath_rec (δ : Type) where
  /-- cwd for process -/
  rp_cwd : δ
  /-- the original input for resolution -/
  rp_nl : ty_name_list
  /-- the realpath of the entry, this is a simple, absolute path -/
  rp_ns : List name
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:535
inductive ty_realpath (δ φ : Type)
  | RP_ok (r : ty_realpath_rec δ)
  | RP_err (e : error) (nl : ty_name_list)

-- SibylFS t_fs_spec.lem_cppo:538
def wf_ty_realpath_rec {δ} (rp : ty_realpath_rec δ) : Bool := is_simple_absolute_path rp.rp_ns

-- SibylFS t_fs_spec.lem_cppo:548
def realpath_proper_subdir {δ} (s d : ty_realpath_rec δ) : Bool :=
  s.rp_ns != d.rp_ns &&
    (match s.rp_ns with
     | [[], []] => true  -- special case for root
     | _ => s.rp_ns.isPrefixOf d.rp_ns)

/-! ## Resolved names -/

mutual
-- SibylFS t_fs_spec.lem_cppo:559
inductive rn_error_extra (δ φ : Type) where
  -- re_nl: the name list that was being resolved, needed for raising errors with respect to
  -- trailing slashes; re_rn: the resolved name (an RN_file) if we ignore trailing slashes
  | mk (re_cwd : δ) (re_nl : Option ty_name_list) (re_rn : Option (res_name δ φ))

-- SibylFS t_fs_spec.lem_cppo:565
inductive res_name (δ φ : Type) where
  /-- rp used for subdir check -/
  | RN_dir (d : δ) (rp : ty_realpath_rec δ)
  | RN_file (d : δ) (n : name) (f : φ) (rp : ty_realpath_rec δ)
  | RN_none (d : δ) (n : name) (rp : ty_realpath_rec δ)
  | RN_error (e : error) (x : rn_error_extra δ φ)
end

namespace rn_error_extra
variable {δ φ : Type}
def re_cwd : rn_error_extra δ φ → δ | .mk c _ _ => c
def re_nl : rn_error_extra δ φ → Option ty_name_list | .mk _ nl _ => nl
def re_rn : rn_error_extra δ φ → Option (res_name δ φ) | .mk _ _ rn => rn
end rn_error_extra

section
variable {δ φ : Type}
-- SibylFS t_fs_spec.lem_cppo:579
def is_RN_dir : res_name δ φ → Bool | .RN_dir .. => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:580
def is_RN_file : res_name δ φ → Bool | .RN_file .. => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:581
def is_RN_none : res_name δ φ → Bool | .RN_none .. => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:582
def is_RN_error : res_name δ φ → Bool | .RN_error .. => true | _ => false

-- SibylFS t_fs_spec.lem_cppo:586
def wf_res_name : res_name δ φ → Bool
  | .RN_dir _ rp => wf_ty_realpath_rec rp
  | .RN_file _ _ _ rp => wf_ty_realpath_rec rp && !(name_list_ends_with_slash rp.rp_ns)
  | .RN_none _ _ rp => wf_ty_realpath_rec rp
  | .RN_error _ (.mk _ (some nl) _) => name_list_ends_with_slash (ty_name_list_to_list nl)
  | .RN_error _ (.mk _ none _) => true

-- SibylFS t_fs_spec.lem_cppo:595
def name_list_of_res_name : res_name δ φ → Option ty_name_list
  | .RN_dir _ rp => some rp.rp_nl
  | .RN_file _ _ _ rp => some rp.rp_nl
  | .RN_none _ _ rp => some rp.rp_nl
  | .RN_error _ x => x.re_nl

-- SibylFS t_fs_spec.lem_cppo:604
def rn_ends_with_slash (rn : res_name δ φ) : Bool :=
  match name_list_of_res_name rn with
  | none => false
  | some nl => name_list_ends_with_slash (ty_name_list_to_list nl)
end

/-! ## Sysconfig values -/

/-- The other `sysconf` values are commented out in SibylFS ("in order to keep track of which values
are actually used"). -/
-- SibylFS t_fs_spec.lem_cppo:615
inductive sysconf_value | SC_SYMLOOP_MAX
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:753
def sysconf_default : sysconf_value → Nat
  | .SC_SYMLOOP_MAX => 40

/-! ## FS-commands -/

/-- commands that do not mirror the original posix-commands, but others, which might be useful
for e.g. testing -/
-- SibylFS t_fs_spec.lem_cppo:765
inductive ty_fs_ext_command (δ φ : Type)
  | FS_PREAD (rn : res_name δ φ) (len : size_t) (ofs : off_t)
  | FS_PWRITE (rn : res_name δ φ) (bs : ty_bytes) (len : size_t) (ofs : off_t)
  | FS_OPEN_CLOSE (rn : res_name δ φ) (flags : int_open_flags) (perm : Option file_perm)

/-- this interface represents that part of the spec that makes sense at the fs level
(eg without file descriptors) -/
-- SibylFS t_fs_spec.lem_cppo:781
inductive ty_fs_command (δ φ : Type)
  | FS_LINK (s d : res_name δ φ)
  | FS_MKDIR (s : res_name δ φ) (p : file_perm)
  | FS_READLINK (p : res_name δ φ)
  | FS_RENAME (s d : res_name δ φ)
  | FS_RMDIR (p : res_name δ φ)
  | FS_STAT (p : res_name δ φ)
  | FS_LSTAT (p : res_name δ φ)
  | FS_SYMLINK (s : ty_bytes) (d : res_name δ φ)
  | FS_TRUNCATE (p : res_name δ φ) (l : off_t)
  | FS_UNLINK (p : res_name δ φ)
  | FS_CHMOD (s : res_name δ φ) (p : file_perm)
  | FS_CHOWN (s : res_name δ φ) (u : uid) (g : gid)
  | FS_EXTENDED_CMD (c : ty_fs_ext_command δ φ)

-- SibylFS t_fs_spec.lem_cppo:799
def res_names_of_ty_fs_command {δ φ} : ty_fs_command δ φ → List (res_name δ φ)
  | .FS_LINK s d => [s, d]
  | .FS_MKDIR s _ => [s]
  | .FS_READLINK p => [p]
  | .FS_RENAME s d => [s, d]
  | .FS_RMDIR p => [p]
  | .FS_STAT p => [p]
  | .FS_LSTAT p => [p]
  | .FS_SYMLINK _ d => [d]
  | .FS_TRUNCATE p _ => [p]
  | .FS_UNLINK p => [p]
  | .FS_CHMOD s _ => [s]
  | .FS_CHOWN s _ _ => [s]
  | .FS_EXTENDED_CMD (.FS_OPEN_CLOSE p _ _) => [p]
  | .FS_EXTENDED_CMD (.FS_PREAD p _ _) => [p]
  | .FS_EXTENDED_CMD (.FS_PWRITE p _ _ _) => [p]

/-! ## OS commands -/

-- SibylFS t_fs_spec.lem_cppo:823
inductive ty_os_ext_command
  | OS_OPEN_CLOSE (p : cstring) (flags : int_open_flags) (perm : Option file_perm)
  | OS_ADD_USER_TO_GROUP (u : uid) (g : gid)
  /-- deterministic version of pread -/
  | OS_DET_PREAD (fd : ty_fd) (sz : size_t) (ofs : off_t)
  /-- deterministic version of read -/
  | OS_DET_READ (fd : ty_fd) (sz : size_t)
  /-- deterministic version of pwrite -/
  | OS_DET_PWRITE (fd : ty_fd) (bs : ty_bytes) (sz : size_t) (ofs : off_t)
  /-- deterministic version of write -/
  | OS_DET_WRITE (fd : ty_fd) (bs : ty_bytes) (sz : size_t)
  deriving DecidableEq, Repr

-- SibylFS t_fs_spec.lem_cppo:832
def paths_of_ty_os_ext_command : ty_os_ext_command → List cstring
  | .OS_OPEN_CLOSE p _ _ => [p]
  | .OS_ADD_USER_TO_GROUP .. => []
  | .OS_DET_PREAD .. => []
  | .OS_DET_PWRITE .. => []
  | .OS_DET_WRITE .. => []
  | .OS_DET_READ .. => []

/-- top-level labels, intended to mirror the syscalls, but with functional interface -/
-- SibylFS t_fs_spec.lem_cppo:842
inductive ty_os_command
  | OS_CLOSE (fd : ty_fd)
  | OS_LINK (s d : cstring)
  | OS_MKDIR (s : cstring) (p : file_perm)
  | OS_OPEN (p : cstring) (flags : int_open_flags) (perm : Option file_perm)
  | OS_PREAD (fd : ty_fd) (sz : size_t) (ofs : off_t)
  | OS_READ (fd : ty_fd) (sz : size_t)
  | OS_READDIR (dh : ty_dh)
  | OS_OPENDIR (p : cstring)
  | OS_REWINDDIR (dh : ty_dh)
  | OS_CLOSEDIR (dh : ty_dh)
  | OS_READLINK (p : cstring)
  | OS_RENAME (s d : cstring)
  | OS_RMDIR (p : cstring)
  | OS_STAT (p : cstring)
  | OS_LSTAT (p : cstring)
  | OS_SYMLINK (s d : cstring)
  | OS_TRUNCATE (p : cstring) (l : off_t)
  | OS_UNLINK (p : cstring)
  | OS_PWRITE (fd : ty_fd) (bs : ty_bytes) (sz : size_t) (ofs : off_t)
  | OS_WRITE (fd : ty_fd) (bs : ty_bytes) (sz : size_t)
  | OS_UMASK (p : file_perm)
  | OS_CHMOD (s : cstring) (p : file_perm)
  | OS_CHOWN (s : cstring) (u : uid) (g : gid)
  | OS_CHDIR (s : cstring)
  | OS_LSEEK (fd : ty_fd) (ofs : off_t) (whence : int_seek_command)
  | OS_EXTENDED_CMD (c : ty_os_ext_command)
  deriving DecidableEq, Repr

-- SibylFS t_fs_spec.lem_cppo:872
def paths_of_ty_os_command : ty_os_command → List cstring
  | .OS_CLOSE _ => []
  | .OS_LINK s d => [s, d]
  | .OS_MKDIR s _ => [s]
  | .OS_OPEN p _ _ => [p]
  | .OS_PREAD .. => []
  | .OS_PWRITE .. => []
  | .OS_WRITE .. => []
  | .OS_READ .. => []
  | .OS_READDIR _ => []
  | .OS_CLOSEDIR _ => []
  | .OS_REWINDDIR _ => []
  | .OS_OPENDIR p => [p]
  | .OS_READLINK p => [p]
  | .OS_RENAME s d => [s, d]
  | .OS_RMDIR p => [p]
  | .OS_STAT p => [p]
  | .OS_LSTAT p => [p]
  | .OS_SYMLINK s d => [s, d]
  | .OS_TRUNCATE p _ => [p]
  | .OS_UNLINK p => [p]
  | .OS_UMASK _ => []
  | .OS_CHMOD s _ => [s]
  | .OS_CHOWN s _ _ => [s]
  | .OS_CHDIR s => [s]
  | .OS_LSEEK .. => []
  | .OS_EXTENDED_CMD c => paths_of_ty_os_ext_command c

/-! ## Architecture -/

-- SibylFS t_fs_spec.lem_cppo:908
inductive ty_arch | ARCH_LINUX | ARCH_POSIX | ARCH_MAC_OS_X | ARCH_FREEBSD
  deriving DecidableEq, Repr, Inhabited

/-- the spec is parameterized by various traits, combined to form an "architecture" -/
-- SibylFS t_fs_spec.lem_cppo:916
structure architecture where
  /-- whether an absolute path can start with a double slash -/
  arch_abs_path_slash_slash : Bool
  /-- Linux specific behaviour that is not POSIX compliant FIXME not used? -/
  arch_linux_non_posix : Bool
  /-- whether the implementation allows links on dirs; not supported in this spec -/
  arch_link_directories : Bool
  arch_open_flags_of_int : int_open_flags → Finset open_flag
  arch_int_of_open_flags : Finset open_flag → int_open_flags
  arch_seek_command_of_int : int_seek_command → Option seek_command
  arch_int_of_seek_command : seek_command → int_seek_command
  /-- allow reading from a directory? -/
  arch_allows_dir_read : Bool
  /-- Should new directories inherit the group of their parent dir? -/
  arch_group_from_parent_dir : Bool
  /-- Allow deleting files and directories from protected directories, if the file or dir is
  writeable? -/
  arch_allows_removing_from_protected_dir_if_writeable : Bool

/-! ## Permission operations (`aspect_perms`) -/

-- SibylFS t_fs_spec.lem_cppo:941
structure perm_ops (δ φ ι : Type) where
  pops_set_perm_file : ι → file_perm → φ → ι
  pops_set_perm_dir : ι → file_perm → δ → ι
  pops_chown_file : ι → uid × gid → φ → ι
  pops_chown_dir : ι → uid × gid → δ → ι
  pops_uid_is_superuser : ι → uid → Bool

/-- a dummy implementation of perm_ops with no-ops everywhere -/
-- SibylFS t_fs_spec.lem_cppo:954
def perm_ops_noops {δ φ ι} (_ : Unit := ()) : perm_ops δ φ ι where
  pops_set_perm_file s0 _ _ := s0
  pops_set_perm_dir s0 _ _ := s0
  pops_chown_file s0 _ _ := s0
  pops_chown_dir s0 _ _ := s0
  pops_uid_is_superuser _ u := u = root_uid

/-! ## Checking permissions (`aspect_perms`) -/

-- SibylFS t_fs_spec.lem_cppo:968
structure check_permissions (δ φ ι : Type) where
  /-- get the umask and default user and group of new files -/
  cp_get_umask : ι → file_perm
  cp_get_euid : Unit → uid
  cp_get_egid : Unit → gid
  cp_has_dir_search_permission : ι → δ → Bool
  cp_has_dir_read_permission : ι → δ → Bool
  cp_has_dir_write_permission : ι → δ → Bool
  cp_has_dir_chmod_permission : ι → δ → Bool
  cp_has_dir_chown_permission : ι → δ → Bool
  cp_has_file_execute_permission : ι → φ → Bool
  cp_has_file_read_permission : ι → φ → Bool
  cp_has_file_write_permission : ι → φ → Bool
  cp_has_file_chmod_permission : ι → φ → Bool
  cp_has_file_chown_permission : ι → φ → Bool
  /-- posix/link.md EPERM:1 -/
  cp_has_dir_link_create_privilege : ι → δ → Bool
  /-- allow for files with write perm? → impl → parent dir → dir -/
  cp_has_dir_restricted_delete_privilege : Bool → ι → δ → δ → Bool
  cp_has_file_restricted_delete_privilege : Bool → ι → δ → φ → Bool

/-! ## Observing directories -/

-- SibylFS t_fs_spec.lem_cppo:1016
inductive ty_od_handle (δ : Type) | OD_handle (n : Nat) (d : δ)
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:1018
inductive ty_od_entry | OD_removed (n : name) | OD_added (n : name)
  deriving DecidableEq, Repr

/-! ## Filesystem operations -/

-- SibylFS t_fs_spec.lem_cppo:1025
structure fs_ops (δ φ ι : Type) where
  fops_get_init_state : Unit → ι
  /-- if root, parent is none; possibly disconnected dirs can also have no parent -/
  fops_get_parent : ι → δ → Option (δ × name)
  fops_get_root : ι → Option δ
  fops_dest_dir_ref : ι → δ → inode
  fops_dest_file_ref : ι → φ → inode
  /-- equality check on file-refs -/
  fops_file_ref_eq : ι → φ → φ → Bool
  /-- equality check on dir-refs -/
  fops_dir_ref_eq : ι → δ → δ → Bool
  fops_link_file : ι → φ → δ → name → ι
  fops_unlink : ι → δ → name → ι
  fops_mkdir : ι → δ → name → ι × δ
  fops_mvfile : ι → δ → name → δ → name → ι
  fops_mvdir : ι → δ → name → δ → name → ι
  fops_read : ι → φ → ι × ret_value
  /-- don't return . and .. entries -/
  fops_readdir : ι → δ → ι × List name
  /-- resolves normal entries; use get_parent for .. -/
  fops_resolve : ι → δ → name → Option (entry δ φ)
  fops_lookup_sysconf : ι → sysconf_value → Nat
  fops_write : ι → φ → ty_bytes → ι
  fops_mkfile : ι → δ → name → ι × φ
  /-- internal -/
  fops_readlink : ι → φ → ty_bytes
  fops_symlink : ι → δ → name → ty_bytes → file_perm → ι
  /-- this is internal - doesn't expect to update times etc -/
  fops_stat_file : ι → φ → ty_stats
  fops_stat_dir : ι → δ → ty_stats
  fops_lstat : ι → φ → ty_stats
  fops_observe_dir_register : ι → δ → ι × ty_od_handle δ
  fops_observe_dir : ι → ty_od_handle δ → ι × List ty_od_entry
  fops_observe_dir_unregister : ι → ty_od_handle δ → ι

/-! ## Environments -/

-- SibylFS t_fs_spec.lem_cppo:1060
structure environment (δ φ ι : Type) where
  env_ops : fs_ops δ φ ι
  env_arch : ty_arch
  env_prms : check_permissions δ φ ι
  env_perm_ops : perm_ops δ φ ι

/-! ## Process ids -/

-- SibylFS t_fs_spec.lem_cppo:1074
inductive ty_pid | Pid (n : Nat)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:1086
def dest_PID : ty_pid → Nat | .Pid n => n
-- SibylFS t_fs_spec.lem_cppo:1075
instance : Ord ty_pid := ⟨fun a b => compare (dest_PID a) (dest_PID b)⟩

/-! ## OS labels -/

/-- a process can only make a single call into OS (so, no threads); process is blocked until
return -/
-- SibylFS t_fs_spec.lem_cppo:1093
inductive os_label
  | OS_CALL (pid : ty_pid) (cmd : ty_os_command)
  | OS_RETURN (pid : ty_pid) (r : error_or_value ret_value)
  | OS_CREATE (pid : ty_pid) (u : uid) (g : gid)
  | OS_DESTROY (pid : ty_pid)
  | OS_TAU
  deriving DecidableEq, Repr

/-! ## File descriptor ids -/

/-- open file descriptions, per host -/
-- SibylFS t_fs_spec.lem_cppo:1106
inductive ty_fid | FID (n : Nat)
  deriving DecidableEq, Repr, Inhabited
-- SibylFS t_fs_spec.lem_cppo:1114
def dest_FID : ty_fid → Nat | .FID n => n
-- SibylFS t_fs_spec.lem_cppo:1107
instance : Ord ty_fid := ⟨fun a b => compare (dest_FID a) (dest_FID b)⟩

/-! ## Directory handle state -/

-- SibylFS t_fs_spec.lem_cppo:1121
structure dh_state (δ : Type) where
  dhs_dir_ref : δ
  dhs_observe_handle : ty_od_handle δ
  /-- the entries of the directory that still need to be reported by readdir. This list will
  never contain duplicates. -/
  dhs_must_report : List name
  /-- the entries of the directory that may, but does not need to be still reported. This list
  might contain duplicates, which indicates that these entries might be reported twice. -/
  dhs_may_report : List name
  deriving DecidableEq, Repr, Inhabited

/-! ## File descriptor state -/

-- SibylFS t_fs_spec.lem_cppo:1135
structure fd_state where
  fds_fid : ty_fid
  fds_FD_CLOEXEC : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## File identifier states -/

-- SibylFS t_fs_spec.lem_cppo:1145
inductive fid_open_closed_state | FID_OPEN | FID_CLOSED
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:1147
structure fid_state (δ φ : Type) where
  /-- cannot be negative -/
  fids_offset : Nat
  fids_entry : entry δ φ
  /-- flags that were provided on creation -/
  fids_oflags : Finset open_flag
  fids_open_or_closed : fid_open_closed_state
  deriving DecidableEq, Repr

/-! ## Per process states -/

-- SibylFS t_fs_spec.lem_cppo:1159
inductive ty_pps_pid_run_state
  | RUNNING
  | BLOCKED_CALL (cmd : ty_os_command)
  | PENDING_RETURN (r : error_or_value ret_value)
  deriving DecidableEq, Repr

-- SibylFS t_fs_spec.lem_cppo:1169
structure per_process_state (δ : Type) where
  pps_cwd : δ
  pps_fd_table : Fmap ty_fd fd_state
  pps_dh_table : Fmap ty_dh (dh_state δ)
  pps_pid_run_state : ty_pps_pid_run_state
  pps_file_creation_mask : file_perm
  pps_effective_uid : uid
  pps_real_uid : uid
  pps_saved_uid : uid
  pps_effective_gid : gid
  pps_real_gid : gid
  pps_saved_gid : gid

/-! ## Operating system states -/

-- SibylFS t_fs_spec.lem_cppo:1187
structure ty_os_state (δ φ ι : Type) where
  oss_pid_table : Fmap ty_pid (per_process_state δ)
  oss_fid_table : Fmap ty_fid (fid_state δ φ)
  oss_group_table : Fmap gid (Finset uid)
  oss_fs_state : ι
  oss_env : environment δ φ ι

-- SibylFS t_fs_spec.lem_cppo:1196
def os_state_to_fs_state {δ φ ι} (s0 : ty_os_state δ φ ι) : ι := s0.oss_fs_state
-- SibylFS t_fs_spec.lem_cppo:1198
def os_state_to_env {δ φ ι} (s0 : ty_os_state δ φ ι) : environment δ φ ι := s0.oss_env

/-! ## Monad states -/

/-- Special states from the specification are states where the specification is vague
(explicitly for various reasons) and we therefore just have to stop and say that we don't know
what happens. -/
-- SibylFS t_fs_spec.lem_cppo:1213
inductive monad_special_state | Impossible | Implementation_defined | Unspecified | Undefined | FIXME
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_fs_spec.lem_cppo:1216
inductive monad_state (ι α : Type)
  | Normal_state (s : ι) (x : α)
  | Error_state (s : ι) (e : error)
  | Special_state (ss : monad_special_state) (msg : String)

section
variable {ι α : Type}
-- SibylFS t_fs_spec.lem_cppo:1222
def is_Normal_state : monad_state ι α → Bool | .Normal_state .. => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:1228
def is_Error_state : monad_state ι α → Bool | .Error_state .. => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:1234
def is_Error_state_err (e : error) : monad_state ι α → Bool
  | .Error_state _ e' => e = e'
  | _ => false
-- SibylFS t_fs_spec.lem_cppo:1240
def is_Special_state : monad_state ι α → Bool | .Special_state .. => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:1246
def is_Impossible_state : monad_state ι α → Bool
  | .Special_state .Impossible _ => true
  | _ => false
end

/-! ## OS states -/

-- SibylFS t_fs_spec.lem_cppo:1274
inductive os_state_or_special (δ φ ι : Type)
  | OS_normal (s : ty_os_state δ φ ι)
  | OS_special (ss : monad_special_state) (msg : String)

section
variable {δ φ ι : Type}
-- SibylFS t_fs_spec.lem_cppo:1278
def is_OS_normal : os_state_or_special δ φ ι → Bool | .OS_normal _ => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:1279
def is_OS_special : os_state_or_special δ φ ι → Bool | .OS_special .. => true | _ => false
end

end RV64.User.Env.Sibyl
