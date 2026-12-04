import RISCV.User.Env.Sibyl.Os

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_dir_heap.lem_cppo` (modules `Dir_heap_types`, `Dir_heap_basic_ops`,
`Dir_heap_ops`), with `-D aspect_perms`. ISC license; see `Prelude.lean` for the notice.
-/

/-!
# The directory-heap file system (`t_dir_heap`)

SibylFS's concrete model of a file system: a heap of directories and files indexed by inode,
implementing the `fs_ops` interface. Together with `Os.lean` this gives the executable model
`dh_trans`/`dh_init_state`.

**Translation notes.**
* `fromJust` on heap lookups (a dangling dir/file ref) is a Lem runtime failure; SibylFS's
  invariants make it unreachable. Lean is total, so we use the default empty dir/file there.
* `dh_update_dir_entries` fails in Lem ("impossible; either we delete an existing entry or we add
  a new entry"); we keep the observers unchanged there, as in the commented-out Lem code.
* Marshalling helpers (`dh_mdir_*`, `marshal_value_of_dhs`, `dhs_of_marshal_value`) are only
  used by the OCaml test harness (coverage:unused) and are omitted.
* `Sorting.sort` on names: OCaml's `compare` on strings, i.e. bytewise lexicographic order; Lean's
  `compare` on `List UInt8` is the same order.

**Faithfully kept SibylFS behaviour worth knowing:**
* `dhops_mv` does not update the moved directory's `dhd_parent`, so after renaming a directory
  into another parent, `..` from inside it still resolves to the old parent (only `dhops_mkdir`
  ever sets `dhd_parent`). E.g. `mkdir /a /b /a/d; rename /a/d /b/d; mkdir /b/d/../x` creates
  `/a/x`, where Linux creates `/b/x`.
* `dhops_link` on a directory entry writes the parent record into `s0` rather than `s1`. This is
  harmless: `s1` differs from `s0` only in that parent record, which is re-read from `s1`. It would
  only matter when linking a directory into itself, which the rename checks reject (EINVAL) and
  which `link` never does (no architecture allows directory hard links).
-/

namespace RV64.User.Env.Sibyl

/-! ## Dir_heap_types -/

-- SibylFS t_dir_heap.lem_cppo:26
inductive dh_dir_ref | Dir_ref (i : inode)
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_dir_heap.lem_cppo:33
def dh_dir_ref_compare : dh_dir_ref → dh_dir_ref → Ordering
  | .Dir_ref d0, .Dir_ref d1 => compare d0 d1
instance : Ord dh_dir_ref := ⟨dh_dir_ref_compare⟩

-- SibylFS t_dir_heap.lem_cppo:40
def dest_Dir_ref {ι} (_s0 : ι) : dh_dir_ref → inode | .Dir_ref i => i

-- SibylFS t_dir_heap.lem_cppo:47
inductive dh_file_ref | File_ref (i : inode)
  deriving DecidableEq, Repr, Inhabited

-- SibylFS t_dir_heap.lem_cppo:54
def dh_file_ref_compare : dh_file_ref → dh_file_ref → Ordering
  | .File_ref f0, .File_ref f1 => compare f0 f1
instance : Ord dh_file_ref := ⟨dh_file_ref_compare⟩

-- SibylFS t_dir_heap.lem_cppo:60
def dest_File_ref {ι} (_s0 : ι) : dh_file_ref → inode | .File_ref i => i

-- SibylFS t_dir_heap.lem_cppo:67
abbrev dh_entry := entry dh_dir_ref dh_file_ref

-- SibylFS t_dir_heap.lem_cppo:73
structure dh_dir where
  /-- the content of the directory -/
  dhd_entries : Fmap name dh_entry
  dhd_parent : Option (dh_dir_ref × name)
  dhd_observers : Fmap Nat (List ty_od_entry)
  -- fields like in ty_stats, but omitting st_dev, st_ino, st_kind, st_rdev
  dhd_perm : file_perm
  dhd_nlink : Int
  dhd_uid : uid
  dhd_gid : gid
  dhd_size : Int
  dhd_atime : float_t
  dhd_mtime : float_t
  dhd_ctime : float_t

/-! default values when constructing a new stats record -/
-- SibylFS t_dir_heap.lem_cppo:141
def default_st_dev : Int := 2049  -- device number FIXME 0?
-- SibylFS t_dir_heap.lem_cppo:142
def default_st_rdev : Int := 0
-- SibylFS t_dir_heap.lem_cppo:143
def default_st_perm : file_perm := .File_perm 0o777  -- ugo+rwx
-- SibylFS t_dir_heap.lem_cppo:144
def default_st_nlink : Int := 1
-- SibylFS t_dir_heap.lem_cppo:145
def default_st_uid : uid := root_uid
-- SibylFS t_dir_heap.lem_cppo:146
def default_st_gid : gid := root_gid
-- SibylFS t_dir_heap.lem_cppo:147
def default_st_atime : float_t := .Float 0
-- SibylFS t_dir_heap.lem_cppo:148
def default_st_mtime : float_t := .Float 0
-- SibylFS t_dir_heap.lem_cppo:149
def default_st_ctime : float_t := .Float 0

/-- an empty directory with default settings -/
-- SibylFS t_dir_heap.lem_cppo:153
def dh_default_dir : dh_dir where
  dhd_entries := fmap_empty ()
  dhd_parent := none
  dhd_observers := fmap_empty ()
  dhd_perm := default_st_perm
  dhd_nlink := default_st_nlink
  dhd_uid := default_st_uid
  dhd_gid := default_st_gid
  dhd_size := 9999  -- size for directories is unused
  dhd_atime := default_st_atime
  dhd_mtime := default_st_mtime
  dhd_ctime := default_st_ctime

instance : Inhabited dh_dir := ⟨dh_default_dir⟩

-- SibylFS t_dir_heap.lem_cppo:170
structure dh_file where
  dhf_contents : file_contents
  -- fields like in ty_stats, but omitting st_dev, st_ino, st_size, st_rdev
  dhf_kind : file_kind
  dhf_perm : file_perm
  dhf_nlink : Int
  dhf_uid : uid
  dhf_gid : gid
  dhf_atime : float_t
  dhf_mtime : float_t
  dhf_ctime : float_t

/-- an empty file with default settings -/
-- SibylFS t_dir_heap.lem_cppo:187
def dh_default_file : dh_file where
  dhf_contents := T_list_array.of_string (lstr "")
  dhf_kind := .S_IFREG
  dhf_perm := default_st_perm
  dhf_nlink := default_st_nlink
  dhf_uid := default_st_uid
  dhf_gid := default_st_gid
  dhf_atime := default_st_atime
  dhf_mtime := default_st_mtime
  dhf_ctime := default_st_ctime

instance : Inhabited dh_file := ⟨dh_default_file⟩

/-- File-system state. [dhs_free_inodes = (free_list, last_used)]: free_list contains explicitly
free inodes, and last_used is the largest used one, so all bigger ones are free. -/
-- SibylFS t_dir_heap.lem_cppo:205
structure dir_heap_state_fs where
  dhs_dirs : Fmap dh_dir_ref dh_dir
  dhs_files : Fmap dh_file_ref dh_file
  dhs_free_inodes : List inode × inode

/-- an initial fs-state containing just the root directory -/
-- SibylFS t_dir_heap.lem_cppo:217
def dh_initial_state_fs : dir_heap_state_fs where
  dhs_dirs := fmap_update (fmap_empty ()) (dh_dir_ref.Dir_ref (.Inode 0), dh_default_dir)
  dhs_files := fmap_empty ()
  dhs_free_inodes := ([], .Inode 0)

/-- `sysconf_value` has a single constructor in SibylFS (see `Types.lean`). -/
instance : Ord sysconf_value := ⟨fun _ _ => .eq⟩

-- SibylFS t_dir_heap.lem_cppo:237
structure dir_heap_state_config where
  dhs_sysconfig : Fmap sysconf_value Nat

-- SibylFS t_dir_heap.lem_cppo:242
def dh_initial_state_config : dir_heap_state_config where
  dhs_sysconfig := fmap_empty ()

-- SibylFS t_dir_heap.lem_cppo:248
structure dir_heap_state where
  dhs_state_fs : dir_heap_state_fs
  dhs_state_config : dir_heap_state_config

-- SibylFS t_dir_heap.lem_cppo:254
def dh_initial_state : dir_heap_state where
  dhs_state_fs := dh_initial_state_fs
  dhs_state_config := dh_initial_state_config

-- SibylFS t_dir_heap.lem_cppo:260
abbrev dh_environment := environment dh_dir_ref dh_file_ref dir_heap_state
-- SibylFS t_dir_heap.lem_cppo:262
abbrev dh_os_state := ty_os_state dh_dir_ref dh_file_ref dir_heap_state
-- SibylFS t_dir_heap.lem_cppo:264
abbrev dh_os_state_or_special := os_state_or_special dh_dir_ref dh_file_ref dir_heap_state

/-! ## Dir_heap_basic_ops (these do not affect nlink link counts) -/

/-- get the root directory (hard coded to Inode 0) -/
-- SibylFS t_dir_heap.lem_cppo:290
def dh_get_root {ι} (_s0 : ι) : dh_dir_ref := .Dir_ref (.Inode 0)

-- SibylFS t_dir_heap.lem_cppo:294
def dh_lookup_dir (s : dir_heap_state) (k : dh_dir_ref) : Option dh_dir :=
  fmap_lookup s.dhs_state_fs.dhs_dirs k

-- SibylFS t_dir_heap.lem_cppo:298
def dh_lookup_file (s : dir_heap_state) (k : dh_file_ref) : Option dh_file :=
  fmap_lookup s.dhs_state_fs.dhs_files k

/-- resolve a name in a given directory to get the entry -/
-- SibylFS t_dir_heap.lem_cppo:302
def dh_resolve (s0 : dir_heap_state) (d0_ref : dh_dir_ref) (nm : name) : Option dh_entry :=
  match dh_lookup_dir s0 d0_ref with
  | none => none
  | some d0 => fmap_lookup d0.dhd_entries nm

-- SibylFS t_dir_heap.lem_cppo:314
def dh_update_dirs (s : dir_heap_state) (k : dh_dir_ref) (v : Option dh_dir) : dir_heap_state :=
  let fs_st := s.dhs_state_fs
  let fs_st' := { fs_st with dhs_dirs := fmap_update_option fs_st.dhs_dirs (k, v) }
  { s with dhs_state_fs := fs_st' }

-- SibylFS t_dir_heap.lem_cppo:321
def dh_update_files (s : dir_heap_state) (k : dh_file_ref) (v : Option dh_file) : dir_heap_state :=
  let fs_st := s.dhs_state_fs
  let fs_st' := { fs_st with dhs_files := fmap_update_option fs_st.dhs_files (k, v) }
  { s with dhs_state_fs := fs_st' }

/-- [dh_update_dir_entries s d0_ref name new_entry_opt] updates the entry [name] of dir [d0_ref]
in state [s] to point to [new_entry_opt]. -/
-- SibylFS t_dir_heap.lem_cppo:330
def dh_update_dir_entries (s : dir_heap_state) (d0_ref : dh_dir_ref) (nm : name)
    (new_entry : Option dh_entry) : dir_heap_state :=
  let d0 := (dh_lookup_dir s d0_ref).getD default
  let new_observ :=
    match fmap_in_dom nm d0.dhd_entries, new_entry with
    | true, none =>
      -- entry was there and is going to be deleted
      fmap_map (fun el => .OD_removed nm :: el) d0.dhd_observers
    | false, some _ =>
      -- entry was not there and is going to be added
      fmap_map (fun el => .OD_added nm :: el) d0.dhd_observers
    | _, _ =>
      -- Lem: failwith "impossible; either we delete an existing entry or we add a new entry"
      d0.dhd_observers
  let m' := fmap_update_option d0.dhd_entries (nm, new_entry)
  dh_update_dirs s d0_ref (some { d0 with dhd_entries := m', dhd_observers := new_observ })

/-- [dh_get_free_inode s] gets a free inode in state [s] and removes it from the free list. -/
-- SibylFS t_dir_heap.lem_cppo:360
def dh_get_free_inode (s0 : dir_heap_state) : dir_heap_state × inode :=
  let fs_st := s0.dhs_state_fs
  let (fis, i) : (List inode × inode) × inode :=
    match fs_st.dhs_free_inodes with
    | ([], .Inode lu) => (([], .Inode (lu + 1)), .Inode (lu + 1))
    | (i :: is, lu) => ((is, lu), i)
  let fs_st' := { fs_st with dhs_free_inodes := fis }
  ({ s0 with dhs_state_fs := fs_st' }, i)

/-- creates a new, disconnected directory -/
-- SibylFS t_dir_heap.lem_cppo:375
def dh_create_new_dir (s0 : dir_heap_state) : dir_heap_state × (dh_dir_ref × dh_dir) :=
  let (s1, ino) := dh_get_free_inode s0
  let d0_ref := dh_dir_ref.Dir_ref ino
  let d0 := dh_default_dir
  let s2 := dh_update_dirs s1 d0_ref (some d0)
  (s2, (d0_ref, d0))

-- SibylFS t_dir_heap.lem_cppo:387
def dh_create_new_file (s0 : dir_heap_state) : dir_heap_state × (dh_file_ref × dh_file) :=
  let (s0, ino) := dh_get_free_inode s0
  let i0_ref := dh_file_ref.File_ref ino
  let i0 := dh_default_file
  let s0 := dh_update_files s0 i0_ref (some i0)
  (s0, (i0_ref, i0))

/-! ## Dir_heap_ops (these do affect nlink link counts) -/

-- SibylFS t_dir_heap.lem_cppo:426
def dhops_get_parent (s0 : dir_heap_state) (d0_ref : dh_dir_ref) : Option (dh_dir_ref × name) :=
  match dh_lookup_dir s0 d0_ref with
  | none => none
  | some d0 => d0.dhd_parent

/-- Note: the directory branch writes the parent into `s0`, not `s1` (as in Lem). -/
-- SibylFS t_dir_heap.lem_cppo:439
def dhops_link (s0 : dir_heap_state) (ent : dh_entry) (d0_ref : dh_dir_ref) (nm : name) :
    dir_heap_state :=
  let s1 := dh_update_dir_entries s0 d0_ref nm (some ent)
  -- increase st_nlink for the fs object
  match ent with
  | .File_ref_entry f_ref =>
    let file := (dh_lookup_file s1 f_ref).getD default
    dh_update_files s1 f_ref (some { file with dhf_nlink := file.dhf_nlink + 1 })
  | .Dir_ref_entry d_ref =>
    let dir := (dh_lookup_dir s1 d_ref).getD default
    -- increase the link count of the parent
    let parent := (dh_lookup_dir s1 d0_ref).getD default
    let s1 := dh_update_dirs s0 d0_ref (some { parent with dhd_nlink := parent.dhd_nlink + 1 })
    -- increase the link count of the dir
    dh_update_dirs s1 d_ref (some { dir with dhd_nlink := dir.dhd_nlink + 1 })

-- SibylFS t_dir_heap.lem_cppo:456
def dhops_link_file (s0 : dir_heap_state) (i1_ref : dh_file_ref) (d0_ref : dh_dir_ref) (nm : name) :
    dir_heap_state :=
  dhops_link s0 (.File_ref_entry i1_ref) d0_ref nm

/-- Lem `fromJust` on the entry: if [nm] is not in [d0_ref] Lem fails; we return [s0]. -/
-- SibylFS t_dir_heap.lem_cppo:464
def dhops_unlink (s0 : dir_heap_state) (d0_ref : dh_dir_ref) (nm : name) : dir_heap_state :=
  let parent := (dh_lookup_dir s0 d0_ref).getD default
  match fmap_lookup parent.dhd_entries nm with
  | none => s0
  | some ent =>
    -- decrease st_nlink for the fs object
    let s1 :=
      match ent with
      | .File_ref_entry f_ref =>
        let file := (dh_lookup_file s0 f_ref).getD default
        dh_update_files s0 f_ref (some { file with dhf_nlink := file.dhf_nlink - 1 })
      | .Dir_ref_entry d_ref =>
        -- decrease link count of the dir to unlink
        let dir := (dh_lookup_dir s0 d_ref).getD default
        let s0 := dh_update_dirs s0 d_ref (some { dir with dhd_nlink := dir.dhd_nlink - 1 })
        -- decrease link count of the parent dir as well (the implicit link from the dir to the
        -- parent is removed)
        dh_update_dirs s0 d0_ref (some { parent with dhd_nlink := parent.dhd_nlink - 1 })
    -- unlink
    dh_update_dir_entries s1 d0_ref nm none

-- SibylFS t_dir_heap.lem_cppo:490
def dhops_mkdir (s0 : dir_heap_state) (d0_ref : dh_dir_ref) (nm : name) :
    dir_heap_state × dh_dir_ref :=
  let (s1, (d1_ref, d1)) := dh_create_new_dir s0
  -- set parent of d1 to d0
  let d1' := { d1 with dhd_parent := some (d0_ref, nm), dhd_nlink := d1.dhd_nlink + 1 }
  let s2 := dh_update_dirs s1 d1_ref (some d1')
  -- add d1 to entries of d0
  let s3 := dh_update_dir_entries s2 d0_ref nm (some (.Dir_ref_entry d1_ref))
  -- increase st_nlink of d0 since it has a new subdirectory link
  let s4 :=
    let parent := (dh_lookup_dir s3 d0_ref).getD default
    dh_update_dirs s3 d0_ref (some { parent with dhd_nlink := parent.dhd_nlink + 1 })
  (s4, d1_ref)

-- SibylFS t_dir_heap.lem_cppo:513
def dhops_mkfile (s0 : dir_heap_state) (d0_ref : dh_dir_ref) (nm : name) :
    dir_heap_state × dh_file_ref :=
  let (s1, (i0_ref, _)) := dh_create_new_file s0
  let s2 := dh_update_dir_entries s1 d0_ref nm (some (.File_ref_entry i0_ref))
  -- set nlink to 1 after the creation of the file
  let s3 :=
    let file := (dh_lookup_file s2 i0_ref).getD default
    dh_update_files s2 i0_ref (some { file with dhf_nlink := file.dhf_nlink })
  (s3, i0_ref)

/-- Note: does not update `dhd_parent` of a moved directory (as in Lem). Lem `fromJust` on the
source entry; if it is missing we return [s0]. -/
-- SibylFS t_dir_heap.lem_cppo:530
def dhops_mv (s0 : dir_heap_state) (d0_ref : dh_dir_ref) (name0 : name) (d1_ref : dh_dir_ref)
    (name1 : name) : dir_heap_state :=
  match dh_resolve s0 d0_ref name0 with
  | none => s0
  | some ent =>
    let s0 := if (dh_resolve s0 d1_ref name1).isNone then s0 else dhops_unlink s0 d1_ref name1
    let s0 := dhops_link s0 ent d1_ref name1
    dhops_unlink s0 d0_ref name0

-- SibylFS t_dir_heap.lem_cppo:547
def dhops_read (s0 : dir_heap_state) (i0_ref : dh_file_ref) : dir_heap_state × ret_value :=
  let i0 := (dh_lookup_file s0 i0_ref).getD default
  (s0, .RV_bytes i0.dhf_contents)

-- SibylFS t_dir_heap.lem_cppo:559
def dhops_readdir (s0 : dir_heap_state) (d0_ref : dh_dir_ref) : dir_heap_state × List name :=
  let d0 := (dh_lookup_dir s0 d0_ref).getD default
  let name_fset := fmap_dom d0.dhd_entries
  let names := (list_from_finset name_fset).mergeSort (fun a b => compare a b != .gt)
  (s0, names)

-- SibylFS t_dir_heap.lem_cppo:572
def dhops_sysconf (s0 : dir_heap_state) (sc : sysconf_value) : Nat :=
  match fmap_lookup s0.dhs_state_config.dhs_sysconfig sc with
  | some v => v
  | none => sysconf_default sc

-- SibylFS t_dir_heap.lem_cppo:582
def dhops_write (s0 : dir_heap_state) (i0_ref : dh_file_ref) (c : ty_bytes) : dir_heap_state :=
  let i0 := (dh_lookup_file s0 i0_ref).getD default
  dh_update_files s0 i0_ref (some { i0 with dhf_contents := c })

-- SibylFS t_dir_heap.lem_cppo:595
def dhops_readlink (s0 : dir_heap_state) (i0_ref : dh_file_ref) : ty_bytes :=
  ((dh_lookup_file s0 i0_ref).getD default).dhf_contents

-- SibylFS t_dir_heap.lem_cppo:606
def dhops_symlink (s0 : dir_heap_state) (d0_ref : dh_dir_ref) (nm : name) (bs : ty_bytes)
    (perm : file_perm) : dir_heap_state :=
  let (s1, (i0_ref, i0)) := dh_create_new_file s0
  let i0' := { i0 with dhf_kind := .S_IFLNK, dhf_perm := perm, dhf_contents := bs }
  let s2 := dh_update_files s1 i0_ref (some i0')
  dh_update_dir_entries s2 d0_ref nm (some (.File_ref_entry i0_ref))

-- SibylFS t_dir_heap.lem_cppo:619
def dhops_stat_file (s0 : dir_heap_state) (i0_ref : dh_file_ref) : ty_stats :=
  let i0 := (dh_lookup_file s0 i0_ref).getD default
  { st_dev := default_st_dev  -- not implemented yet, use default
    st_ino := dest_File_ref s0 i0_ref
    st_kind := i0.dhf_kind
    st_perm := i0.dhf_perm
    st_nlink := i0.dhf_nlink
    st_uid := i0.dhf_uid
    st_gid := i0.dhf_gid
    st_rdev := default_st_rdev  -- not implemented yet, use default
    st_size := Int.ofNat (T_list_array.dim i0.dhf_contents)
    st_atime := i0.dhf_atime
    st_mtime := i0.dhf_mtime
    st_ctime := i0.dhf_ctime }

-- SibylFS t_dir_heap.lem_cppo:637
def dhops_stat_dir (s0 : dir_heap_state) (d0_ref : dh_dir_ref) : ty_stats :=
  let d0 := (dh_lookup_dir s0 d0_ref).getD default
  { st_dev := default_st_dev
    st_ino := dest_Dir_ref s0 d0_ref
    st_kind := .S_IFDIR
    st_perm := d0.dhd_perm
    st_nlink := d0.dhd_nlink
    st_uid := d0.dhd_uid
    st_gid := d0.dhd_gid
    st_rdev := default_st_rdev
    st_size := d0.dhd_size
    st_atime := d0.dhd_atime
    st_mtime := d0.dhd_mtime
    st_ctime := d0.dhd_ctime }

/-! ### Observer management -/

-- SibylFS t_dir_heap.lem_cppo:659
def dhops_observe_dir_register (s : dir_heap_state) (d0_ref : dh_dir_ref) :
    dir_heap_state × ty_od_handle dh_dir_ref :=
  let d0 := (dh_lookup_dir s d0_ref).getD default
  let dh := fmap_fold (fun k _ m => if k ≥ m then k + 1 else m) d0.dhd_observers 0
  let d1 := { d0 with dhd_observers := fmap_update d0.dhd_observers (dh, []) }
  (dh_update_dirs s d0_ref (some d1), .OD_handle dh d0_ref)

-- SibylFS t_dir_heap.lem_cppo:676
def dhops_observe_dir (s : dir_heap_state) : ty_od_handle dh_dir_ref →
    dir_heap_state × List ty_od_entry
  | .OD_handle dh d0_ref =>
    let d0 := (dh_lookup_dir s d0_ref).getD default
    let entries := ((fmap_lookup d0.dhd_observers dh).getD []).reverse
    let d1 := { d0 with dhd_observers := fmap_update d0.dhd_observers (dh, []) }
    (dh_update_dirs s d0_ref (some d1), entries)

-- SibylFS t_dir_heap.lem_cppo:686
def dhops_observe_dir_unregister (s : dir_heap_state) : ty_od_handle dh_dir_ref → dir_heap_state
  | .OD_handle dh d0_ref =>
    let d0 := (dh_lookup_dir s d0_ref).getD default
    let d1 := { d0 with dhd_observers := fmap_remove d0.dhd_observers dh }
    dh_update_dirs s d0_ref (some d1)

/-! ### Permission management -/

-- SibylFS t_dir_heap.lem_cppo:699
def dhops_set_perm_file (s0 : dir_heap_state) (perms : file_perm) (i0_ref : dh_file_ref) :
    dir_heap_state :=
  match dh_lookup_file s0 i0_ref with
  | none => s0  -- do nothing if the ref is not valid
  | some f => dh_update_files s0 i0_ref (some { f with dhf_perm := perms })

-- SibylFS t_dir_heap.lem_cppo:706
def dhops_set_perm_dir (s0 : dir_heap_state) (perms : file_perm) (d0_ref : dh_dir_ref) :
    dir_heap_state :=
  match dh_lookup_dir s0 d0_ref with
  | none => s0
  | some d => dh_update_dirs s0 d0_ref (some { d with dhd_perm := perms })

-- SibylFS t_dir_heap.lem_cppo:713
def dhops_chown_file (s0 : dir_heap_state) (ugid : uid × gid) (i0_ref : dh_file_ref) :
    dir_heap_state :=
  match dh_lookup_file s0 i0_ref with
  | none => s0
  | some f => dh_update_files s0 i0_ref (some { f with dhf_uid := ugid.1, dhf_gid := ugid.2 })

-- SibylFS t_dir_heap.lem_cppo:721
def dhops_chown_dir (s0 : dir_heap_state) (ugid : uid × gid) (d0_ref : dh_dir_ref) :
    dir_heap_state :=
  match dh_lookup_dir s0 d0_ref with
  | none => s0
  | some d => dh_update_dirs s0 d0_ref (some { d with dhd_uid := ugid.1, dhd_gid := ugid.2 })

-- SibylFS t_dir_heap.lem_cppo:729
def dir_heap_perm_ops : perm_ops dh_dir_ref dh_file_ref dir_heap_state where
  pops_set_perm_file := dhops_set_perm_file
  pops_set_perm_dir := dhops_set_perm_dir
  pops_chown_file := dhops_chown_file
  pops_chown_dir := dhops_chown_dir
  pops_uid_is_superuser _ u := u = root_uid

/-! ### Putting everything together -/

-- SibylFS t_dir_heap.lem_cppo:746
def dir_heap_ops : fs_ops dh_dir_ref dh_file_ref dir_heap_state where
  fops_get_init_state _ := dh_initial_state
  fops_get_parent := dhops_get_parent
  fops_get_root s0 := some (dh_get_root s0.dhs_state_fs)
  fops_dest_dir_ref := dest_Dir_ref
  fops_dest_file_ref := dest_File_ref
  fops_file_ref_eq _ f0_ref f1_ref := f0_ref = f1_ref
  fops_dir_ref_eq _ d0_ref d1_ref := d0_ref = d1_ref
  fops_link_file := dhops_link_file
  fops_unlink := dhops_unlink
  fops_mkdir := dhops_mkdir
  fops_mvfile := dhops_mv
  fops_mvdir := dhops_mv
  fops_read := dhops_read
  fops_readdir := dhops_readdir
  fops_resolve := dh_resolve
  fops_lookup_sysconf := dhops_sysconf
  fops_write := dhops_write
  fops_mkfile := dhops_mkfile
  fops_readlink := dhops_readlink
  fops_symlink := dhops_symlink
  fops_stat_file := dhops_stat_file
  fops_stat_dir := dhops_stat_dir
  fops_lstat := dhops_stat_file  -- lstat behaves like stat apart from not resolving symlink
  fops_observe_dir_register := dhops_observe_dir_register
  fops_observe_dir := dhops_observe_dir
  fops_observe_dir_unregister := dhops_observe_dir_unregister

-- SibylFS t_dir_heap.lem_cppo:778
def dir_heap_env : dh_environment where
  env_ops := dir_heap_ops
  env_arch := default_arch
  env_prms := full_permissions
  env_perm_ops := dir_heap_perm_ops

-- SibylFS t_dir_heap.lem_cppo:788
def dh_trans : dh_os_state → os_label → Finset dh_os_state_or_special := os_trans

-- SibylFS t_dir_heap.lem_cppo:791
def dh_init_state (arch : ty_arch) (no_root : Bool) : dh_os_state :=
  let env := { dir_heap_env with env_arch := arch }
  os_init_state no_root env

-- SibylFS t_dir_heap.lem_cppo:798
def dh_allowed_results_for_pid (pid : ty_pid) (s0 : dh_os_state) :
    Finset (error_or_value ret_value) :=
  allowed_results_for_pid pid s0

end RV64.User.Env.Sibyl
