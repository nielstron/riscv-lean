import RISCV.User.Env.Sibyl.Permissions

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_fs_spec.lem_cppo`, module `Resolve` (lines 1955-2370, `aspect_perms`).
ISC license; see `Prelude.lean` for the notice.
-/

/-!
# Resolving paths (`Resolve`)

Two Lem definitions recurse in a way Lean cannot see terminating, because termination depends on
the file-system state reached through the opaque `fs_ops` record:

* `real_path_dir_ref` walks up the parent chain ("there is a fixed mapping to absolute dirs");
* `alt_rr` follows symlinks, bounded by `SC_SYMLOOP_MAX`.

Both get an explicit `fuel` argument (`resolve_fuel`, far beyond any reachable depth). This is a
**translation deviation**: on fuel exhaustion `real_path_dir_ref` returns the root path and
`alt_rr` returns `RR_error (ELOOP, Nothing)`. The Lem definitions call `failwith` in the
"disconnected directory" and "no root" cases; we return the root path / skip there and say so at
each site.
-/

namespace RV64.User.Env.Sibyl

/-- Fuel for the two recursions above. -/
def resolve_fuel : Nat := 1 <<< 20

section
variable {δ φ ι : Type}

/-! ## real_path_dir_ref -/

/-- Lem: `failwith "is_root_dir: impossible: no root"` if there is no root; we return `false`. -/
-- SibylFS t_fs_spec.lem_cppo:1974
def is_root_dir (ops : fs_ops δ φ ι) (s0 : ι) (d0_ref : δ) : Bool :=
  match ops.fops_get_root s0 with
  | none => false
  | some root => ops.fops_dir_ref_eq s0 root d0_ref

/-- get the real path, given a dir_ref; the real path of "/" is ["";""] the real path of "/n" is
["";"n"]. Lem: `failwith` for a disconnected directory; we return the path built so far from the
root. -/
-- SibylFS t_fs_spec.lem_cppo:1986
def real_path_dir_ref_fuel (ops : fs_ops δ φ ι) (s0 : ι) : Nat → δ → List name
  | 0, _ => [[], []]
  | fuel + 1, d0_ref =>
    match is_root_dir ops s0 d0_ref with
    | true => [[], []]  -- if root, return the corresponding real path
    | false =>
      match ops.fops_get_parent s0 d0_ref with
      | none => [[], []]  -- Lem: failwith "real_path_dir_ref: disconnected directory? FIXME"
      | some (d1_ref, n) =>
        if is_root_dir ops s0 d1_ref then [[], n]
        else real_path_dir_ref_fuel ops s0 fuel d1_ref ++ [n]

def real_path_dir_ref (ops : fs_ops δ φ ι) (s0 : ι) (d0_ref : δ) : List name :=
  real_path_dir_ref_fuel ops s0 resolve_fuel d0_ref

/-! ## Datatype for resolve results -/

/-- this is a cutdown version of res_name that is used during resolution. -/
-- SibylFS t_fs_spec.lem_cppo:2026
inductive ty_resolve_relative_result (δ φ : Type)
  | RR_dir (d : δ)
  | RR_file (d : δ) (n : name) (f : φ)
  | RR_none (d : δ) (n : name)
  | RR_error (e : error) (r : Option (ty_resolve_relative_result δ φ))

-- SibylFS t_fs_spec.lem_cppo:2039
def ty_resolve_relative_result2res_name (ops : fs_ops δ φ ι) (s0 : ι) (cwd : δ)
    (nl : ty_name_list) : ty_resolve_relative_result δ φ → res_name δ φ
  | .RR_dir d0_ref =>
    let rp : ty_realpath_rec δ := ⟨cwd, nl, real_path_dir_ref ops s0 d0_ref⟩
    .RN_dir d0_ref rp
  | .RR_file d0_ref n i0_ref =>
    let rp : ty_realpath_rec δ := ⟨cwd, nl, modify_if_root (real_path_dir_ref ops s0 d0_ref) ++ [n]⟩
    .RN_file d0_ref n i0_ref rp
  | .RR_none d0_ref n =>
    let rp : ty_realpath_rec δ := ⟨cwd, nl, modify_if_root (real_path_dir_ref ops s0 d0_ref) ++ [n]⟩
    .RN_none d0_ref n rp
  | .RR_error e res_without_sl =>
    .RN_error e (.mk cwd (some nl)
      (match res_without_sl with
       | none => none
       | some r => some (ty_resolve_relative_result2res_name ops s0 cwd nl r)))
where
  modify_if_root (rp : List name) : List name := if rp = [[], []] then [[]] else rp

/-! ## Split path into name lists -/

/-- [split_path_string] splits a path into a non-empty list of names separated by "/". -/
-- SibylFS t_fs_spec.lem_cppo:2067
def split_path_string (path : LStr) : ty_name_list :=
  let p := path
  let f1 (acc : List name × List UInt8) (c : UInt8) : List name × List UInt8 :=
    let (ns, cur) := acc
    if c = 47 /- '/' -/ then (ns ++ [cur.reverse], []) else (ns, c :: cur)
  let (ns, cur) := p.foldl f1 ([], [])
  let ns := ns ++ [cur.reverse]
  make_ty_name_list ns  -- invariant: ns is not []

/-- inverse of split_path_string -/
-- SibylFS t_fs_spec.lem_cppo:2076
def ty_name_list_to_string : ty_name_list → LStr
  | .Name_list n nl => nl.foldl (fun sofar n => sofar ++ [47] ++ n) n

/-! ## resolve_relative -/

open open_flag in
/-- whether to follow the last symlink when resolving paths for a command -/
-- SibylFS t_fs_spec.lem_cppo:2092
def follow_last_symlink (env : environment δ φ ι) (cmd : ty_os_command) : Bool :=
  let arch := architecture_of_ty_arch env.env_arch
  let dummy := true  -- some commands don't have paths, so follow_last_symlink is irrelevant
  match cmd with
  | .OS_CLOSE _ => dummy
  | .OS_LINK .. => if is_mac_os_x_arch env || is_freebsd_arch env then true else false
  | .OS_MKDIR .. => false
  | .OS_OPEN _ fs _ =>
    let oflags := arch.arch_open_flags_of_int fs
    if finset_mem O_EXCL oflags && finset_mem O_CREAT oflags then false  -- posix/open.md O_EXCL:3
    else if finset_mem O_NOFOLLOW oflags then false  -- posix/open.md ELOOP:1
    else true
  | .OS_PREAD .. => dummy
  | .OS_READ .. => dummy
  | .OS_READDIR _ => dummy
  | .OS_OPENDIR _ => true  -- can't opendir a symlink
  | .OS_REWINDDIR _ => dummy
  | .OS_CLOSEDIR _ => dummy
  | .OS_READLINK _ => false  -- FIXME on Linux, it does follow if there is a trailing slash
  | .OS_RENAME .. => false
  | .OS_RMDIR _ => false
  | .OS_STAT _ => true
  | .OS_LSTAT _ => false  -- lstat doesn't follow
  | .OS_SYMLINK .. => false
  | .OS_TRUNCATE .. => true  -- can't truncate a link
  | .OS_UNLINK _ => false
  | .OS_PWRITE .. => dummy
  | .OS_WRITE .. => dummy
  | .OS_UMASK _ => dummy
  | .OS_CHMOD .. => true
  | .OS_CHOWN .. => true
  | .OS_CHDIR _ => true
  | .OS_LSEEK .. => dummy
  | .OS_EXTENDED_CMD _ => dummy

-- SibylFS t_fs_spec.lem_cppo:2135
def is_OS_READLINK : ty_os_command → Bool | .OS_READLINK _ => true | _ => false
-- SibylFS t_fs_spec.lem_cppo:2137
def is_OS_LSTAT : ty_os_command → Bool | .OS_LSTAT _ => true | _ => false

-- SibylFS t_fs_spec.lem_cppo:2139
structure rr_params (δ φ ι : Type) where
  rr_env : environment δ φ ι
  rr_s0 : ι
  rr_cmd : ty_os_command

-- SibylFS t_fs_spec.lem_cppo:2148
structure rr_input (δ : Type) where
  rr_symlinks_so_far : Nat
  rr_so_far : δ
  rr_ns : List name

-- SibylFS t_fs_spec.lem_cppo:2150
inductive rr_output (δ φ : Type)
  | RR_inter (i : rr_input δ)
  | RR_final (r : ty_resolve_relative_result δ φ)

-- SibylFS t_fs_spec.lem_cppo:2160
def rr_dot_dot (ps : rr_params δ φ ι) (symlinks_so_far : Nat) (so_far : δ) (ns : List name) :
    rr_output δ φ :=
  match ps.rr_env.env_ops.fops_get_parent ps.rr_s0 so_far with
  | none => .RR_inter ⟨symlinks_so_far, so_far, ns⟩
    -- FIXME not correct for disconnected dirs - should probably throw an exception ENOENT
  | some (dir_ref, _) => .RR_inter ⟨symlinks_so_far, dir_ref, ns⟩

-- SibylFS t_fs_spec.lem_cppo:2171
def read_symlink_as_string (env : environment δ φ ι) (s0 : ι) (i0_ref : φ) : LStr :=
  let bs := env.env_ops.fops_readlink s0 i0_ref
  T_list_array.to_string bs

open open_flag in
/-- i0_ref is a symlink. Lem `fromJust` on the root: if there is no root we resolve relative to
`so_far` (unreachable for the dir heap, which always has a root). -/
-- SibylFS t_fs_spec.lem_cppo:2185
def rr_symlink (ps : rr_params δ φ ι) (symlinks_so_far : Nat) (so_far : δ) (ns : List name)
    (n : name) (i0_ref : φ) : rr_output δ φ :=
  -- do we follow the symlink?
  let is_last_component := ns.all (fun s => s = [])
  let follow_last_symlink := follow_last_symlink ps.rr_env ps.rr_cmd
  let follow_symlink :=
    match is_linux_arch ps.rr_env with
    | true =>
      if is_last_component then
        follow_last_symlink ||
          (let is_os_open_nofollow :=
             match ps.rr_cmd with
             | .OS_OPEN _ fs _ =>
               let arch := architecture_of_ty_arch ps.rr_env.env_arch
               let oflags := arch.arch_open_flags_of_int fs
               finset_mem O_NOFOLLOW oflags
             | _ => false
           (is_OS_READLINK ps.rr_cmd || is_OS_LSTAT ps.rr_cmd || is_os_open_nofollow) && ns != [])
      else true
    | false => ns != [] || follow_last_symlink
  match follow_symlink with
  | true =>
    -- check whether too many symbolic links have already been followed
    if symlinks_so_far ≥ ps.rr_env.env_ops.fops_lookup_sysconf ps.rr_s0 .SC_SYMLOOP_MAX then
      .RR_final (.RR_error .ELOOP none)
    else
    let s := read_symlink_as_string ps.rr_env ps.rr_s0 i0_ref
    let nl := split_path_string s
    if nl_starts_with_slash nl then
      let root := (ps.rr_env.env_ops.fops_get_root ps.rr_s0).getD so_far
      .RR_inter ⟨symlinks_so_far + 1, root, ty_name_list_to_list nl ++ ns⟩
    else
      .RR_inter ⟨symlinks_so_far + 1, so_far, ty_name_list_to_list nl ++ ns⟩
  | false =>
    -- in this case, ns=[] and follow_last_symlink was false; return the symlink itself
    .RR_final (.RR_file so_far n i0_ref)

/-- Fuel: see the module doc. -/
-- SibylFS t_fs_spec.lem_cppo:2232
def alt_rr_fuel (ps : rr_params δ φ ι) : Nat → Nat → δ → List name → ty_resolve_relative_result δ φ
  | 0, _, _, _ => .RR_error .ELOOP none
  | fuel + 1, symlinks_so_far, so_far, ns =>
    match ns with
    | [] => .RR_dir so_far
    | n :: ns =>
      -- if we have no search permission on component n, raise EACCES, except on Linux for the
      -- parent directory
      if !(ps.rr_env.env_prms.cp_has_dir_search_permission ps.rr_s0 so_far) &&
          !(is_linux_arch ps.rr_env && n = []) then
        .RR_error .EACCES none
      else
      let is_last_component := ns.all (fun s => s = [])
      -- process empty and . and .. entries
      if n = [] then alt_rr_fuel ps fuel symlinks_so_far so_far ns
      else if n = lstr "." then alt_rr_fuel ps fuel symlinks_so_far so_far ns
      else if n = lstr ".." then
        match rr_dot_dot ps symlinks_so_far so_far ns with
        | .RR_inter i0 => alt_rr_fuel ps fuel i0.rr_symlinks_so_far i0.rr_so_far i0.rr_ns
        | .RR_final r => r
      else
      -- try and resolve n (the next path component)
      let m := ps.rr_env.env_ops.fops_resolve ps.rr_s0 so_far n
      match m with
      | none =>
        if is_last_component then .RR_none so_far n else .RR_error .ENOENT none
        -- posix/rename.md ENOENT:2; posix/link.md ENOENT:1; posix/rmdir.md ENOENT:2
      | some entry =>
        match entry with
        | .Dir_ref_entry d0_ref => alt_rr_fuel ps fuel symlinks_so_far d0_ref ns
        | .File_ref_entry i0_ref =>
          let is_symlink := (ps.rr_env.env_ops.fops_stat_file ps.rr_s0 i0_ref).st_kind == .S_IFLNK
          match is_symlink with
          | true =>
            match rr_symlink ps symlinks_so_far so_far ns n i0_ref with
            | .RR_inter i0 => alt_rr_fuel ps fuel i0.rr_symlinks_so_far i0.rr_so_far i0.rr_ns
            | .RR_final r => r
          | false =>
            match ns with
            | [] => .RR_file so_far n i0_ref  -- return if no more path components to process
            | _ =>
              -- a file which is not a symlink and not the last component: always an error; for
              -- trailing slashes, also return the file found.
              let opt := if is_last_component then some (.RR_file so_far n i0_ref) else none
              .RR_error .ENOTDIR opt

def alt_rr (ps : rr_params δ φ ι) (symlinks_so_far : Nat) (so_far : δ) (ns : List name) :
    ty_resolve_relative_result δ φ :=
  alt_rr_fuel ps resolve_fuel symlinks_so_far so_far ns

-- SibylFS t_fs_spec.lem_cppo:2282
def resolve_relative (env : environment δ φ ι) (s0 : ι) (cmd : ty_os_command)
    (symlinks_so_far : Nat) (so_far : δ) (ns : List name) : ty_resolve_relative_result δ φ :=
  alt_rr ⟨env, s0, cmd⟩ symlinks_so_far so_far ns

/-- if a path starts with two slashes, the behaviour is impl defined. (Lem's `failwith` case is
unreachable: it is excluded by the previous match arm.) -/
-- SibylFS t_fs_spec.lem_cppo:2290
def path_starts_with_exactly_two_slashes : cstring → Bool
  | .CS_Null => false
  | .CS_Some s =>
    let nl := split_path_string s
    match ty_name_list_to_list nl with
    | [[], []] => false  -- /
    | [] :: [] :: xs =>
      match xs with
      | [] => false  -- impossible: case considered above
      | [[]] => true  -- //
      | [] :: _ => false  -- three slashes
      | _ => true  -- //tom
    | _ => false

/-- process path is only called on paths that do NOT start with two slashes. Lem `fromJust` on the
root: we fall back to `cwd` (unreachable for the dir heap). -/
-- SibylFS t_fs_spec.lem_cppo:2315
def process_path (env : environment δ φ ι) (s0 : ι) (cwd : δ) (cmd : ty_os_command)
    (path : cstring) : res_name δ φ :=
  match path with
  | .CS_Null => .RN_error .ENOENT (.mk cwd none none)
  | .CS_Some path =>
    let nl := split_path_string path
    if path = [] then
      .RN_error .ENOENT (.mk cwd (some nl) none)
      -- posix/rename.md ENOENT:3; posix/link.md ENOENT:3; posix/rmdir.md ENOENT:3
    else
      let init_cwd :=
        if nl_starts_with_slash nl then (env.env_ops.fops_get_root s0).getD cwd else cwd
      let res := resolve_relative env s0 cmd 0 init_cwd (ty_name_list_to_list nl)
      ty_resolve_relative_result2res_name env.env_ops s0 cwd nl res

/-- Mac OS X hack: resolve after removing trailing slashes. -/
-- SibylFS t_fs_spec.lem_cppo:2339
def process_path_no_follow_no_trailing_slash (env : environment δ φ ι) (s0 : ι) (cwd : δ)
    (path : cstring) : res_name δ φ :=
  let cmd := ty_os_command.OS_READLINK path
  let path :=
    match path with
    | .CS_Null => .CS_Null
    | .CS_Some path =>
      -- strip trailing slashes
      .CS_Some ((path.reverse.dropWhile (· = 47)).reverse)
  process_path env s0 cwd cmd path

/-- Lem `fromJust` on the root; if there is none we return `RN_error ENOENT` (unreachable for the dir
heap). -/
-- SibylFS t_fs_spec.lem_cppo:2357
def process_path_from_root (env : environment δ φ ι) (s0 : ι) (cmd : ty_os_command)
    (path : cstring) : Option (res_name δ φ) :=
  (env.env_ops.fops_get_root s0).map (fun root => process_path env s0 root cmd path)

-- SibylFS t_fs_spec.lem_cppo:2365
def res_name_is_symlink (ops : fs_ops δ φ ι) (s0 : ι) : res_name δ φ → Bool
  | .RN_file _ _ i0_ref _ => (ops.fops_stat_file s0 i0_ref).st_kind == .S_IFLNK
  | _ => false

end

end RV64.User.Env.Sibyl
