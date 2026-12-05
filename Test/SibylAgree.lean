import RISCV.User.Env.Sibyl.DirHeap
import Std.Data.HashSet

/-!
Agreement of the Lean port of SibylFS with the original.

`scripts/sibylcheck` builds the original SibylFS checker from the sources the port was translated
from, and a small OCaml program (`agree`) that runs SibylFS's own transition function over traces
(SibylFS's own parser reads them). For every label it prints the number of normal states and the
special states it leads to, and at every return the results the specification allows and the
results execution continues with (the checker's rule).
States are compared by number of distinct states (see `distinctCount`). This program reads that output (stdin),
replays every label with the port (`dh_trans`, `dh_allowed_results_for_pid`, from
`dh_init_state`), and reports the first step of each trace where the two differ.

Usage: `lake exe sibylagree < agree.out`
-/

open RV64.User.Env.Sibyl

/-! ## S-expressions (sexplib's machine format) -/

inductive Sexp | atom (s : List UInt8) | list (l : List Sexp)
  deriving Inhabited, BEq

partial def Sexp.render : Sexp → String
  | .atom s => String.fromUTF8! ⟨s.toArray⟩ |>.quote
  | .list l => "(" ++ " ".intercalate (l.map render) ++ ")"

def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- an escaped string's body, from after the opening quote; OCaml escapes -/
partial def parseQuoted (bs : ByteArray) (i : Nat) (acc : Array UInt8) : Except String (List UInt8 × Nat) :=
  if h : i < bs.size then
    let b := bs[i]
    if b == 34 then .ok (acc.toList, i + 1)
    else if b == 92 then
      if i + 1 < bs.size then
        let c := bs[i+1]!
        if isDigit c then
          let n := (bs[i+1]!.toNat - 48) * 100 + (bs[i+2]!.toNat - 48) * 10 + (bs[i+3]!.toNat - 48)
          parseQuoted bs (i + 4) (acc.push n.toUInt8)
        else if c == 120 then  -- \xHH
          let hex (d : UInt8) : Nat := if isDigit d then d.toNat - 48 else (d.toNat ||| 32) - 87
          parseQuoted bs (i + 4) (acc.push (hex bs[i+2]! * 16 + hex bs[i+3]!).toUInt8)
        else if c == 10 then  -- escaped newline: skip it and the following blanks
          let rec skip (j : Nat) : Nat := if j < bs.size && (bs[j]! == 32 || bs[j]! == 9) then skip (j+1) else j
          parseQuoted bs (skip (i + 2)) acc
        else
          let e : UInt8 := match c with
            | 110 => 10 | 116 => 9 | 114 => 13 | 98 => 8 | _ => c
          parseQuoted bs (i + 2) (acc.push e)
      else .error "unterminated escape"
    else parseQuoted bs (i + 1) (acc.push b)
  else .error "unterminated string"

def isBlank (b : UInt8) : Bool := b == 32 || b == 10 || b == 9 || b == 13

partial def parseSexp (bs : ByteArray) (i : Nat) : Except String (Sexp × Nat) := do
  let rec skip (j : Nat) : Nat := if j < bs.size && isBlank bs[j]! then skip (j+1) else j
  let i := skip i
  if i ≥ bs.size then throw "unexpected end of input"
  let b := bs[i]!
  if b == 40 then
    let rec items (j : Nat) (acc : Array Sexp) : Except String (List Sexp × Nat) := do
      let j := skip j
      if j ≥ bs.size then throw "unterminated list"
      if bs[j]! == 41 then return (acc.toList, j + 1)
      let (s, j') ← parseSexp bs j
      items j' (acc.push s)
    let (l, j) ← items (i + 1) #[]
    return (.list l, j)
  else if b == 34 then
    let (s, j) ← parseQuoted bs (i + 1) #[]
    return (.atom s, j)
  else
    let rec atomEnd (j : Nat) : Nat :=
      if j < bs.size && !isBlank bs[j]! && bs[j]! != 40 && bs[j]! != 41 && bs[j]! != 34 then atomEnd (j+1) else j
    let j := atomEnd i
    return (.atom (bs.extract i j).toList, j)

/-! ## Decoding into the port's types -/

abbrev D := Except String

def str (s : List UInt8) : String := String.fromUTF8! ⟨s.toArray⟩

def Sexp.atomStr : Sexp → D String
  | .atom s => pure (str s)
  | s => throw s!"expected an atom, got {s.render}"

def Sexp.nat (s : Sexp) : D Nat := do
  let a ← s.atomStr
  a.toNat?.elim (throw s!"expected a natural number, got {a}") pure

def Sexp.int (s : Sexp) : D Int := do
  let a ← s.atomStr
  a.toInt?.elim (throw s!"expected an integer, got {a}") pure

/-- `(C args)`: the constructor name and its arguments. sexplib prints a constructor whose
argument is a parenthesized tuple as `(C (a b))`, one with several arguments as `(C a b)`; for
`n > 1` arguments both are accepted. -/
def Sexp.ctor (n : Nat) : Sexp → D (String × List Sexp)
  | .atom s => if n = 0 then pure (str s, []) else throw s!"constructor {str s} without arguments"
  | .list (.atom c :: args) =>
    match args with
    | [.list xs] => if n > 1 && xs.length = n then pure (str c, xs) else
                    if n = 1 then pure (str c, args) else throw s!"{str c}: wrong arity"
    | _ => if args.length = n then pure (str c, args) else throw s!"{str c}: wrong arity"
  | s => throw s!"expected a constructor, got {s.render}"

def Sexp.ctorName : Sexp → D String
  | .atom s => pure (str s)
  | .list (.atom c :: _) => pure (str c)
  | s => throw s!"expected a constructor, got {s.render}"

def Sexp.tagged (tag : String) (s : Sexp) : D Sexp := do
  let (c, args) ← s.ctor 1
  if c != tag then throw s!"expected {tag}, got {c}"
  return args[0]!

def Sexp.items : Sexp → D (List Sexp)
  | .list l => pure l
  | s => throw s!"expected a list, got {s.render}"

def Sexp.field (s : Sexp) (k : String) : D Sexp := do
  for f in ← s.items do
    if let .list [.atom k', v] := f then
      if str k' == k then return v
  throw s!"no field {k}"

def Sexp.field? (s : Sexp) (k : String) : Option Sexp :=
  match s.field k with | .ok v => some v | .error _ => none

def Sexp.opt {α} (f : Sexp → D α) (s : Sexp) : D (Option α) := do
  match ← s.items with
  | [] => pure none
  | [x] => some <$> f x
  | _ => throw s!"expected an option, got {s.render}"

def Sexp.bytes : Sexp → D (List UInt8)
  | .atom s => pure s
  | s => throw s!"expected bytes, got {s.render}"

def dPid (s : Sexp) : D ty_pid := (.Pid ·) <$> ((s.tagged "Pid") >>= Sexp.nat)
def dFd (s : Sexp) : D ty_fd := (.FD ·) <$> ((s.tagged "FD") >>= Sexp.nat)
def dDh (s : Sexp) : D ty_dh := (.DH ·) <$> ((s.tagged "DH") >>= Sexp.nat)
def dUid (s : Sexp) : D uid := (.User_id ·) <$> ((s.tagged "User_id") >>= Sexp.nat)
def dGid (s : Sexp) : D gid := (.Group_id ·) <$> ((s.tagged "Group_id") >>= Sexp.nat)
def dInode (s : Sexp) : D inode := (.Inode ·) <$> ((s.tagged "Inode") >>= Sexp.nat)
def dFloat (s : Sexp) : D float_t := (.Float ·) <$> ((s.tagged "Float") >>= Sexp.nat)
def dPerm (s : Sexp) : D file_perm := (fun n => .File_perm n.toUInt32) <$> ((s.tagged "File_perm") >>= Sexp.nat)

def dCstring (s : Sexp) : D cstring := do
  match ← s.ctorName with
  | "CS_Null" => pure .CS_Null
  | "CS_Some" => (.CS_Some ·) <$> ((s.tagged "CS_Some") >>= Sexp.bytes)
  | c => throw s!"cstring: {c}"

def dFlags (s : Sexp) : D int_open_flags := do
  let n ← s.int
  if n < 0 then throw "negative open flags" else pure n.toNat.toUInt32

def dExt (s : Sexp) : D ty_os_ext_command := do
  match ← s.ctorName with
  | "OS_OPEN_CLOSE" => let (_, a) ← s.ctor 3; return .OS_OPEN_CLOSE (← dCstring a[0]!) (← dFlags a[1]!) (← a[2]!.opt dPerm)
  | "OS_ADD_USER_TO_GROUP" => let (_, a) ← s.ctor 2; return .OS_ADD_USER_TO_GROUP (← dUid a[0]!) (← dGid a[1]!)
  | "OS_DET_PREAD" => let (_, a) ← s.ctor 3; return .OS_DET_PREAD (← dFd a[0]!) (← a[1]!.nat) (← a[2]!.int)
  | "OS_DET_READ" => let (_, a) ← s.ctor 2; return .OS_DET_READ (← dFd a[0]!) (← a[1]!.nat)
  | "OS_DET_PWRITE" => let (_, a) ← s.ctor 4; return .OS_DET_PWRITE (← dFd a[0]!) (← a[1]!.bytes) (← a[2]!.nat) (← a[3]!.int)
  | "OS_DET_WRITE" => let (_, a) ← s.ctor 3; return .OS_DET_WRITE (← dFd a[0]!) (← a[1]!.bytes) (← a[2]!.nat)
  | c => throw s!"extended command: {c}"

def dCmd (s : Sexp) : D ty_os_command := do
  let c ← s.ctorName
  let a (n : Nat) : D (List Sexp) := Prod.snd <$> s.ctor n
  match c with
  | "OS_CLOSE" => let a ← a 1; return .OS_CLOSE (← dFd a[0]!)
  | "OS_LINK" => let a ← a 2; return .OS_LINK (← dCstring a[0]!) (← dCstring a[1]!)
  | "OS_MKDIR" => let a ← a 2; return .OS_MKDIR (← dCstring a[0]!) (← dPerm a[1]!)
  | "OS_OPEN" => let a ← a 3; return .OS_OPEN (← dCstring a[0]!) (← dFlags a[1]!) (← a[2]!.opt dPerm)
  | "OS_PREAD" => let a ← a 3; return .OS_PREAD (← dFd a[0]!) (← a[1]!.nat) (← a[2]!.int)
  | "OS_READ" => let a ← a 2; return .OS_READ (← dFd a[0]!) (← a[1]!.nat)
  | "OS_READDIR" => let a ← a 1; return .OS_READDIR (← dDh a[0]!)
  | "OS_OPENDIR" => let a ← a 1; return .OS_OPENDIR (← dCstring a[0]!)
  | "OS_REWINDDIR" => let a ← a 1; return .OS_REWINDDIR (← dDh a[0]!)
  | "OS_CLOSEDIR" => let a ← a 1; return .OS_CLOSEDIR (← dDh a[0]!)
  | "OS_READLINK" => let a ← a 1; return .OS_READLINK (← dCstring a[0]!)
  | "OS_RENAME" => let a ← a 2; return .OS_RENAME (← dCstring a[0]!) (← dCstring a[1]!)
  | "OS_RMDIR" => let a ← a 1; return .OS_RMDIR (← dCstring a[0]!)
  | "OS_STAT" => let a ← a 1; return .OS_STAT (← dCstring a[0]!)
  | "OS_LSTAT" => let a ← a 1; return .OS_LSTAT (← dCstring a[0]!)
  | "OS_SYMLINK" => let a ← a 2; return .OS_SYMLINK (← dCstring a[0]!) (← dCstring a[1]!)
  | "OS_TRUNCATE" => let a ← a 2; return .OS_TRUNCATE (← dCstring a[0]!) (← a[1]!.int)
  | "OS_UNLINK" => let a ← a 1; return .OS_UNLINK (← dCstring a[0]!)
  | "OS_PWRITE" => let a ← a 4; return .OS_PWRITE (← dFd a[0]!) (← a[1]!.bytes) (← a[2]!.nat) (← a[3]!.int)
  | "OS_WRITE" => let a ← a 3; return .OS_WRITE (← dFd a[0]!) (← a[1]!.bytes) (← a[2]!.nat)
  | "OS_UMASK" => let a ← a 1; return .OS_UMASK (← dPerm a[0]!)
  | "OS_CHMOD" => let a ← a 2; return .OS_CHMOD (← dCstring a[0]!) (← dPerm a[1]!)
  | "OS_CHOWN" => let a ← a 3; return .OS_CHOWN (← dCstring a[0]!) (← dUid a[1]!) (← dGid a[2]!)
  | "OS_CHDIR" => let a ← a 1; return .OS_CHDIR (← dCstring a[0]!)
  | "OS_LSEEK" => let a ← a 3; return .OS_LSEEK (← dFd a[0]!) (← a[1]!.int) (← a[2]!.int)
  | "OS_EXTENDED_CMD" => let a ← a 1; return .OS_EXTENDED_CMD (← dExt a[0]!)
  | c => throw s!"command: {c}"

def dError (s : Sexp) : D error := do
  match ← s.ctorName with
  | "EUNKNOWNERR" => let (_, a) ← s.ctor 1; return .EUNKNOWNERR (← a[0]!.int)
  | c =>
    let table : List (String × error) := [
      ("E2BIG", .E2BIG),
      ("EACCES", .EACCES),
      ("EAGAIN", .EAGAIN),
      ("EBADF", .EBADF),
      ("EBUSY", .EBUSY),
      ("ECHILD", .ECHILD),
      ("EDEADLK", .EDEADLK),
      ("EDOM", .EDOM),
      ("EEXIST", .EEXIST),
      ("EFAULT", .EFAULT),
      ("EFBIG", .EFBIG),
      ("EINTR", .EINTR),
      ("EINVAL", .EINVAL),
      ("EIO", .EIO),
      ("EISDIR", .EISDIR),
      ("EMFILE", .EMFILE),
      ("EMLINK", .EMLINK),
      ("ENAMETOOLONG", .ENAMETOOLONG),
      ("ENFILE", .ENFILE),
      ("ENODEV", .ENODEV),
      ("ENOENT", .ENOENT),
      ("ENOEXEC", .ENOEXEC),
      ("ENOLCK", .ENOLCK),
      ("ENOMEM", .ENOMEM),
      ("ENOSPC", .ENOSPC),
      ("ENOSYS", .ENOSYS),
      ("ENOTDIR", .ENOTDIR),
      ("ENOTEMPTY", .ENOTEMPTY),
      ("ENOTTY", .ENOTTY),
      ("ENXIO", .ENXIO),
      ("EPERM", .EPERM),
      ("EPIPE", .EPIPE),
      ("ERANGE", .ERANGE),
      ("EROFS", .EROFS),
      ("ESPIPE", .ESPIPE),
      ("ESRCH", .ESRCH),
      ("EXDEV", .EXDEV),
      ("EWOULDBLOCK", .EWOULDBLOCK),
      ("EINPROGRESS", .EINPROGRESS),
      ("EALREADY", .EALREADY),
      ("ENOTSOCK", .ENOTSOCK),
      ("EDESTADDRREQ", .EDESTADDRREQ),
      ("EMSGSIZE", .EMSGSIZE),
      ("EPROTOTYPE", .EPROTOTYPE),
      ("ENOPROTOOPT", .ENOPROTOOPT),
      ("EPROTONOSUPPORT", .EPROTONOSUPPORT),
      ("ESOCKTNOSUPPORT", .ESOCKTNOSUPPORT),
      ("EOPNOTSUPP", .EOPNOTSUPP),
      ("EPFNOSUPPORT", .EPFNOSUPPORT),
      ("EAFNOSUPPORT", .EAFNOSUPPORT),
      ("EADDRINUSE", .EADDRINUSE),
      ("EADDRNOTAVAIL", .EADDRNOTAVAIL),
      ("ENETDOWN", .ENETDOWN),
      ("ENETUNREACH", .ENETUNREACH),
      ("ENETRESET", .ENETRESET),
      ("ECONNABORTED", .ECONNABORTED),
      ("ECONNRESET", .ECONNRESET),
      ("ENOBUFS", .ENOBUFS),
      ("EISCONN", .EISCONN),
      ("ENOTCONN", .ENOTCONN),
      ("ESHUTDOWN", .ESHUTDOWN),
      ("ETOOMANYREFS", .ETOOMANYREFS),
      ("ETIMEDOUT", .ETIMEDOUT),
      ("ECONNREFUSED", .ECONNREFUSED),
      ("EHOSTDOWN", .EHOSTDOWN),
      ("EHOSTUNREACH", .EHOSTUNREACH),
      ("ELOOP", .ELOOP),
      ("EOVERFLOW", .EOVERFLOW)]
    match table.lookup c with
    | some e => pure e
    | none => throw s!"error: {c}"

def dKind (s : Sexp) : D file_kind := do
  match ← s.atomStr with
  | "S_IFBLK" => pure .S_IFBLK | "S_IFCHR" => pure .S_IFCHR | "S_IFIFO" => pure .S_IFIFO
  | "S_IFREG" => pure .S_IFREG | "S_IFDIR" => pure .S_IFDIR | "S_IFLNK" => pure .S_IFLNK
  | "S_IFSOCK" => pure .S_IFSOCK | k => throw s!"file kind: {k}"

def dStats (s : Sexp) : D ty_stats := do
  let f := s.field
  return { st_dev := ← (← f "st_dev").int, st_ino := ← dInode (← f "st_ino"),
           st_kind := ← dKind (← f "st_kind"), st_perm := ← dPerm (← f "st_perm"),
           st_nlink := ← (← f "st_nlink").int, st_uid := ← dUid (← f "st_uid"),
           st_gid := ← dGid (← f "st_gid"), st_rdev := ← (← f "st_rdev").int,
           st_size := ← (← f "st_size").int, st_atime := ← dFloat (← f "st_atime"),
           st_mtime := ← dFloat (← f "st_mtime"), st_ctime := ← dFloat (← f "st_ctime") }

def dRet (s : Sexp) : D ret_value := do
  match ← s.ctorName with
  | "RV_none" => pure .RV_none
  | "RV_num" => (.RV_num ·) <$> ((s.tagged "RV_num") >>= Sexp.nat)
  | "RV_bytes" => (.RV_bytes ·) <$> ((s.tagged "RV_bytes") >>= Sexp.bytes)
  | "RV_names" => do return .RV_names (← (← (← s.tagged "RV_names").items).mapM Sexp.bytes)
  | "RV_stats" => (.RV_stats ·) <$> ((s.tagged "RV_stats") >>= dStats)
  | "RV_file_perm" => (.RV_file_perm ·) <$> ((s.tagged "RV_file_perm") >>= dPerm)
  | c => throw s!"return value: {c}"

def dEov (s : Sexp) : D (error_or_value ret_value) := do
  match ← s.ctorName with
  | "Error" => (.Error ·) <$> ((s.tagged "Error") >>= dError)
  | "Value" => (.Value ·) <$> ((s.tagged "Value") >>= dRet)
  | c => throw s!"error or value: {c}"

def dLabel (s : Sexp) : D os_label := do
  match ← s.ctorName with
  | "OS_TAU" => pure .OS_TAU
  | "OS_CALL" => let (_, a) ← s.ctor 2; return .OS_CALL (← dPid a[0]!) (← dCmd a[1]!)
  | "OS_RETURN" => let (_, a) ← s.ctor 2; return .OS_RETURN (← dPid a[0]!) (← dEov a[1]!)
  | "OS_CREATE" => let (_, a) ← s.ctor 3; return .OS_CREATE (← dPid a[0]!) (← dUid a[1]!) (← dGid a[2]!)
  | "OS_DESTROY" => let (_, a) ← s.ctor 1; return .OS_DESTROY (← dPid a[0]!)
  | c => throw s!"label: {c}"

def dArch (s : Sexp) : D ty_arch := do
  match ← s.atomStr with
  | "linux" => pure .ARCH_LINUX | "posix" => pure .ARCH_POSIX
  | "mac_os_x" => pure .ARCH_MAC_OS_X | "freebsd" => pure .ARCH_FREEBSD
  | a => throw s!"arch: {a}"

def specialName : monad_special_state → String
  | .Impossible => "Impossible" | .Implementation_defined => "Implementation_defined"
  | .Unspecified => "Unspecified" | .Undefined => "Undefined" | .FIXME => "FIXME"

/-! ## Replay -/

/- Printing states, to tell equal states apart: the port keeps duplicate outcomes that SibylFS
removes by physical equality (`fsm_parallel_composition_drop`, see `Sibyl/Monad.lean`), so the
number of distinct states is compared, not the length of the list. -/
instance {κ ν} [Repr κ] [Repr ν] : Repr (Fmap κ ν) := ⟨fun m n => reprPrec m.bindings n⟩
deriving instance Repr for dh_dir, dh_file, dir_heap_state_fs, dir_heap_state_config,
  dir_heap_state, per_process_state

/-- The state as SibylFS's printer shows it, which is what `agree` counts: without the
environment (functions), and without the fields the specification marks `sexp_opaque`
(`pps_fd_table`, `pps_dh_table`, `oss_group_table`, `fids_oflags`). States that differ only there
are told apart later, by the results of the calls that read them. -/
def stateKey (s : dh_os_state) : String :=
  let pids := s.oss_pid_table.bindings.map fun (p, pps) =>
    (p, { pps with pps_fd_table := fmap_empty (), pps_dh_table := fmap_empty () })
  let fids := s.oss_fid_table.bindings.map fun (f, st) => (f, { st with fids_oflags := [] })
  (repr (pids, fids, s.oss_fs_state)).pretty 100000

def distinctCount (l : List dh_os_state) : Nat :=
  (l.foldl (fun (m : Std.HashSet String) s => m.insert (stateKey s)) {}).size

def sameSet {α} [BEq α] (a b : List α) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def dedup {α} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def showEovs (l : List (error_or_value ret_value)) : String :=
  "[" ++ ", ".intercalate (l.map fun e => (repr e).pretty 200) ++ "]"

/-- normal states and the names of the special states (sorted) -/
def split (l : List dh_os_state_or_special) : List dh_os_state × List String :=
  (l.filterMap fun | .OS_normal s => some s | _ => none,
   ((l.filterMap fun | .OS_special k _ => some (specialName k) | _ => none).toArray.qsort (· < ·)).toList)

def compareStates (line : String) (step : Sexp) (next : List dh_os_state_or_special) :
    Except String (List dh_os_state) := do
  let (normal, special) := split next
  let n ← (← step.field "distinct").nat
  let sp ← ((← (← step.field "special").items).mapM Sexp.ctorName)
  let sp := (sp.toArray.qsort (· < ·)).toList
  let mine := distinctCount normal
  if mine != n then
    throw s!"line {line}: {mine} distinct states in the port, {n} in SibylFS"
  if special != sp then
    throw s!"line {line}: special states {special} in the port, {sp} in SibylFS"
  return normal

/-- Replay one trace; `none` if the port agrees on every step, else the first difference. -/
def replay (t : Sexp) : Except String Nat := do
  let arch ← dArch (← t.field "arch")
  let root ← (← t.field "root").atomStr
  let mut ss : List dh_os_state := [dh_init_state arch (root != "true")]
  let mut n := 0
  for step in ← (← t.field "steps").items do
    let line ← (← step.field "line").nat
    n := n + 1
    match step.field? "label" with
    | some l =>
      let lbl ← dLabel l
      let kind := match lbl with
        | .OS_CALL .. => "call" | .OS_TAU => "tau" | .OS_RETURN .. => "return label"
        | .OS_CREATE .. => "create" | .OS_DESTROY .. => "destroy"
      ss ← compareStates s!"{line} ({kind})" step (ss.flatMap (dh_trans · lbl))
    | none =>
      let pid ← dPid (← step.field "return")
      let allowed ← (← (← step.field "allowed").items).mapM dEov
      let cont ← (← (← step.field "continue").items).mapM dEov
      let mine := dedup (ss.flatMap (dh_allowed_results_for_pid pid))
      if !sameSet mine allowed then
        throw s!"line {line}: the port allows {showEovs mine}, SibylFS allows {showEovs allowed}"
      ss ← compareStates s!"{line} (return)" step (cont.flatMap fun eov => ss.flatMap (dh_trans · (.OS_RETURN pid eov)))
  return n

partial def skipBlanks (bs : ByteArray) (j : Nat) : Nat :=
  if j < bs.size && isBlank bs[j]! then skipBlanks bs (j+1) else j

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readBinToEnd
  let mut i := 0
  let mut agree := 0
  let mut differ := 0
  let mut errors := 0
  let mut steps := 0
  while true do
    i := skipBlanks input i
    if i ≥ input.size then break
    match parseSexp input i with
    | .error e => IO.eprintln s!"parse error at byte {i}: {e}"; return 2
    | .ok (t, j) =>
      i := j
      let file := (t.field "file" >>= Sexp.atomStr).toOption.getD "?"
      if let some e := t.field? "error" then
        IO.println s!"{file}: SibylFS failed: {(e.atomStr).toOption.getD "?"}"
        errors := errors + 1
        continue
      match replay t with
      | .ok k => agree := agree + 1; steps := steps + k
      | .error e => IO.println s!"{file}: DIFFERS: {e}"; differ := differ + 1
  IO.println s!"{agree} traces agree ({steps} steps), {differ} differ, {errors} not run by SibylFS"
  return if differ = 0 then 0 else 1
