import RISCV.User.Env.Sibyl.DirHeap

/-!
Smoke test for the SibylFS translation (`RISCV/User/Env/Sibyl`): runs a short syscall script
through `dh_trans` for process 1 (OS_CALL, OS_TAU, OS_RETURN) and checks the set of allowed
results of each call. Following SibylFS's checker, each step continues from the outcome whose
return value matches the expected one.

Usage: `lake exe sibylsmoke`
-/

open RV64.User.Env.Sibyl

def pid1 : ty_pid := .Pid 1
def cs (s : String) : cstring := .CS_Some (lstr s)

/-- All (return value, next state) pairs of one syscall; special outcomes as `none`. -/
def step (s : dh_os_state) (cmd : ty_os_command) :
    List (Option (error_or_value ret_value) × Option dh_os_state) :=
  let blocked := (dh_trans s (.OS_CALL pid1 cmd)).filterMap fun
    | .OS_normal s => some s | _ => none
  blocked.flatMap fun s1 =>
    (dh_trans s1 .OS_TAU).flatMap fun
      | .OS_special .. => [(none, none)]
      | .OS_normal s2 =>
        (dh_allowed_results_for_pid pid1 s2).flatMap fun ev =>
          (dh_trans s2 (.OS_RETURN pid1 ev)).filterMap fun
            | .OS_normal s3 => some (some ev, some s3)
            | _ => none

def ok (v : ret_value) : error_or_value ret_value := .Value v
def err (e : error) : error_or_value ret_value := .Error e
def bytes (s : String) : error_or_value ret_value := ok (.RV_bytes (lstr s))

/-- A script line: the command, every result the spec must allow (as a set), and the result to
continue with. -/
structure Line where
  cmd : ty_os_command
  allowed : List (error_or_value ret_value)
  next : error_or_value ret_value

def L (cmd : ty_os_command) (allowed : List (error_or_value ret_value))
    (next : error_or_value ret_value := allowed.headD (.Error .EINVAL)) : Line :=
  ⟨cmd, allowed, next⟩

def O_CREAT_RDWR : int_open_flags := 0o102

def script : List Line := [
  L (.OS_MKDIR (cs "/d") (.File_perm 0o755)) [ok .RV_none],
  L (.OS_MKDIR (cs "/d") (.File_perm 0o755)) [err .EEXIST],
  L (.OS_OPEN (cs "/d/f") O_CREAT_RDWR (some (.File_perm 0o644))) [ok (.RV_num 3)],
  L (.OS_EXTENDED_CMD (.OS_DET_WRITE (.FD 3) (lstr "hello") 5)) [ok (.RV_num 5)],
  L (.OS_LSEEK (.FD 3) 0 0) [ok (.RV_num 0)],
  -- plain read may return any prefix (interrupts, FIFOs)
  L (.OS_READ (.FD 3) 5) [bytes "", bytes "h", bytes "he", bytes "hel", bytes "hell", bytes "hello"]
    (bytes "hello"),
  L (.OS_READ (.FD 3) 5) [bytes ""],
  L (.OS_CLOSE (.FD 3)) [ok .RV_none],
  L (.OS_CLOSE (.FD 3)) [err .EBADF],
  L (.OS_RENAME (cs "/d/f") (cs "/g")) [ok .RV_none],
  L (.OS_UNLINK (cs "/d/f")) [err .ENOENT],
  L (.OS_RMDIR (cs "/d")) [ok .RV_none],
  L (.OS_RMDIR (cs "/")) [err .ENOTEMPTY, err .EEXIST, err .EBUSY],
  L (.OS_SYMLINK (cs "g") (cs "/s")) [ok .RV_none],
  L (.OS_READLINK (cs "/s")) [bytes "g"],
  L (.OS_READLINK (cs "/g")) [err .EINVAL],
  L (.OS_TRUNCATE (cs "/s") 2) [ok .RV_none],  -- follows the symlink to /g
  L (.OS_OPEN (cs "/g") 0 none) [ok (.RV_num 3)],
  L (.OS_EXTENDED_CMD (.OS_DET_READ (.FD 3) 10)) [bytes "he"],
  L (.OS_OPENDIR (cs "/")) [ok (.RV_num 1)],
  L (.OS_READDIR (.DH 1)) [bytes ".", bytes "..", bytes "g", bytes "s"] (bytes "g")
]

def sameSet [BEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

def main : IO UInt32 := do
  let mut s := dh_init_state .ARCH_LINUX false
  let mut i := 0
  for l in script do
    i := i + 1
    let rs := step s l.cmd
    if rs.any (·.1.isNone) then
      IO.eprintln s!"line {i}: special outcome"
      return 1
    let got := rs.filterMap (·.1)
    if !sameSet got l.allowed then
      IO.eprintln s!"line {i}: allowed results {repr got}, expected {repr l.allowed}"
      return 1
    match rs.find? (·.1 == some l.next) with
    | some (_, some s') => s := s'
    | _ =>
      IO.eprintln s!"line {i}: no outcome {repr l.next}"
      return 1
  IO.println s!"sibylsmoke: {i} calls ok"
  return 0
