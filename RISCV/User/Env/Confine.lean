import RISCV.User.Env.Exclusions

/-!
# Confinement: the program's world is the tree under its root

The program starts in the root of its tree (the model's `/`). A path that would leave this tree on
Linux names something the model does not contain, so the call is unsupported:

* an absolute path (it names the real `/`, not the program's root);
* a walk that takes `..` at the root (in the model `/..` is `/`; on Linux it leaves the tree);
* a symbolic link with an absolute target, when the walk follows it.

`escape` replays the walk of SibylFS's path resolution (`Resolve.lean`) on the current state and
reports such a step. It follows every symbolic link that resolution may follow (all but the last
component, the last one when the command follows it or a trailing slash is present), so it errs
only on the side of reporting. It also reports the E1 exclusion (`..` out of a stale directory).
-/

namespace RV64.User.Env

open Sibyl

def slash : UInt8 := 47

/-- split a relative path at `/` (empty components stand for repeated or trailing slashes) -/
def splitPath (p : ByteSeq) : List name :=
  p.splitOn slash

def dot : name := lstr "."
def dotdot : name := lstr ".."

/-- `some reason` if the walk of `ns` from `cur` leaves the tree or hits an exclusion. -/
def escapeWalk (s : dir_heap_state) (followLast : Bool) : Nat → dh_dir_ref → List name → Option String
  -- more symbolic links than SibylFS follows: it stops at its limit with ELOOP, and every step it
  -- takes before has been checked here
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, cur, n :: rest =>
    if n = [] || n = dot then escapeWalk s followLast (fuel + 1) cur rest
    else if n = dotdot then
      if cur = dhRoot then some "path leaves the root with .."
      else if staleDir s cur then some "E1: .. out of a renamed directory"
      else match dhops_get_parent s cur with
        | none => some "disconnected directory"
        | some (p, _) => escapeWalk s followLast (fuel + 1) p rest
    else match dh_resolve s cur n with
      | none => none
      | some (.Dir_ref_entry d) => escapeWalk s followLast (fuel + 1) d rest
      | some (.File_ref_entry f) =>
        if (dhops_stat_file s f).st_kind = .S_IFLNK && (rest != [] || followLast) then
          let tgt := dhops_readlink s f
          if tgt.head? = some slash then some "absolute symbolic link target"
          else escapeWalk s followLast fuel cur (splitPath tgt ++ rest)
        else none

/-- SibylFS's limit on symbolic links followed during one resolution is 40 (`SC_SYMLOOP_MAX`);
the walk allows more, so it never stops before the model does, and a resolution that SibylFS ends
with `ELOOP` is checked over every step SibylFS takes. -/
def escapeFuel : Nat := 64

/-- `some reason` if `path`, issued by process 1 for `cmd`, leaves the program's tree. -/
def escape (os : dh_os_state) (cmd : ty_os_command) (path : ByteSeq) : Option String :=
  if path.head? = some slash then some "absolute path"
  else
    let s := os.oss_fs_state
    let cwd := (lookup_per_process_state os pid1).pps_cwd
    escapeWalk s (follow_last_symlink os.oss_env cmd) escapeFuel cwd (splitPath path)
where pid1 : ty_pid := .Pid 1

end RV64.User.Env
