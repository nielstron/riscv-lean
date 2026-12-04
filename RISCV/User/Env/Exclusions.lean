import RISCV.User.Env.Basic

/-!
# Exclusions: where the SibylFS model and Linux disagree

The SibylFS translation is never patched. Where it allows something Linux does not do, or misses
something Linux does, the situation is *excluded*: the system-call layer checks the predicates
here **before** running the model, and a match ends the run as `unsupported`. Each entry describes
the deviation, the evidence, and why the predicate covers it. Predicates are kept narrow, so the
rest of the call stays modeled.

## E1. Renamed directories keep their old parent

* **SibylFS:** `dhops_mv` (`t_dir_heap.lem_cppo`) moves the directory entry but never updates the
  moved directory's `dhd_parent`; only `dhops_mkdir` sets it. Everything that reads parent pointers
  then sees the old parent: resolving `..`, the real path stored in every resolved name (used by
  `rename`'s subdirectory check and the permission checks), and the `rmdir`/`rename` core, which
  unlink the directory from the parent it records.
* **Linux:** `rename(2)` makes the new parent the directory's parent (POSIX `rename`).
* **Evidence:** `mkdir a; mkdir b; mkdir a/d; rename a/d b/d; mkdir b/d/../x` creates `a/x` in
  the model; on Linux 6.12 it creates `b/x` (test `stale`, `envdiff`).
* **Predicate:** a directory is *stale* if its recorded parent `(p, n)` does not have it as entry
  `n`. A directory is *tainted* if it or an ancestor along the recorded parent chain is stale.
  Excluded: resolving `..` out of a stale directory (checked during the path walk in
  `Confine.lean`), and `rmdir`/`rename` whose arguments name a tainted directory or an entry of one.
  Programs that rename directories but never use `..`, `rmdir` or `rename` below the moved
  directory stay modeled.

## E2. `open` with both `O_CREAT` and `O_DIRECTORY`

* **SibylFS:** on Linux, `fsop_open` creates a regular file when the path does not exist (the
  behaviour of the kernels SibylFS was validated against; it only special-cases macOS and FreeBSD).
* **Linux:** since 6.4, `build_open_flags` (`fs/open.c`) rejects the combination with `EINVAL`
  before resolving the path.
* **Evidence:** `open("x", O_CREAT|O_DIRECTORY|O_RDONLY, 0644)` returns a descriptor and creates
  `x` in the model, `EINVAL` on Linux 6.12 (test `c-edge`).
* **Predicate:** an `openat` whose flags contain both bits.

## E3. `rmdir` and `rename` of a path ending in `.` or `..`

* **SibylFS:** `fsop_rmdir_checks` and the `rename` checks have no rule for a final `.` or `..`
  component: such a path resolves to the directory it names, so `rmdir("d/.")` removes `d` and
  `rename("d/.", "x")` moves it. SibylFS's test suite contains no such call.
* **Linux / POSIX:** "If the path argument refers to a path whose final component is either dot
  or dot-dot, rmdir() shall fail" (POSIX `rmdir`, likewise `rename`); Linux returns `EINVAL` for
  `.` and `ENOTEMPTY` (rmdir) or `EBUSY` (rename) for `..`.
* **Evidence:** `rmdir(".")` gives `EEXIST`, `ENOTEMPTY` or `EBUSY` in the model and `EINVAL` on
  Linux 6.12; `rmdir("d/.")` succeeds in the model and gives `EINVAL` on Linux (test `c-edge`);
  the model's outcome sets were enumerated directly.
* **Predicate:** `rmdir`, or `rename` with either argument, whose last non-empty component is `.`
  or `..` (trailing slashes ignored).
-/

namespace RV64.User.Env

open Sibyl

def dhRoot : dh_dir_ref := dh_get_root ()

/-- E1: the recorded parent of `d` does not contain `d` under the recorded name. -/
def staleDir (s : dir_heap_state) (d : dh_dir_ref) : Bool :=
  match dhops_get_parent s d with
  | none => d != dhRoot
  | some (p, n) => dh_resolve s p n != some (.Dir_ref_entry d)

/-- E1: `d` or an ancestor along the recorded parent chain is stale. -/
def taintedDir (s : dir_heap_state) : Nat → dh_dir_ref → Bool
  | 0, _ => true
  | fuel + 1, d =>
    staleDir s d ||
      match dhops_get_parent s d with
      | none => false
      | some (p, _) => taintedDir s fuel p

/-- E1, for one resolved argument of `rmdir`/`rename`. -/
def resNameTainted (s : dir_heap_state) : res_name dh_dir_ref dh_file_ref → Bool
  | .RN_dir d _ => taintedDir s resolve_fuel d
  | .RN_file d _ _ _ => taintedDir s resolve_fuel d
  | .RN_none d _ _ => taintedDir s resolve_fuel d
  | .RN_error .. => false

/-- E3: the last non-empty component of `p` is `.` or `..`. -/
def finalDot (p : ByteSeq) : Bool :=
  match ((p.splitOn 47).filter (· != [])).getLast? with
  | some [46] | some [46, 46] => true
  | _ => false

end RV64.User.Env
