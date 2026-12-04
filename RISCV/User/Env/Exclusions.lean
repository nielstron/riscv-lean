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
* **Evidence:** reproduced on the model: `mkdir a; mkdir b; mkdir a/d; rename a/d b/d;
  mkdir b/d/../x` creates `a/x`, where Linux creates `b/x`. Confirmation on a current kernel is
  pending.
* **Predicate:** a directory is *stale* if its recorded parent `(p, n)` does not have it as entry
  `n`. A directory is *tainted* if it or an ancestor along the recorded parent chain is stale.
  Excluded: resolving `..` out of a stale directory (checked during the path walk in
  `Confine.lean`), and `rmdir`/`rename` whose arguments name a tainted directory or an entry of one.
  Programs that rename directories but never use `..`, `rmdir` or `rename` below the moved
  directory stay modeled.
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

end RV64.User.Env
