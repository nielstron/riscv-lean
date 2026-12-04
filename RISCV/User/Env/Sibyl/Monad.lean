import RISCV.User.Env.Sibyl.Resolve

/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc,
`fs_spec/src/t_fs_spec.lem_cppo`, module `The_monad` (lines 2377-2629).
ISC license; see `Prelude.lean` for the notice.
-/

/-!
# The nondeterminism monad (`The_monad`)

`fsmonad ι α` maps a state to the finite set (a list, see `Prelude.lean`) of possible outcomes:
normal states with a value, error states, and special states (where the specification gives up).

Lean's `>>=` is bound to `fsm_bind` through a `Bind` instance, so translated code can keep Lem's
`m >>= fun x => ...` shape.

**Translation note (`finset_cleanup`).** `fsm_parallel_composition_drop` removes duplicate outcomes
with `monad_state_shallow_eq`, which compares file-system states by OCaml *physical* equality
(`==`). Lean has no physical equality. As sets, the cleanup is the identity (Lem lemma
`finset_cleanup_save`), so we omit it. Duplicate outcomes can then appear in the list; this changes
neither membership nor any verdict, only how many list positions name the same outcome.
-/

namespace RV64.User.Env.Sibyl

/-! ## Monad type with bind and return -/

-- SibylFS t_fs_spec.lem_cppo:2391
structure fsmonad (ι α : Type) where
  Fsmonad ::
  dest_fsmonad : ι → Finset (monad_state ι α)

section
variable {ι α β : Type}

-- SibylFS t_fs_spec.lem_cppo:2398
def fsm_return (x : α) : fsmonad ι α := ⟨fun s => finset_singleton (.Normal_state s x)⟩

-- SibylFS t_fs_spec.lem_cppo:2402
def run_fsmonad (m : fsmonad ι α) (s : ι) : Finset (monad_state ι α) := m.dest_fsmonad s

-- SibylFS t_fs_spec.lem_cppo:2408
def fsm_bind_process_single_state (f : α → fsmonad ι β) : monad_state ι α → Finset (monad_state ι β)
  | .Error_state s e => finset_singleton (.Error_state s e)  -- stop once error is reached
  | .Special_state ss m => finset_singleton (.Special_state ss m)  -- stop once special state is reached
  | .Normal_state s x => run_fsmonad (f x) s

-- SibylFS t_fs_spec.lem_cppo:2418
def fsm_bind (u : fsmonad ι α) (f : α → fsmonad ι β) : fsmonad ι β :=
  ⟨fun s0 =>
    let result_states := run_fsmonad u s0
    finset_bigunion_image (fsm_bind_process_single_state f) result_states⟩

instance : Bind (fsmonad ι) := ⟨fsm_bind⟩
instance : Pure (fsmonad ι) := ⟨fsm_return⟩

/-! ## Basic monad operations -/

-- SibylFS t_fs_spec.lem_cppo:2436
def fsm_normal (f : ι → ι × α) : fsmonad ι α :=
  ⟨fun s => let (s', x) := f s; finset_singleton (.Normal_state s' x)⟩

-- SibylFS t_fs_spec.lem_cppo:2439
def fsm_raise (e : error) : fsmonad ι α := ⟨fun s => finset_singleton (.Error_state s e)⟩

-- SibylFS t_fs_spec.lem_cppo:2442
def fsm_special (spec_s : monad_special_state) (m : String) : fsmonad ι α :=
  ⟨fun _ => finset_singleton (.Special_state spec_s m)⟩

/-! ## Useful operations derived from basic ones -/

-- SibylFS t_fs_spec.lem_cppo:2451
def fsm_get_state : fsmonad ι ι := fsm_normal (fun s => (s, s))

-- SibylFS t_fs_spec.lem_cppo:2456
def fsm_put_state (s : ι) : fsmonad ι ret_value := fsm_normal (fun _ => (s, .RV_none))

-- SibylFS t_fs_spec.lem_cppo:2459
def fsm_put_state_return (s : ι) (x : α) : fsmonad ι α := fsm_normal (fun _ => (s, x))

-- SibylFS t_fs_spec.lem_cppo:2464
def fsm_do_nothing : fsmonad ι ret_value := fsm_normal (fun s => (s, dummy_return_value))

/-! ## Multiple successful return states -/

-- SibylFS t_fs_spec.lem_cppo:2476
def fsm_normals (f : ι × β → ι × α) (l : List β) : fsmonad ι α :=
  ⟨fun s => finset_from_list (l.map (fun x => let (s', y) := f (s, x); .Normal_state s' y))⟩

-- SibylFS t_fs_spec.lem_cppo:2479
def fsm_returns (xs : List α) : fsmonad ι α := fsm_normals id xs

/-- [fsm_choose_nat n] chooses nondeterministically a number between [0] (including) and [n]
(including) -/
-- SibylFS t_fs_spec.lem_cppo:2484
def fsm_choose_nat (n : Nat) : fsmonad ι Nat := fsm_returns (List.range (n + 1))

/-! ## Raising multiple errors and specials -/

-- SibylFS t_fs_spec.lem_cppo:2492
inductive error_or_special
  | EOS_error (e : error)
  | EOS_special (ss : monad_special_state) (m : String)

-- SibylFS t_fs_spec.lem_cppo:2497
def error_or_special_to_state (s : ι) : error_or_special → monad_state ι α
  | .EOS_error e => .Error_state s e
  | .EOS_special ss m => .Special_state ss m

-- SibylFS t_fs_spec.lem_cppo:2506
def fsm_raises_specials (eoss : List error_or_special) : fsmonad ι α :=
  ⟨fun s => finset_from_list (eoss.map (error_or_special_to_state s))⟩

-- SibylFS t_fs_spec.lem_cppo:2510
def fsm_raises (es : List error) : fsmonad ι α := fsm_raises_specials (es.map .EOS_error)

-- SibylFS t_fs_spec.lem_cppo:2513
def fsm_specials (sms : List (monad_special_state × String)) : fsmonad ι α :=
  fsm_raises_specials (sms.map (fun (ss, m) => .EOS_special ss m))

-- SibylFS t_fs_spec.lem_cppo:2519
def fsm_cond_raises_specials (ceoss : List (error_or_special × Bool)) : fsmonad ι ret_value :=
  let eoss := (ceoss.filter (·.2)).map (·.1)
  if eoss.isEmpty then fsm_do_nothing else fsm_raises_specials eoss

-- SibylFS t_fs_spec.lem_cppo:2527
def fsm_cond_raises (bes : List (error × Bool)) : fsmonad ι ret_value :=
  fsm_cond_raises_specials (bes.map (fun (e, b) => (.EOS_error e, b)))

-- SibylFS t_fs_spec.lem_cppo:2530
def fsm_cond_raise (e : error) (b : Bool) : fsmonad ι ret_value := fsm_cond_raises [(e, b)]

-- SibylFS t_fs_spec.lem_cppo:2533
def fsm_cond_specials (bsms : List ((monad_special_state × String) × Bool)) : fsmonad ι ret_value :=
  fsm_cond_raises_specials (bsms.map (fun ((ss, m), b) => (.EOS_special ss m, b)))

-- SibylFS t_fs_spec.lem_cppo:2536
def fsm_cond_special (ss : monad_special_state) (m : String) (b : Bool) : fsmonad ι ret_value :=
  fsm_cond_specials [((ss, m), b)]

/-! ## Non-deterministic choice -/

-- SibylFS t_fs_spec.lem_cppo:2544
def fsm_empty : fsmonad ι α := ⟨fun _ => finset_empty ()⟩

-- SibylFS t_fs_spec.lem_cppo:2547
def fsm_choice (m1 m2 : fsmonad ι α) : fsmonad ι α :=
  ⟨fun s => finset_union (run_fsmonad m1 s) (run_fsmonad m2 s)⟩

/-! ## Parallel composition -/

/-- runs two monads in both orders and returns all possible results -/
-- SibylFS t_fs_spec.lem_cppo:2564
def fsm_parallel_composition (m1 : fsmonad ι α) (m2 : fsmonad ι β) : fsmonad ι (α × β) :=
  fsm_choice
    (m1 >>= fun x1 => m2 >>= fun x2 => fsm_return (x1, x2))
    (m2 >>= fun x2 => m1 >>= fun x1 => fsm_return (x1, x2))

/-- collects the errors from both monads; adds a normal state iff both monads might return a
normal state. (`finset_cleanup` omitted, see the module doc.) -/
-- SibylFS t_fs_spec.lem_cppo:2595
def fsm_parallel_composition_drop (m1 m2 : fsmonad ι ret_value) : fsmonad ι ret_value :=
  ⟨fun s =>
    let (st_s1_n, st_s1) := finset_partition is_Normal_state (run_fsmonad m1 s)
    let (st_s2_n, st_s2) := finset_partition is_Normal_state (run_fsmonad m2 s)
    let res := finset_union st_s1 st_s2
    let res' := res
    if finset_is_empty st_s1_n || finset_is_empty st_s2_n then res'
    else finset_insert (.Normal_state s dummy_return_value) res'⟩

/-- enforce that a monad does not change the state -/
-- SibylFS t_fs_spec.lem_cppo:2609
def fsm_preserve_state (m : fsmonad ι α) : fsmonad ι α :=
  fsm_get_state >>= fun s0 => m >>= fun r => fsm_normal (fun _ => (s0, r))

end

/-- Lem `<|||>`; Lean already uses `|||` for bitwise or, so the two operators are spelled `<∥>` and
`∥` here. Both are right-associative and bind weaker than `>>=`, like OCaml/Lem operators that
start with `|`. -/
-- SibylFS t_fs_spec.lem_cppo:2622
infixr:40 " <∥> " => fsm_parallel_composition
/-- Lem `|||` -/
-- SibylFS t_fs_spec.lem_cppo:2625
infixr:40 " ∥ " => fsm_parallel_composition_drop

end RV64.User.Env.Sibyl
