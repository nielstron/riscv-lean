import RISCV.User.Env.Lemmas
import RISCV.User.Env.Steps

/-!
# The choice stream resolves exactly the port's nondeterminism

* `mem_sibylOutcomes`: the outcomes `sibyl` chooses from are exactly the SibylFS steps of a call:
  the call, the internal step and an allowed return (a special outcome is `none`).
* `pick_sound` / `pick_complete`: `pick` returns an element of its menu, and every element is
  returned for some value of the choice it reads.
* `sibyl_sound` / `sibyl_complete`: a resolved SibylFS call is a step the port allows, and every
  step the port allows is taken for some value of the choice it reads. With `mem_sibylOutcomes`,
  the executable model is the port's relation, resolved by the choice stream.
* `outcomes_choice_independent`: if every choice stream gives the same observation `o`, `o` is the
  only outcome; `obligation_of_choice_independent` discharges the obligation when both programs
  have a single observation, the same.
-/

namespace RV64.User.Env

open RV64.User SysM Sibyl

/-! ## The port's steps -/

theorem mem_sibylOutcomes {s : dh_os_state} {cmd : ty_os_command}
    {ev : error_or_value ret_value} {s3 : dh_os_state} :
    some (ev, s3) ∈ sibylOutcomes s cmd ↔
      ∃ s1 s2, .OS_normal s1 ∈ dh_trans s (.OS_CALL pid1 cmd) ∧
        .OS_normal s2 ∈ dh_trans s1 .OS_TAU ∧
        ev ∈ dh_allowed_results_for_pid pid1 s2 ∧
        .OS_normal s3 ∈ dh_trans s2 (.OS_RETURN pid1 ev) := by
  unfold sibylOutcomes
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨s1, ⟨r1, h1, e1⟩, r2, h2, h3⟩
    split at e1 <;> simp only [Option.some.injEq, reduceCtorEq] at e1
    subst e1
    split at h3
    · simp at h3
    · rename_i s2
      simp only [List.mem_flatMap, List.mem_filterMap] at h3
      obtain ⟨ev', hev, r3, h4, e4⟩ := h3
      split at e4 <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at e4
      obtain ⟨rfl, rfl⟩ := e4
      exact ⟨_, s2, h1, h2, hev, h4⟩
  · rintro ⟨s1, s2, h1, h2, hev, h3⟩
    refine ⟨s1, ⟨_, h1, rfl⟩, _, h2, ?_⟩
    simp only [List.mem_flatMap, List.mem_filterMap]
    exact ⟨ev, hev, _, h3, rfl⟩

/-! ## `pick` -/

theorem pick_run {α : Type} {x : α} {xs : List α} {nr : Nat} {what : String} {c : Choices}
    {σ : Sys} :
    ∃ σ', pick (x :: xs) nr what c σ =
      (.ok (((x :: xs)[c.next σ.pos % (xs.length + 1)]?).getD x), σ') ∧ σ'.pos = σ.pos + 1 ∧
      σ'.w.os = σ.w.os := by
  unfold pick choice
  by_cases h : xs = [] <;>
    simp [h, bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, get,
      getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      pure, ReaderT.pure, ExceptT.pure, StateT.pure, Functor.map, StateT.map, read, readThe,
      MonadReaderOf.read, ReaderT.read, set, MonadStateOf.set, StateT.set, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet] <;>
    exact ⟨_, rfl, rfl, rfl⟩

theorem pick_sound {α : Type} {l : List α} {nr : Nat} {what : String} {c : Choices} {σ σ' : Sys}
    {a : α} (h : pick l nr what c σ = (.ok a, σ')) : a ∈ l := by
  match l with
  | [] =>
    simp only [pick, unsupported, finish, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, liftM,
      monadLift, MonadLift.monadLift, pure, StateT.pure] at h
    injection h with h1
    cases h1
  | x :: xs =>
    obtain ⟨σ'', e, _⟩ := pick_run (x := x) (xs := xs) (nr := nr) (what := what) (c := c) (σ := σ)
    rw [e] at h
    injection h with h1
    injection h1 with h1
    rw [← h1]
    have hk : c.next σ.pos % (xs.length + 1) < (x :: xs).length := by
      simp; exact Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk

theorem pick_complete {α : Type} {l : List α} {a : α} (ha : a ∈ l) (nr : Nat) (what : String)
    (σ : Sys) : ∃ k, ∀ c : Choices, c.next σ.pos = k →
      ∃ σ', pick l nr what c σ = (.ok a, σ') ∧ σ'.pos = σ.pos + 1 ∧ σ'.w.os = σ.w.os := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  match l, hk with
  | x :: xs, hk =>
    refine ⟨k, fun c hc => ?_⟩
    obtain ⟨σ', e, hp, ho⟩ := pick_run (x := x) (xs := xs) (nr := nr) (what := what) (c := c) (σ := σ)
    refine ⟨σ', ?_, hp, ho⟩
    rw [e, hc, Nat.mod_eq_of_lt (by simpa using hk), List.getElem?_eq_getElem hk, Option.getD_some]

/-! ## SibylFS calls -/

theorem sibyl_run {nr : Nat} {cmd : ty_os_command} {c : Choices} {σ : Sys} :
    sibyl nr cmd c σ =
      match pick (sibylOutcomes σ.w.os cmd) nr "SibylFS" c σ with
      | (.ok none, σ1) => unsupported nr "SibylFS special outcome" c σ1
      | (.ok (some (ev, os)), σ1) => (.ok ev, { σ1 with w := { σ1.w with os } })
      | (.error e, σ1) => (.error e, σ1) := by
  sysm_unfold [sibyl, world, modifyWorld, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet]
  rcases pick (sibylOutcomes σ.w.os cmd) nr "SibylFS" c σ with ⟨r, σ1⟩
  rcases r with e | (_ | ⟨ev, os⟩) <;> rfl

/-- A resolved SibylFS call is a step the port allows (`mem_sibylOutcomes`). -/
theorem sibyl_sound {nr : Nat} {cmd : ty_os_command} {c : Choices} {σ σ' : Sys}
    {ev : error_or_value ret_value} (h : sibyl nr cmd c σ = (.ok ev, σ')) :
    some (ev, σ'.w.os) ∈ sibylOutcomes σ.w.os cmd := by
  rw [sibyl_run] at h
  rcases hp : pick (sibylOutcomes σ.w.os cmd) nr "SibylFS" c σ with ⟨r, σ1⟩
  rw [hp] at h
  rcases r with e | (_ | ⟨ev', os⟩)
  · cases h
  · simp only [unsupported, finish, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, liftM,
      monadLift, MonadLift.monadLift, pure, StateT.pure] at h
    injection h with h1; cases h1
  · injection h with h1 h2; injection h1 with h1; subst h1; subst h2
    exact pick_sound hp

/-- Every step the port allows is taken for some value of the choice the call reads. -/
theorem sibyl_complete {nr : Nat} {cmd : ty_os_command} {σ : Sys} {ev : error_or_value ret_value}
    {os : dh_os_state} (h : some (ev, os) ∈ sibylOutcomes σ.w.os cmd) :
    ∃ k, ∀ c : Choices, c.next σ.pos = k →
      ∃ σ', sibyl nr cmd c σ = (.ok ev, σ') ∧ σ'.w.os = os ∧ σ'.pos = σ.pos + 1 := by
  obtain ⟨k, hk⟩ := pick_complete h nr "SibylFS" σ
  refine ⟨k, fun c hc => ?_⟩
  obtain ⟨σ1, e, hp, _⟩ := hk c hc
  refine ⟨{ σ1 with w := { σ1.w with os } }, ?_, rfl, hp⟩
  rw [sibyl_run, e]

/-! ## Whole runs -/

/-- If every choice stream gives the observation `o`, `o` is the only outcome. -/
theorem outcomes_choice_independent {P : Image} {wi : WorldInput} {o : Observation}
    (h : ∀ c, ∃ n, Observe (runImage P wi c n) = some o) (o' : Observation) :
    Outcome P wi o' ↔ o' = o := by
  constructor
  · rintro ⟨c, n, h'⟩
    obtain ⟨m, hm⟩ := h c
    exact observe_unique h' hm
  · rintro rfl
    obtain ⟨n, hn⟩ := h ⟨fun _ => 0⟩
    exact ⟨_, n, hn⟩

/-- The usual way to discharge the obligation: on each valid input where `B` always terminates,
name an observation of `B` that `B'` produces with every choice stream. -/
theorem obligation_of_fixed {B B' : Image}
    (h : ∀ wi, wi.Valid → AlwaysTerminates B wi →
      ∃ o, Outcome B wi o ∧ ∀ c, ∃ n, Observe (runImage B' wi c n) = some o) :
    Obligation B B' := by
  intro wi hv ht
  obtain ⟨o, hB, hB'⟩ := h wi hv ht
  refine ⟨fun c => ?_, fun o' ho' => ?_⟩
  · obtain ⟨n, hn⟩ := hB' c
    exact ⟨n, o, hn⟩
  · rw [(outcomes_choice_independent hB' o').mp ho']
    exact hB

end RV64.User.Env
