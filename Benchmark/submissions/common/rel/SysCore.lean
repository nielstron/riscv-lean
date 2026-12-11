import RelParity

/-!
# System calls see the same in both programs

A system call of `B` runs in `⟨s, w, pos, M⟩`; the corresponding call of `B'` runs in the same
state with the base memory of `B'` (`swapSys`). The calls agree — same result, and the state of
`B'` afterwards corresponds to that of `B` (`CommAt`) — because a call reads memory only through
`readBytes`, from readable regions, which avoid `d` while it is fresh (`Hidden`), and every other
access to the memory table (writes, `Mem.zero`) ignores its base.

`CommAt rs x` is this commutation for a computation `x` that keeps the regions `rs`; it is closed
under `bind`, `if`, `match` and `for` loops, so the commutation of a handler follows from that of
the primitives it is built of (tactic `comm`). `brk`, `mmap` and `munmap` change the regions
(`SysMap.lean`).
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env SysM

section
variable (Pt : Patch) (b' : BitVec 64 → BitVec 8)

/-- the system-call state of `B'` that corresponds to `σ` -/
def swapSys (σ : Sys) : Sys :=
  ⟨{ σ.m with mem := (swapMem b' σ.mem).read }, σ.w, σ.pos, swapMem b' σ.mem⟩

/-- what holds of the system-call states of `B` -/
structure SInv (σ : Sys) : Prop where
  ok : Pt.Ok
  mem : σ.m.mem = σ.mem.read
  pc : σ.m.pc.toNat % 2 = 0
  base : ∀ a, a ≠ Pt.at → b' a = σ.mem.base a
  inBase : ∃ lh ∈ σ.mem.baseRanges, lh.1 ≤ Pt.d ∧ Pt.d < lh.2
  bounded : ∀ lh ∈ σ.mem.baseRanges, lh.2 ≤ 2 ^ 64
  hidden : Hidden Pt σ.w σ.mem

/-- `x`, run from corresponding states of `B` and `B'` (`B`'s with regions `rs`), gives the same
result and corresponding states, and keeps the invariant and the regions -/
def CommAt {α : Type} (rs : List Region) (x : SysM α) : Prop :=
  ∀ c σ, SInv Pt b' σ → σ.w.regions = rs →
    x c (swapSys b' σ) = ((x c σ).1, swapSys b' (x c σ).2) ∧
      SInv Pt b' (x c σ).2 ∧ (x c σ).2.w.regions = rs

/-- the same, for a computation that may change the regions -/
def Comm {α : Type} (x : SysM α) : Prop :=
  ∀ c σ, SInv Pt b' σ →
    x c (swapSys b' σ) = ((x c σ).1, swapSys b' (x c σ).2) ∧ SInv Pt b' (x c σ).2

end

variable {Pt : Patch} {b' : BitVec 64 → BitVec 8}

@[simp] theorem swapSys_w (σ : Sys) : (swapSys b' σ).w = σ.w := rfl
@[simp] theorem swapSys_pos (σ : Sys) : (swapSys b' σ).pos = σ.pos := rfl
@[simp] theorem swapSys_mem (σ : Sys) : (swapSys b' σ).mem = swapMem b' σ.mem := rfl

theorem CommAt.comm {α : Type} {x : SysM α} (h : ∀ rs, CommAt Pt b' rs x) : Comm Pt b' x :=
  fun c σ hI => let ⟨e, i, _⟩ := h σ.w.regions c σ hI rfl; ⟨e, i⟩

/-! ## The monad -/

theorem bind_apply {α β : Type} (x : SysM α) (f : α → SysM β) (c : Choices) (σ : Sys) :
    (x >>= f) c σ = match x c σ with
      | (.ok a, σ') => f a c σ'
      | (.error e, σ') => (.error e, σ') := by
  rcases h : x c σ with ⟨r, σ'⟩
  cases r <;> simp only [bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont,
    ExceptT.mk, h] <;> rfl

theorem pure_apply {α : Type} (a : α) (c : Choices) (σ : Sys) : (pure a : SysM α) c σ = (.ok a, σ) := rfl

theorem get_apply (c : Choices) (σ : Sys) : (get : SysM Sys) c σ = (.ok σ, σ) := rfl

theorem finish_apply {α : Type} (f : Finish) (why : String) (c : Choices) (σ : Sys) :
    (finish f why : SysM α) c σ = (.error (f, why), σ) := rfl

theorem throw_apply {α : Type} (e : Finish × String) (c : Choices) (σ : Sys) :
    (throw e : SysM α) c σ = (.error e, σ) := rfl

theorem comm_pure {α : Type} {rs : List Region} (a : α) : CommAt Pt b' rs (pure a : SysM α) :=
  fun c σ hI hr => ⟨rfl, hI, hr⟩

theorem comm_throw {α : Type} {rs : List Region} (e : Finish × String) :
    CommAt Pt b' rs (throw e : SysM α) :=
  fun c σ hI hr => ⟨rfl, hI, hr⟩

theorem comm_finish {α : Type} {rs : List Region} (f : Finish) (why : String) :
    CommAt Pt b' rs (finish f why : SysM α) := comm_throw _

theorem comm_unsupported {α : Type} {rs : List Region} (nr : Nat) (why : String) :
    CommAt Pt b' rs (unsupported nr why : SysM α) := comm_throw _

theorem comm_bind {α β : Type} {rs : List Region} {x : SysM α} {f : α → SysM β}
    (hx : CommAt Pt b' rs x) (hf : ∀ a, CommAt Pt b' rs (f a)) : CommAt Pt b' rs (x >>= f) := by
  intro c σ hI hr
  obtain ⟨e1, i1, r1⟩ := hx c σ hI hr
  rw [bind_apply, bind_apply, e1]
  rcases h : x c σ with ⟨r, σ1⟩
  rw [h] at i1 r1
  cases r with
  | ok a => exact hf a c σ1 i1 r1
  | error e => exact ⟨rfl, i1, r1⟩

theorem comm_ite {α : Type} {rs : List Region} {p : Prop} [Decidable p] {x y : SysM α}
    (hx : CommAt Pt b' rs x) (hy : CommAt Pt b' rs y) : CommAt Pt b' rs (if p then x else y) := by
  split <;> assumption

theorem comm_map {α β : Type} {rs : List Region} {x : SysM α} (f : α → β)
    (hx : CommAt Pt b' rs x) : CommAt Pt b' rs (f <$> x) := by
  rw [← bind_pure_comp]; exact comm_bind hx fun a => comm_pure _

theorem comm_forIn_list {α β : Type} {rs : List Region} (l : List α) (init : β)
    (f : α → β → SysM (ForInStep β)) (hf : ∀ a b, CommAt Pt b' rs (f a b)) :
    CommAt Pt b' rs (forIn l init f) := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil]; exact comm_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine comm_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact comm_pure _
    | yield b => exact ih b

theorem comm_forIn_range {β : Type} {rs : List Region} (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → SysM (ForInStep β)) (hf : ∀ a b, CommAt Pt b' rs (f a b)) :
    CommAt Pt b' rs (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact comm_forIn_list _ _ _ hf

/-! ## Primitives -/

theorem comm_arg {rs : List Region} (i : Nat) : CommAt Pt b' rs (arg i) :=
  fun c σ hI hr => ⟨rfl, hI, hr⟩

theorem comm_world_bind {α : Type} {rs : List Region} {f : World → SysM α}
    (hf : ∀ w, w.regions = rs → CommAt Pt b' rs (f w)) : CommAt Pt b' rs (world >>= f) := by
  intro c σ hI hr
  exact hf σ.w hr c σ hI hr

theorem comm_world {rs : List Region} : CommAt Pt b' rs world :=
  fun c σ hI hr => ⟨rfl, hI, hr⟩

theorem comm_choice {rs : List Region} : CommAt Pt b' rs choice :=
  fun c σ hI hr => ⟨rfl, { hI with }, hr⟩

theorem comm_modifyWorld {rs : List Region} (f : World → World)
    (hf : ∀ w, (f w).regions = w.regions) : CommAt Pt b' rs (modifyWorld f) := by
  intro c σ hI hr
  refine ⟨rfl, { hI with hidden := ?_ }, ?_⟩
  · show Hidden Pt (f σ.w) σ.mem
    unfold Hidden Intact; rw [hf]; exact hI.hidden
  · show (f σ.w).regions = rs
    rw [hf]; exact hr

theorem comm_setWorld {rs : List Region} (w : World) (hw : w.regions = rs) :
    CommAt Pt b' rs (setWorld w) := by
  intro c σ hI hr
  refine ⟨rfl, { hI with hidden := ?_ }, hw⟩
  show Hidden Pt w σ.mem
  unfold Hidden Intact; rw [hw, ← hr]; exact hI.hidden

theorem SInv.withW {σ : Sys} (h : SInv Pt b' σ) (w : World) (hw : w.regions = σ.w.regions) :
    SInv Pt b' { σ with w } := by
  refine { h with hidden := ?_ }
  show Hidden Pt w σ.mem
  unfold Hidden Intact; rw [hw]; exact h.hidden

theorem comm_get_bind {α : Type} {rs : List Region} {f : Sys → SysM α}
    (hf : ∀ σ, CommAt Pt b' rs (f σ)) (hg : ∀ σ, f (swapSys b' σ) = f σ) :
    CommAt Pt b' rs (get >>= f) := by
  intro c σ hI hr
  have := hf σ c σ hI hr
  show f (swapSys b' σ) c (swapSys b' σ) = _ ∧ _
  rw [hg]; exact this

theorem comm_modify {rs : List Region} (f : Sys → Sys) (hc : ∀ σ, f (swapSys b' σ) = swapSys b' (f σ))
    (hi : ∀ σ, SInv Pt b' σ → SInv Pt b' (f σ)) (hreg : ∀ σ, (f σ).w.regions = σ.w.regions) :
    CommAt Pt b' rs (modify f) := by
  intro c σ hI hr
  refine ⟨?_, hi σ hI, (hreg σ).trans hr⟩
  show (Except.ok (), f (swapSys b' σ)) = (Except.ok (), swapSys b' (f σ))
  rw [hc]

theorem pc_add4 {x : BitVec 64} (h : x.toNat % 2 = 0) : (x + 4).toNat % 2 = 0 :=
  even_add h (by decide)

theorem comm_ret {rs : List Region} (v : Int) : CommAt Pt b' rs (ret v) := by
  intro c σ hI hr
  exact ⟨rfl, { hI with mem := hI.mem, pc := pc_add4 hI.pc }, hr⟩

/-- commutation lemmas of later files (extended with `macro_rules`) -/
syntax "comm_ext" : tactic
macro_rules | `(tactic| comm_ext) => `(tactic| fail "no commutation lemma")

/-- one step of the commutation proof of a computation built from the primitives -/
macro "comm_step" : tactic => `(tactic| first
  | comm_ext
  | with_reducible exact comm_pure _
  | with_reducible exact comm_throw _
  | with_reducible exact comm_finish _ _
  | with_reducible exact comm_unsupported _ _
  | with_reducible exact comm_arg _
  | with_reducible exact comm_world
  | with_reducible exact comm_choice
  | with_reducible exact comm_ret _
  | (with_reducible apply comm_modifyWorld; intro _; rfl)
  | (with_reducible apply comm_setWorld; assumption)
  | with_reducible refine comm_world_bind (fun _ _ => ?_)
  | with_reducible refine comm_get_bind (fun _ => ?_) (fun _ => rfl)
  | with_reducible refine comm_forIn_list _ _ _ (fun _ _ => ?_)
  | with_reducible refine comm_forIn_range _ _ _ (fun _ _ => ?_)
  | with_reducible refine comm_map _ ?_
  | with_reducible refine comm_bind ?_ (fun _ => ?_)
  | with_reducible refine comm_ite ?_ ?_
  | split
  | with_reducible exact comm_modify _ (fun _ => rfl) (fun _ hI => hI.withW _ rfl) (fun _ => rfl))

macro "comm" : tactic => `(tactic| repeat' (first | comm_step | (dsimp only; comm_step)))

theorem comm_pick {α : Type} {rs : List Region} (l : List α) (nr : Nat) (what : String) :
    CommAt Pt b' rs (pick l nr what) := by
  unfold pick; comm

macro_rules | `(tactic| comm_ext) => `(tactic| with_reducible exact comm_pick _ _ _)

theorem comm_checkAccess {rs : List Region} (perm : Region → Bool) (a n : Nat) :
    CommAt Pt b' rs (checkAccess perm a n) := by
  unfold checkAccess; comm

/-! ## The memory table -/

theorem ov_write (M : Mem) (a : Nat) (v : UInt8) (x : Nat) :
    (M.write a v).ov.get? x = if a % 2 ^ 64 = x then some v else M.ov.get? x := by
  unfold Mem.write
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  by_cases h : a % 2 ^ 64 = x
  · simp [h]
  · have : compare (a % 2 ^ 64) x ≠ .eq := fun e => h (Nat.compare_eq_eq.mp e)
    simp [this, h]

theorem swapMem_write (M : Mem) (a : Nat) (v : UInt8) :
    (swapMem b' M).write a v = swapMem b' (M.write a v) := rfl

section folds
variable {α : Type} (g : α → Nat × UInt8)

/-- writing a list of bytes -/
def wfold (L : List α) (M : Mem) : Mem := L.foldl (fun M p => M.write (g p).1 (g p).2) M

theorem wfold_swap (L : List α) (M : Mem) : wfold g L (swapMem b' M) = swapMem b' (wfold g L M) := by
  induction L generalizing M with
  | nil => rfl
  | cons p L ih => exact ih (M.write (g p).1 (g p).2)

theorem wfold_base (L : List α) (M : Mem) :
    (wfold g L M).base = M.base ∧ (wfold g L M).baseRanges = M.baseRanges := by
  induction L generalizing M with
  | nil => exact ⟨rfl, rfl⟩
  | cons p L ih => exact ih (M.write (g p).1 (g p).2)

theorem wfold_out (L : List α) (M : Mem) (x : Nat) (hx : ∀ p ∈ L, (g p).1 % 2 ^ 64 ≠ x) :
    (wfold g L M).ov.get? x = M.ov.get? x := by
  induction L generalizing M with
  | nil => rfl
  | cons p L ih =>
    show (wfold g L (M.write (g p).1 (g p).2)).ov.get? x = _
    rw [ih _ (fun q hq => hx q (List.mem_cons_of_mem _ hq)), ov_write,
      if_neg (hx p List.mem_cons_self)]

theorem wfold_grow (L : List α) (M : Mem) (x : Nat) (hx : M.ov.get? x ≠ none) :
    (wfold g L M).ov.get? x ≠ none := by
  induction L generalizing M with
  | nil => exact hx
  | cons p L ih =>
    apply ih
    rw [ov_write]; split
    · simp
    · exact hx

end folds

theorem read_of_ov {M M' : Mem} (hb : M'.base = M.base) {x : BitVec 64}
    (h : M'.ov.get? x.toNat = M.ov.get? x.toNat) : M'.read x = M.read x := by
  unfold Mem.read; rw [h, hb]

/-- the two base memories agree except at a fresh `d` -/
theorem read_swap {σ : Sys} (hI : SInv Pt b' σ) {x : BitVec 64} (h : Fresh Pt σ.mem → x ≠ Pt.at) :
    (swapMem b' σ.mem).read x = σ.mem.read x := by
  unfold Mem.read swapMem
  simp only
  split
  · rfl
  · rename_i hn
    by_cases hx : x = Pt.at
    · subst hx
      by_cases hf : Fresh Pt σ.mem
      · exact absurd rfl (h hf)
      · exfalso; apply hf
        unfold Fresh
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hI.ok.pg_hi; have := hI.ok.d_hi; omega)] at hn
    · exact hI.base x hx

theorem checkAccess_run (perm : Region → Bool) (a n : Nat) (c : Choices) (σ : Sys) :
    checkAccess perm a n c σ = if inRegions σ.w.regions perm a n then (.ok (), σ) else
      (.error (.wildAccess, s!"buffer [{a}, {a + n}) not mapped with the needed permission"), σ) := by
  unfold checkAccess
  cases h : inRegions σ.w.regions perm a n <;>
    simp only [bind_apply, world, get_apply, pure_apply, finish_apply, h] <;> rfl

theorem d_lt (hP : Pt.Ok) : Pt.d < 2 ^ 64 := by
  have := hP.pg_hi; have := hP.d_hi; omega

theorem ofNat_ne_at (hP : Pt.Ok) {x : Nat} (hx : x < 2 ^ 64) (h : x ≠ Pt.d) : BitVec.ofNat 64 x ≠ Pt.at := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (d_lt hP)] at this
  exact h this

/-- a byte of a readable or writable region is not `d` while it is fresh -/
theorem ne_d_of_covered {σ : Sys} (hI : SInv Pt b' σ) (hf : Fresh Pt σ.mem) {perm : Region → Bool}
    (hp : ∀ r : Region, perm r = true → r.r = true ∨ r.w = true) {x : Nat}
    (hx : Covered σ.w.regions perm x) : x ≠ Pt.d := by
  rintro rfl
  obtain ⟨r, hr, hpr, h1, h2⟩ := hx
  have := (hI.hidden hf).1 r hr h1 h2
  rcases hp r hpr with h | h <;> simp_all

theorem comm_readBytes {rs : List Region} (a n : Nat) : CommAt Pt b' rs (readBytes a n) := by
  intro c σ hI hr
  unfold readBytes
  rw [bind_apply, bind_apply, checkAccess_run, checkAccess_run]
  cases h : inRegions σ.w.regions (fun r => r.r) a n
  · simp only [swapSys_w, h]; exact ⟨rfl, hI, hr⟩
  · simp only [swapSys_w, swapSys_mem, h, ite_true, bind_apply, get_apply, pure_apply]
    refine ⟨?_, hI, hr⟩
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hb := inRegions_bound h (by omega)
    rw [read_swap hI]
    intro hf
    exact ofNat_ne_at hI.ok (by omega)
      (ne_d_of_covered hI hf (fun r h => Or.inl h) (inRegions_cover h _ (by omega) (by omega)))

/-- writes into writable regions keep `Hidden` -/
theorem hidden_write {w : World} {M M' : Mem} (hP : Pt.Ok) (h : Hidden Pt w M)
    (hb : M'.base = M.base) (hgrow : M.ov.get? Pt.d ≠ none → M'.ov.get? Pt.d ≠ none)
    (hout : ∀ x, x < 2 ^ 64 → ¬ Covered w.regions (·.w) x → M'.ov.get? x = M.ov.get? x) :
    Hidden Pt w M' := by
  intro hf'
  have hf : Fresh Pt M := by
    unfold Fresh at hf' ⊢
    by_cases hn : M.ov.get? Pt.d = none
    · exact hn
    · exact absurd hf' (hgrow hn)
  obtain ⟨c1, c2⟩ := h hf
  refine ⟨c1, c2.imp id fun ⟨i1, i2, i3⟩ => ⟨i1, i2, fun x hx1 hx2 => ?_⟩⟩
  have hx : x < 2 ^ 64 := by have := hP.pg_hi; omega
  rw [← i3 x hx1 hx2]
  apply read_of_ov hb
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  apply hout x hx
  rintro ⟨r, hr, hw, h1, h2⟩
  have := (i2 r hr (by omega) (by omega)).2
  simp_all

theorem comm_writeBytes {rs : List Region} (a : Nat) (bs : ByteSeq) :
    CommAt Pt b' rs (writeBytes a bs) := by
  intro c σ hI hr
  unfold writeBytes
  rw [bind_apply, bind_apply, checkAccess_run, checkAccess_run]
  cases h : inRegions σ.w.regions (fun r => r.w) a bs.length
  · simp only [swapSys_w, h]; exact ⟨rfl, hI, hr⟩
  · simp only [swapSys_w, swapSys_mem, h, ite_true, bind_apply, get_apply]
    have e := wfold_swap (b' := b') (fun p : UInt8 × Nat => (a + p.2, p.1)) bs.zipIdx σ.mem
    unfold wfold at e
    refine ⟨?_, ?_, hr⟩
    · show (Except.ok (), _) = (Except.ok (), _)
      simp only [e]; rfl
    · obtain ⟨hb, hbr⟩ := wfold_base (fun p : UInt8 × Nat => (a + p.2, p.1)) bs.zipIdx σ.mem
      unfold wfold at hb hbr
      refine ⟨hI.ok, rfl, hI.pc, ?_, ?_, ?_, ?_⟩
      · show ∀ x, x ≠ Pt.at → b' x = (List.foldl _ σ.mem bs.zipIdx).base x
        rw [hb]; exact hI.base
      · show ∃ lh ∈ (List.foldl _ σ.mem bs.zipIdx).baseRanges, _
        rw [hbr]; exact hI.inBase
      · show ∀ lh ∈ (List.foldl _ σ.mem bs.zipIdx).baseRanges, _
        rw [hbr]; exact hI.bounded
      · apply hidden_write hI.ok hI.hidden hb
        · exact wfold_grow (fun p : UInt8 × Nat => (a + p.2, p.1)) _ _ _
        · intro x hx hc
          apply wfold_out (fun p : UInt8 × Nat => (a + p.2, p.1))
          intro p hp
          obtain ⟨i, hi⟩ : ∃ i, i < bs.length ∧ p.2 = i := by
            rcases p with ⟨v, i⟩
            rw [List.mem_zipIdx_iff_getElem?] at hp
            refine ⟨i, ?_, rfl⟩
            simp only at hp
            exact (List.getElem?_eq_some_iff.mp hp).1
          have hb := inRegions_bound h (by omega)
          simp only [hi.2]
          rw [Nat.mod_eq_of_lt (by omega)]
          rintro rfl
          exact hc (inRegions_cover h _ (by omega) (by omega))

macro_rules | `(tactic| comm_ext) => `(tactic| first
  | with_reducible exact comm_readBytes _ _ | with_reducible exact comm_writeBytes _ _
  | with_reducible exact comm_checkAccess _ _ _)

end RV64.User.Env.Rel
