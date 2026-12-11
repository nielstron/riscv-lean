import RelSysCalls

/-!
# `brk`, `mmap`, `munmap`, and `doSyscall`

These calls change the regions, so the invariant has to be checked again: a mapping that covers
`d` writes it (it lies in the initial memory, `SInv.inBase`, which `Mem.zero` zeroes), so `d` is
no longer fresh and nothing needs to be hidden any more; a mapping that does not cover `d` leaves
the regions that hold `d`, and also leaves the patch page intact, since it is page-aligned (`brk`,
`MAP_FIXED`, `munmap`) or disjoint from every region (other `mmap`s).
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env SysM Sibyl

variable {Pt : Patch} {b' : BitVec 64 → BitVec 8}

/-! ## `Mem.zero` -/

section zero
variable (lo hi : Nat)

/-- one base range of `Mem.zero` -/
def zstep (M : Mem) (lh : Nat × Nat) : Mem :=
  wfold (fun i => (Nat.max lh.1 lo + i, (0 : UInt8))) (List.range (Nat.min lh.2 hi - Nat.max lh.1 lo)) M

theorem zero_eq (M : Mem) :
    M.zero lo hi = M.baseRanges.foldl (zstep lo hi)
      { M with ov := M.ov.filter fun a _ => !(lo ≤ a && a < hi) } := rfl

theorem zsteps_swap (L : List (Nat × Nat)) (M : Mem) :
    L.foldl (zstep lo hi) (swapMem b' M) = swapMem b' (L.foldl (zstep lo hi) M) := by
  induction L generalizing M with
  | nil => rfl
  | cons p L ih =>
    show L.foldl _ (zstep lo hi (swapMem b' M) p) = _
    unfold zstep; rw [wfold_swap]; exact ih _

theorem zero_swap (M : Mem) : (swapMem b' M).zero lo hi = swapMem b' (M.zero lo hi) := by
  rw [zero_eq, zero_eq]
  exact zsteps_swap (b' := b') lo hi M.baseRanges { M with ov := _ }

theorem zsteps_base (L : List (Nat × Nat)) (M : Mem) :
    (L.foldl (zstep lo hi) M).base = M.base ∧ (L.foldl (zstep lo hi) M).baseRanges = M.baseRanges := by
  induction L generalizing M with
  | nil => exact ⟨rfl, rfl⟩
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := ih (zstep lo hi M p)
    obtain ⟨h3, h4⟩ := wfold_base (fun i => (Nat.max p.1 lo + i, (0 : UInt8)))
      (List.range (Nat.min p.2 hi - Nat.max p.1 lo)) M
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem zero_base (M : Mem) : (M.zero lo hi).base = M.base ∧ (M.zero lo hi).baseRanges = M.baseRanges := by
  rw [zero_eq]; exact zsteps_base lo hi _ _

theorem zsteps_out (L : List (Nat × Nat)) (hL : ∀ lh ∈ L, lh.2 ≤ 2 ^ 64) (M : Mem) (x : Nat)
    (hx : ¬ (lo ≤ x ∧ x < hi)) : (L.foldl (zstep lo hi) M).ov.get? x = M.ov.get? x := by
  induction L generalizing M with
  | nil => rfl
  | cons p L ih =>
    show (L.foldl _ (zstep lo hi M p)).ov.get? x = _
    rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
    unfold zstep
    apply wfold_out
    intro i hi'
    rw [List.mem_range] at hi'
    have := hL p List.mem_cons_self
    have : lo ≤ Nat.max p.1 lo := Nat.le_max_right _ _
    have : p.1 ≤ Nat.max p.1 lo := Nat.le_max_left _ _
    have : Nat.min p.2 hi ≤ p.2 := Nat.min_le_left _ _
    have : Nat.min p.2 hi ≤ hi := Nat.min_le_right _ _
    simp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem zsteps_grow (L : List (Nat × Nat)) (M : Mem) (x : Nat) (hx : M.ov.get? x ≠ none) :
    (L.foldl (zstep lo hi) M).ov.get? x ≠ none := by
  induction L generalizing M with
  | nil => exact hx
  | cons p L ih => exact ih _ (wfold_grow _ _ _ _ hx)

theorem wfold_hit {α : Type} (g : α → Nat × UInt8) (L : List α) (M : Mem) (p : α) (hp : p ∈ L)
    (x : Nat) (hx : (g p).1 % 2 ^ 64 = x) : (wfold g L M).ov.get? x ≠ none := by
  induction L generalizing M with
  | nil => simp at hp
  | cons q L ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact wfold_grow g L _ x (by rw [ov_write, if_pos hx]; simp)
    · exact ih (M.write (g q).1 (g q).2) hp

theorem zsteps_hit (L : List (Nat × Nat)) (hL : ∀ lh ∈ L, lh.2 ≤ 2 ^ 64) (M : Mem) (x : Nat)
    (lh : Nat × Nat) (hlh : lh ∈ L) (h1 : lh.1 ≤ x) (h2 : x < lh.2) (h3 : lo ≤ x) (h4 : x < hi) :
    (L.foldl (zstep lo hi) M).ov.get? x ≠ none := by
  induction L generalizing M with
  | nil => simp at hlh
  | cons p L ih =>
    show (L.foldl _ (zstep lo hi M p)).ov.get? x ≠ none
    rcases List.mem_cons.mp hlh with rfl | hlh
    · apply zsteps_grow
      unfold zstep
      have := hL lh List.mem_cons_self
      have : lo ≤ Nat.max lh.1 lo := Nat.le_max_right _ _
      have : lh.1 ≤ Nat.max lh.1 lo := Nat.le_max_left _ _
      have : Nat.min lh.2 hi ≤ lh.2 := Nat.min_le_left _ _
      have : Nat.min lh.2 hi ≤ hi := Nat.min_le_right _ _
      have : Nat.max lh.1 lo ≤ x := Nat.max_le.mpr ⟨h1, h3⟩
      have : x < Nat.min lh.2 hi := Nat.lt_min.mpr ⟨h2, h4⟩
      apply wfold_hit _ _ _ (x - Nat.max lh.1 lo)
      · rw [List.mem_range]; omega
      · simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ hlh

theorem zero_out (M : Mem) (hL : ∀ lh ∈ M.baseRanges, lh.2 ≤ 2 ^ 64) (x : Nat)
    (hx : ¬ (lo ≤ x ∧ x < hi)) : (M.zero lo hi).ov.get? x = M.ov.get? x := by
  rw [zero_eq, zsteps_out lo hi _ hL _ x hx]
  show (M.ov.filter _).get? x = _
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter']
  cases M.ov[x]? with
  | none => rfl
  | some v => simp only [Option.filter_some]; simp [hx]

theorem zero_hit (M : Mem) (hL : ∀ lh ∈ M.baseRanges, lh.2 ≤ 2 ^ 64) (x : Nat)
    (lh : Nat × Nat) (hlh : lh ∈ M.baseRanges) (h1 : lh.1 ≤ x) (h2 : x < lh.2) (h3 : lo ≤ x)
    (h4 : x < hi) : (M.zero lo hi).ov.get? x ≠ none := by
  rw [zero_eq]; exact zsteps_hit lo hi _ hL _ x lh hlh h1 h2 h3 h4

end zero

/-! ## Changing the regions keeps `Hidden` -/

/-- `[lo, hi)` and the patch page are disjoint, or the page lies in `[lo, hi)` -/
theorem page_split (hP : Pt.Ok) {lo hi : Nat} (hlo : lo % 4096 = 0) (hhi : hi % 4096 = 0) :
    (hi ≤ Pt.pg ∨ Pt.pg + 4096 ≤ lo) ∨ (lo ≤ Pt.pg ∧ Pt.pg + 4096 ≤ hi) := by
  have := hP.pg_al
  omega

theorem hidden_mapFresh (hP : Pt.Ok) {w : World} {M : Mem} (h : Hidden Pt w M)
    (hin : ∃ lh ∈ M.baseRanges, lh.1 ≤ Pt.d ∧ Pt.d < lh.2) (hb : ∀ lh ∈ M.baseRanges, lh.2 ≤ 2 ^ 64)
    {lo hi : Nat} (perm : Region) (hlt : lo < hi)
    (hD : (lo % 4096 = 0 ∧ hi % 4096 = 0) ∨ ∀ r ∈ w.regions, r.hi ≤ lo ∨ hi ≤ r.lo) :
    Hidden Pt { w with regions := carve w.regions lo hi ++ [{ perm with lo, hi }] } (M.zero lo hi) := by
  intro hf'
  have hdlt := d_lt hP
  by_cases hd : lo ≤ Pt.d ∧ Pt.d < hi
  · obtain ⟨lh, hlh, h1, h2⟩ := hin
    exact absurd hf' (zero_hit lo hi M hb _ lh hlh h1 h2 hd.1 hd.2)
  have hf : Fresh Pt M := by
    unfold Fresh at hf' ⊢; rwa [zero_out lo hi M hb _ hd] at hf'
  obtain ⟨c1, c2⟩ := h hf
  have holder : ∀ r' ∈ carve w.regions lo hi ++ [{ perm with lo, hi }], r'.lo ≤ Pt.d → Pt.d < r'.hi →
      ∃ r ∈ w.regions, r.r = r'.r ∧ r.w = r'.w ∧ r.x = r'.x ∧ r.lo ≤ Pt.d ∧ Pt.d < r.hi := by
    intro r' hr' h1 h2
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨r, hr, e1, e2, e3, l1, l2, -⟩ := mem_carve hr'
      exact ⟨r, hr, e1.symm, e2.symm, e3.symm, by omega, by omega⟩
    · simp only [List.mem_singleton] at hr'; subst hr'
      exact absurd ⟨h1, h2⟩ hd
  refine ⟨fun r' hr' h1 h2 => ?_, ?_⟩
  · obtain ⟨r, hr, e1, e2, -, l1, l2⟩ := holder r' hr' h1 h2
    rw [← e1, ← e2]; exact c1 r hr l1 l2
  rcases c2 with c2 | ⟨⟨r, hr, hx, hl, hh⟩, i2, i3⟩
  · left; intro r' hr' h1 h2
    obtain ⟨r, hr, -, -, e3, l1, l2⟩ := holder r' hr' h1 h2
    rw [← e3]; exact c2 r hr l1 l2
  right
  have hpg := hP.d_lo; have hpg2 := hP.d_hi
  have D : hi ≤ Pt.pg ∨ Pt.pg + 4096 ≤ lo := by
    rcases hD with ⟨a1, a2⟩ | hD
    · rcases page_split hP a1 a2 with e | e
      · exact e
      · omega
    · rcases hD r hr with e | e <;> omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r', hr', -, -, e3, l1, l2⟩ := carve_keeps hr hl hh (by omega) D.symm
    exact ⟨r', List.mem_append_left _ hr', e3.trans hx, l1, l2⟩
  · intro r' hr' h1 h2
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨r0, hr0, e1, e2, -, l1, l2, -⟩ := mem_carve hr'
      rw [e1, e2]; exact i2 r0 hr0 (by omega) (by omega)
    · simp only [List.mem_singleton] at hr'; subst hr'
      simp only at h1 h2; omega
  · intro a ha1 ha2
    rw [← i3 a ha1 ha2]
    have ha : a < 2 ^ 64 := by have := hP.pg_hi; omega
    apply read_of_ov (zero_base lo hi M).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    exact zero_out lo hi M hb a (by omega)

theorem hidden_carve (hP : Pt.Ok) {w : World} {M : Mem} (h : Hidden Pt w M) {lo hi : Nat}
    (hlo : lo % 4096 = 0) (hhi : hi % 4096 = 0) :
    Hidden Pt { w with regions := carve w.regions lo hi } M := by
  intro hf
  obtain ⟨c1, c2⟩ := h hf
  have holder : ∀ r' ∈ carve w.regions lo hi, r'.lo ≤ Pt.d → Pt.d < r'.hi →
      ∃ r ∈ w.regions, r.r = r'.r ∧ r.w = r'.w ∧ r.x = r'.x ∧ r.lo ≤ Pt.d ∧ Pt.d < r.hi ∧
        (r'.hi ≤ lo ∨ hi ≤ r'.lo) := by
    intro r' hr' h1 h2
    obtain ⟨r, hr, e1, e2, e3, l1, l2, e4⟩ := mem_carve hr'
    exact ⟨r, hr, e1.symm, e2.symm, e3.symm, by omega, by omega, e4⟩
  refine ⟨fun r' hr' h1 h2 => ?_, ?_⟩
  · obtain ⟨r, hr, e1, e2, -, l1, l2, -⟩ := holder r' hr' h1 h2
    rw [← e1, ← e2]; exact c1 r hr l1 l2
  rcases c2 with c2 | ⟨⟨r, hr, hx, hl, hh⟩, i2, i3⟩
  · left; intro r' hr' h1 h2
    obtain ⟨r, hr, -, -, e3, l1, l2, -⟩ := holder r' hr' h1 h2
    rw [← e3]; exact c2 r hr l1 l2
  have hpg := hP.d_lo; have hpg2 := hP.d_hi
  rcases page_split hP hlo hhi with D | ⟨D1, D2⟩
  · right
    refine ⟨?_, ?_, i3⟩
    · obtain ⟨r', hr', -, -, e3, l1, l2⟩ := carve_keeps hr hl hh (by omega) D.symm
      exact ⟨r', hr', e3.trans hx, l1, l2⟩
    · intro r' hr' h1 h2
      obtain ⟨r0, hr0, e1, e2, -, l1, l2, -⟩ := mem_carve hr'
      rw [e1, e2]; exact i2 r0 hr0 (by omega) (by omega)
  · left; intro r' hr' h1 h2
    obtain ⟨r, hr, -, -, -, l1, l2, e4⟩ := holder r' hr' h1 h2
    omega

/-! ## Computations that may change the regions -/

/-- `CommAt` without the promise to keep the regions -/
def CommFrom {α : Type} (Pt : Patch) (b' : BitVec 64 → BitVec 8) (rs : List Region) (x : SysM α) : Prop :=
  ∀ c σ, SInv Pt b' σ → σ.w.regions = rs →
    x c (swapSys b' σ) = ((x c σ).1, swapSys b' (x c σ).2) ∧ SInv Pt b' (x c σ).2

theorem cf_of_at {α : Type} {rs : List Region} {x : SysM α} (h : CommAt Pt b' rs x) :
    CommFrom Pt b' rs x := fun c σ hI hr => let ⟨e, i, _⟩ := h c σ hI hr; ⟨e, i⟩

theorem cf_of_comm {α : Type} {rs : List Region} {x : SysM α} (h : Comm Pt b' x) :
    CommFrom Pt b' rs x := fun c σ hI _ => h c σ hI

theorem comm_of_cf {α : Type} {x : SysM α} (h : ∀ rs, CommFrom Pt b' rs x) : Comm Pt b' x :=
  fun c σ hI => h σ.w.regions c σ hI rfl

theorem cf_bind1 {α β : Type} {rs : List Region} {x : SysM α} {f : α → SysM β}
    (hx : CommAt Pt b' rs x) (hf : ∀ a, CommFrom Pt b' rs (f a)) : CommFrom Pt b' rs (x >>= f) := by
  intro c σ hI hr
  obtain ⟨e1, i1, r1⟩ := hx c σ hI hr
  rw [bind_apply, bind_apply, e1]
  rcases h : x c σ with ⟨r, σ1⟩
  rw [h] at i1 r1
  cases r with
  | ok a => exact hf a c σ1 i1 r1
  | error e => exact ⟨rfl, i1⟩

theorem cf_bind2 {α β : Type} {rs : List Region} {x : SysM α} {f : α → SysM β}
    (hx : CommFrom Pt b' rs x) (hf : ∀ a, Comm Pt b' (f a)) : CommFrom Pt b' rs (x >>= f) := by
  intro c σ hI hr
  obtain ⟨e1, i1⟩ := hx c σ hI hr
  rw [bind_apply, bind_apply, e1]
  rcases h : x c σ with ⟨r, σ1⟩
  rw [h] at i1
  cases r with
  | ok a => exact hf a c σ1 i1
  | error e => exact ⟨rfl, i1⟩

theorem cf_world_bind {α : Type} {rs : List Region} {f : World → SysM α}
    (hf : ∀ w, w.regions = rs → CommFrom Pt b' rs (f w)) : CommFrom Pt b' rs (world >>= f) :=
  fun c σ hI hr => hf σ.w hr c σ hI hr

theorem cf_ite {α : Type} {rs : List Region} {p : Prop} [Decidable p] {x y : SysM α}
    (hx : CommFrom Pt b' rs x) (hy : CommFrom Pt b' rs y) : CommFrom Pt b' rs (if p then x else y) := by
  split <;> assumption

theorem mapFresh_run (lo hi : Nat) (perm : Region) (c : Choices) (σ : Sys) :
    mapFresh lo hi perm c σ =
      (.ok (), ⟨{ σ.m with mem := (σ.mem.zero lo hi).read },
        { σ.w with regions := carve σ.w.regions lo hi ++ [{ perm with lo, hi }] }, σ.pos,
        σ.mem.zero lo hi⟩) := rfl

theorem cf_mapFresh {rs : List Region} (lo hi : Nat) (perm : Region) (hlt : lo < hi)
    (hD : (lo % 4096 = 0 ∧ hi % 4096 = 0) ∨ ∀ r ∈ rs, r.hi ≤ lo ∨ hi ≤ r.lo) :
    CommFrom Pt b' rs (mapFresh lo hi perm) := by
  intro c σ hI hr
  rw [mapFresh_run, mapFresh_run]
  refine ⟨?_, ?_⟩
  · simp only [swapSys_mem, swapSys_w, swapSys_pos, zero_swap]; rfl
  · obtain ⟨hb, hbr⟩ := zero_base lo hi σ.mem
    refine ⟨hI.ok, rfl, hI.pc, ?_, ?_, ?_, ?_⟩
    · show ∀ x, x ≠ Pt.at → b' x = (σ.mem.zero lo hi).base x
      rw [hb]; exact hI.base
    · show ∃ lh ∈ (σ.mem.zero lo hi).baseRanges, _
      rw [hbr]; exact hI.inBase
    · show ∀ lh ∈ (σ.mem.zero lo hi).baseRanges, _
      rw [hbr]; exact hI.bounded
    · exact hidden_mapFresh hI.ok hI.hidden hI.inBase hI.bounded perm hlt (hr ▸ hD)

/-! ## The calls -/

theorem pageUp_al (n : Nat) : Sys.pageUp n % 4096 = 0 := by
  unfold Sys.pageUp pageSize; exact Nat.mul_mod_left _ _

theorem pageUp_ge (n : Nat) : n ≤ Sys.pageUp n := by
  unfold Sys.pageUp pageSize
  have := Nat.div_add_mod (n + 4096 - 1) 4096
  have := Nat.mod_lt (n + 4096 - 1) (show 4096 > 0 by omega)
  rw [Nat.mul_comm] at *; omega

theorem comm_brk (nr addr : Nat) : Comm Pt b' (Sys.brk nr addr) := comm_of_cf fun rs => by
  unfold Sys.brk
  refine cf_world_bind fun w hw => ?_
  dsimp only
  repeat' split
  all_goals first
    | (refine cf_of_at ?_; comm; done)
    | exact cf_bind2 (cf_mapFresh _ _ _ (by omega) (Or.inl ⟨pageUp_al _, pageUp_al _⟩))
        fun _ => CommAt.comm fun _ => by comm

theorem cf_unsupported_bind {α β : Type} {rs : List Region} (nr : Nat) (why : String) (f : α → SysM β) :
    CommFrom Pt b' rs (unsupported nr why >>= f) := fun c σ hI _ => ⟨rfl, hI⟩

theorem comm_mmap (nr addr len prot flags : Nat) (fd : Int) :
    Comm Pt b' (Sys.mmap nr addr len prot flags fd) := comm_of_cf fun rs => by
  unfold Sys.mmap
  dsimp only
  repeat' split
  all_goals first
    | (refine cf_of_at ?_; comm; done)
    | exact cf_unsupported_bind _ _ _
    | (refine cf_bind2 (cf_mapFresh _ _ _ ?_ (Or.inl ⟨?_, ?_⟩)) fun _ => CommAt.comm fun _ => by comm
       · have := pageUp_ge len; omega
       · simp_all [pageSize]
       · have := pageUp_al len; simp_all [pageSize]; omega)
    | (refine cf_world_bind fun w hw => ?_
       split
       · refine cf_of_at ?_; comm
       · refine cf_bind2 (cf_mapFresh _ _ _ ?_ (Or.inr ?_)) fun _ => CommAt.comm fun _ => by comm
         · have := pageUp_ge len; omega
         · rw [← hw]; exact mmap_free_disjoint _ w)

theorem cf_carve {rs : List Region} (lo hi : Nat) (hlo : lo % 4096 = 0) (hhi : hi % 4096 = 0) :
    CommFrom Pt b' rs (modifyWorld fun w => { w with regions := carve w.regions lo hi }) := by
  intro c σ hI _
  exact ⟨rfl, { hI with hidden := hidden_carve hI.ok hI.hidden hlo hhi }⟩

theorem comm_munmap (nr addr len : Nat) : Comm Pt b' (Sys.munmap nr addr len) := comm_of_cf fun rs => by
  unfold Sys.munmap
  split
  · refine cf_of_at ?_; comm
  · rename_i h
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not] at h
    refine cf_bind2 (cf_carve _ _ ?_ ?_) fun _ => CommAt.comm fun _ => by comm
    · simp_all [pageSize]
    · have := pageUp_al len; simp_all [pageSize]; omega

theorem mem_of_lookup {β : Type} {a : Nat} {b : β} : ∀ {l : List (Nat × β)}, l.lookup a = some b → ∃ p ∈ l, p.2 = b
  | [], h => by simp [List.lookup] at h
  | q :: l, h => by
    unfold List.lookup at h
    split at h
    · exact ⟨q, List.mem_cons_self, Option.some.inj h⟩
    · obtain ⟨p, hp, e⟩ := mem_of_lookup h
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem comm_handlers_all (nr : Nat) : ∀ p ∈ handlers nr, Comm Pt b' p.2 := by
  unfold handlers
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl)
  all_goals dsimp only
  all_goals first
    | (refine CommAt.comm fun rs => ?_; comm; done)
    | (refine comm_of_cf fun rs => ?_
       repeat' (first | exact cf_of_comm (comm_brk _ _) | exact cf_of_comm (comm_mmap _ _ _ _ _ _) | exact cf_of_comm (comm_munmap _ _ _) | refine cf_bind1 ?_ fun _ => ?_ | comm_step))

theorem comm_doSyscall : Comm Pt b' doSyscall := by
  intro c σ hI
  have e : ∀ τ : Sys, doSyscall c τ = (match (handlers (τ.m.getX 17).toNat).lookup (τ.m.getX 17).toNat with
      | some h => h
      | none => unsupported (τ.m.getX 17).toNat "system call not modeled") c τ := fun τ => rfl
  rw [e, e]
  show (match (handlers (σ.m.getX 17).toNat).lookup (σ.m.getX 17).toNat with
      | some h => h
      | none => unsupported (σ.m.getX 17).toNat "system call not modeled") c (swapSys b' σ) = _ ∧ _
  generalize (σ.m.getX 17).toNat = nr
  cases hl : List.lookup nr (handlers nr) with
  | none => exact ⟨rfl, hI⟩
  | some h =>
    obtain ⟨p, hp, rfl⟩ := mem_of_lookup hl
    exact comm_handlers_all _ p hp c σ hI

end RV64.User.Env.Rel
