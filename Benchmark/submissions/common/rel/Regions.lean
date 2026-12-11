import RISCV.User.Env.Task

/-!
# Regions: what the access checks say about single bytes

The model checks every access against the mapped regions with `SysM.inRegions` (the instruction
guard `wild` and the system-call layer alike). For a relational proof only single bytes matter:

* `inRegions_cover`: an access that passes the check lies, byte by byte, in regions with the
  permission; `inRegions_of_cover` is the converse.
* `carve` (what `munmap` and fresh mappings do to the region list) keeps pieces of the old regions,
  with their permissions, that avoid the carved range (`mem_carve`); it keeps every interval outside
  the carved range inside a piece (`carve_keeps`); a range that no region overlaps leaves the list
  alone (`carve_disjoint`).
* The address that an anonymous `mmap` without `MAP_FIXED` picks overlaps no region
  (`mmap_free_disjoint`).
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env SysM

/-- some region with permission `perm` holds byte `b` -/
def Covered (rs : List Region) (perm : Region → Bool) (b : Nat) : Prop :=
  ∃ r ∈ rs, perm r = true ∧ r.lo ≤ b ∧ b < r.hi

theorem inRegions_go_cover (rs : List Region) (perm : Region → Bool) (a n : Nat) :
    ∀ (fuel p : Nat), inRegions.go rs perm a n fuel p = true →
      ∀ b, p ≤ b → b < a + n → Covered rs perm b
  | 0, _, h => by simp [inRegions.go] at h
  | fuel + 1, p, h => by
    intro b hpb hb
    unfold inRegions.go at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · split at h
      · rename_i r hr
        have hm := List.mem_of_find?_eq_some hr
        have hp := List.find?_some hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        by_cases hbr : b < r.hi
        · exact ⟨r, hm, hp.1.1, by omega, hbr⟩
        · exact inRegions_go_cover rs perm a n fuel r.hi h b (by omega) hb
      · cases h

/-- An access that passes the check lies in regions with the permission, byte by byte. -/
theorem inRegions_cover {rs : List Region} {perm : Region → Bool} {a n : Nat}
    (h : inRegions rs perm a n = true) : ∀ b, a ≤ b → b < a + n → Covered rs perm b := by
  intro b h1 h2
  unfold inRegions at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with h | h
  · omega
  · exact inRegions_go_cover rs perm a n _ a h.2 b h1 h2

/-- An access that passes the check ends within the address space. -/
theorem inRegions_bound {rs : List Region} {perm : Region → Bool} {a n : Nat}
    (h : inRegions rs perm a n = true) (hn : 0 < n) : a + n ≤ 2 ^ 64 := by
  unfold inRegions at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with h | h
  · omega
  · exact h.1

theorem countP_lt {α} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
    ∀ y ∈ l, q y = true → p y = false → l.countP p < l.countP q
  | [], _, y, hy, _, _ => by simp at hy
  | x :: l, h, y, hy, hq, hp => by
    simp only [List.countP_cons]
    have hm : l.countP p ≤ l.countP q :=
      List.countP_mono_left (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [hq, hp]; omega
    · have := countP_lt (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy hq hp
      have hx := h x (List.mem_cons_self ..)
      cases hpx : p x <;> cases hqx : q x <;> simp_all <;> omega

/-- the regions with the permission that reach above `p` -/
def above (rs : List Region) (perm : Region → Bool) (p : Nat) : Nat :=
  rs.countP fun r => perm r && decide (p < r.hi)

theorem inRegions_go_of_cover (rs : List Region) (perm : Region → Bool) (a n : Nat) :
    ∀ (fuel p : Nat), above rs perm p < fuel → (∀ b, p ≤ b → b < a + n → Covered rs perm b) →
      inRegions.go rs perm a n fuel p = true
  | 0, _, h, _ => by omega
  | fuel + 1, p, hf, hc => by
    unfold inRegions.go
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hp : a + n ≤ p
    · exact Or.inl hp
    · right
      obtain ⟨r0, hm0, hperm0, hlo0, hhi0⟩ := hc p (Nat.le_refl _) (by omega)
      split
      · rename_i r hr
        have hm := List.mem_of_find?_eq_some hr
        have hq := List.find?_some hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        apply inRegions_go_of_cover rs perm a n fuel r.hi
        · have : above rs perm r.hi < above rs perm p := by
            unfold above
            apply countP_lt (y := r)
            · intro x _ hx
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
              exact ⟨hx.1, by omega⟩
            · exact hm
            · simp [hq.1.1, hq.2]
            · simp
          omega
        · intro b hb1 hb2; exact hc b (by omega) hb2
      · rename_i hn
        rw [List.find?_eq_none] at hn
        exact absurd (by simp [hperm0, hlo0, hhi0]) (hn r0 hm0)

/-- An access whose bytes all lie in regions with the permission passes the check. -/
theorem inRegions_of_cover {rs : List Region} {perm : Region → Bool} {a n : Nat}
    (hb : a + n ≤ 2 ^ 64) (h : ∀ b, a ≤ b → b < a + n → Covered rs perm b) :
    inRegions rs perm a n = true := by
  unfold inRegions
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  right
  refine ⟨hb, inRegions_go_of_cover rs perm a n _ a ?_ h⟩
  have : above rs perm a ≤ rs.length := List.countP_le_length
  omega

/-! ## `carve` -/

/-- the pieces of `carve` come from regions of the list, with their permissions, and avoid the
carved range -/
theorem mem_carve {rs : List Region} {lo hi : Nat} {r' : Region} (h : r' ∈ carve rs lo hi) :
    ∃ r ∈ rs, r'.r = r.r ∧ r'.w = r.w ∧ r'.x = r.x ∧ r.lo ≤ r'.lo ∧ r'.hi ≤ r.hi ∧
      (r'.hi ≤ lo ∨ hi ≤ r'.lo) := by
  unfold carve at h
  rw [List.mem_flatMap] at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, ?_⟩
  split at h
  · rename_i hc
    simp only [List.mem_singleton] at h; subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hc⟩
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hc
    rw [List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨rfl, rfl, rfl, Nat.le_refl _, by simp; omega, by simp⟩
      · simp at h
    · split at h
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨rfl, rfl, rfl, by simp; omega, Nat.le_refl _, by simp⟩
      · simp at h

/-- An interval of a region that avoids the carved range stays inside a piece, with the region's
permissions. -/
theorem carve_keeps {rs : List Region} {lo hi : Nat} {r : Region} (hr : r ∈ rs) {x y : Nat}
    (hx : r.lo ≤ x) (hy : y ≤ r.hi) (hxy : x < y) (hd : y ≤ lo ∨ hi ≤ x) :
    ∃ r' ∈ carve rs lo hi, r'.r = r.r ∧ r'.w = r.w ∧ r'.x = r.x ∧ r'.lo ≤ x ∧ y ≤ r'.hi := by
  unfold carve
  by_cases hc : r.hi ≤ lo ∨ hi ≤ r.lo
  · refine ⟨r, List.mem_flatMap.mpr ⟨r, hr, ?_⟩, rfl, rfl, rfl, hx, hy⟩
    have : (decide (r.hi ≤ lo) || decide (hi ≤ r.lo)) = true := by simpa using hc
    simp [this]
  · simp only [not_or, Nat.not_le] at hc
    have hne : (decide (r.hi ≤ lo) || decide (hi ≤ r.lo)) = false := by
      simp; omega
    rcases hd with hd | hd
    · refine ⟨{ r with hi := lo }, List.mem_flatMap.mpr ⟨r, hr, ?_⟩, rfl, rfl, rfl, hx, hd⟩
      rw [hne]; simp; omega
    · refine ⟨{ r with lo := hi }, List.mem_flatMap.mpr ⟨r, hr, ?_⟩, rfl, rfl, rfl, hd, hy⟩
      rw [hne]; simp; omega

/-- Carving a range that no region overlaps changes nothing. -/
theorem carve_disjoint {rs : List Region} {lo hi : Nat} (h : ∀ r ∈ rs, r.hi ≤ lo ∨ hi ≤ r.lo) :
    carve rs lo hi = rs := by
  unfold carve
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
    have : (decide (r.hi ≤ lo) || decide (hi ≤ r.lo)) = true := by
      simpa using h r (List.mem_cons_self ..)
    simp [this]

/-! ## The address of a fresh anonymous mapping -/

/-- the regions that reach above `a` -/
def reach (rs : List Region) (a : Nat) : Nat := rs.countP fun r => decide (a < r.hi)

theorem mmap_free_go (n : Nat) (w : World) :
    ∀ (fuel a : Nat), reach w.regions a < fuel →
      ∀ r ∈ w.regions, ¬ (r.lo < Sys.mmap.free n w fuel a + n ∧ Sys.mmap.free n w fuel a < r.hi)
  | 0, _, h => by omega
  | fuel + 1, a, h => by
    intro r hr hov
    cases hf : w.regions.find? (fun r => decide (r.lo < a + n) && decide (a < r.hi)) with
    | some r1 =>
      have e : Sys.mmap.free n w (fuel + 1) a = Sys.mmap.free n w fuel (Sys.pageUp r1.hi) :=
        Sys.mmap.free.eq_1 n w a fuel r1 hf
      rw [e] at hov
      have hm := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      have hup : r1.hi ≤ Sys.pageUp r1.hi := by
        unfold Sys.pageUp; unfold pageSize
        have := Nat.div_add_mod (r1.hi + 4096 - 1) 4096
        have := Nat.mod_lt (r1.hi + 4096 - 1) (show 4096 > 0 by omega)
        omega
      have hlt : reach w.regions (Sys.pageUp r1.hi) < reach w.regions a := by
        unfold reach
        apply countP_lt (y := r1)
        · intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; omega
        · exact hm
        · simp; omega
        · simp; omega
      exact mmap_free_go n w fuel (Sys.pageUp r1.hi) (by omega) r hr hov
    | none =>
      have e : Sys.mmap.free n w (fuel + 1) a = a :=
        Sys.mmap.free.eq_2 n w a (fuel + 1) (fun _ r _ h => by rw [hf] at h; cases h)
      rw [e] at hov
      rw [List.find?_eq_none] at hf
      have := hf r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this hov

/-- The range an anonymous `mmap` without `MAP_FIXED` takes overlaps no mapped region. -/
theorem mmap_free_disjoint (n : Nat) (w : World) :
    ∀ r ∈ w.regions, r.hi ≤ Sys.mmap.free n w (w.regions.length + 1) w.mmapNext ∨
      Sys.mmap.free n w (w.regions.length + 1) w.mmapNext + n ≤ r.lo := by
  intro r hr
  have := mmap_free_go n w (w.regions.length + 1) w.mmapNext
    (by have : reach w.regions w.mmapNext ≤ w.regions.length := List.countP_le_length
        omega) r hr
  omega

end RV64.User.Env.Rel
