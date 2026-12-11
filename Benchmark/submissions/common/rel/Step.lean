import RelSysMap

/-!
# Identical code keeps the two runs related

`R Pt b'` relates a configuration `σ` of `B` (with `Inv`) to `swapCfg b' σ`, the one of `B'`. From
related configurations, both runs make one step to related configurations, or end alike
(`step_sim`), unless `B` is at the patch point with `d` fresh and the patch page intact: there the
task's own proof of the patched function takes over (`PatchSim`). Nothing here depends on the code
of the programs: the instruction executed is whatever is fetched.
-/

namespace RV64.User.Env.Rel

open RV64.User RV64.User.Env SysM

variable {Pt : Patch} {b' : BitVec 64 → BitVec 8}

/-- the simulation relation -/
def R (Pt : Patch) (b' : BitVec 64 → BitVec 8) (σ σ' : Cfg) : Prop := Inv Pt b' σ ∧ σ' = swapCfg b' σ

/-- what the task must prove about its patched function: from the patch point, the runs meet
again (or end alike) -/
def PatchSim (Pt : Patch) (b' : BitVec 64 → BitVec 8) : Prop :=
  ∀ c σ, Inv Pt b' σ → σ.s.pc = Pt.p → Fresh Pt σ.M → Intact Pt σ.w σ.M →
    SimStep c (R Pt b') σ (swapCfg b' σ)

/-! ## The two memories -/

theorem Inv.sinv {σ : Cfg} (h : Inv Pt b' σ) : SInv Pt b' ⟨σ.s, σ.w, σ.pos, σ.M⟩ :=
  ⟨h.ok, h.mem, h.pc, h.base, h.inBase, h.bounded, h.hidden⟩

theorem cfg_read_swap {σ : Cfg} (h : Inv Pt b' σ) {x : BitVec 64} (hx : Fresh Pt σ.M → x ≠ Pt.at) :
    (swapMem b' σ.M).read x = σ.M.read x :=
  read_swap (σ := ⟨σ.s, σ.w, σ.pos, σ.M⟩) h.sinv hx

/-- the machine state of `B'` is that of `B`, patched at `d` -/
theorem swap_s {σ : Cfg} (h : Inv Pt b' σ) :
    (swapCfg b' σ).s = patch Pt.at ((swapMem b' σ.M).read Pt.at) σ.s := by
  unfold swapCfg patch
  dsimp only
  congr 1
  funext x
  unfold upd
  split
  · subst x; rfl
  · rename_i hx; rw [cfg_read_swap h (fun _ => hx), h.mem]

theorem swap_s_old {σ : Cfg} (h : Inv Pt b' σ) (hf : ¬ Fresh Pt σ.M) : (swapCfg b' σ).s = σ.s := by
  rw [swap_s h]
  unfold patch
  have : upd σ.s.mem Pt.at ((swapMem b' σ.M).read Pt.at) = σ.s.mem := by
    funext x; unfold upd; split
    · subst x; rw [cfg_read_swap h (fun h' => absurd h' hf), h.mem]
    · rfl
  rw [this]

/-! ## Addresses next to an even `pc` -/

theorem d_odd_ne {pc : BitVec 64} (hP : Pt.Ok) (hpc : pc.toNat % 2 = 0) {k : Nat} (hk : k % 2 = 0)
    (hk4 : k < 4) : pc + BitVec.ofNat 64 k ≠ Pt.at := by
  intro e
  have e2 := congrArg BitVec.toNat e
  have := hP.d_odd; have := d_lt hP
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (d_lt hP)] at e2
  have := pc.isLt
  omega

theorem d_one {pc : BitVec 64} (hP : Pt.Ok) (hpc : pc.toNat % 2 = 0) (h : pc + 1 = Pt.at) :
    pc = Pt.p := by
  have e2 := congrArg BitVec.toNat h
  have := hP.d_odd; have := d_lt hP; have := pc.isLt; have := hP.d_lo
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (d_lt hP)] at e2
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h1] at e2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem d_three {pc : BitVec 64} (hP : Pt.Ok) (hpc : pc.toNat % 2 = 0) (h : pc + 2 + 1 = Pt.at) :
    pc.toNat = Pt.d - 3 := by
  have e2 := congrArg BitVec.toNat h
  have := hP.d_odd; have := d_lt hP; have := pc.isLt; have := hP.d_lo
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (d_lt hP)] at e2
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  rw [h1, h2] at e2
  omega

/-- the run is not at the patch point with `d` fresh -/
def Ordinary (Pt : Patch) (σ : Cfg) : Prop := σ.s.pc = Pt.p → ¬ Fresh Pt σ.M

theorem read8_swap {σ : Cfg} (h : Inv Pt b' σ) {x : BitVec 64} (hx : Fresh Pt σ.M → x ≠ Pt.at) :
    (swapCfg b' σ).s.read8 x = σ.s.read8 x := by
  show (swapMem b' σ.M).read x = σ.s.mem x
  rw [cfg_read_swap h hx, h.mem]

theorem read16_pc {σ : Cfg} (h : Inv Pt b' σ) (ho : Ordinary Pt σ) :
    (swapCfg b' σ).s.read16 σ.s.pc = σ.s.read16 σ.s.pc := by
  show (swapCfg b' σ).s.read8 (σ.s.pc + 1) ++ (swapCfg b' σ).s.read8 σ.s.pc =
    σ.s.read8 (σ.s.pc + 1) ++ σ.s.read8 σ.s.pc
  rw [read8_swap h, read8_swap h]
  · intro hf e
    have := d_odd_ne (k := 0) h.ok h.pc rfl (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
    exact this e
  · intro hf e
    exact ho (d_one h.ok h.pc e) hf

/-- the length `wild` and `fetch` read off the first parcel -/
def ilen (s : State) : Nat := if (s.read16 s.pc).extractLsb' 0 2 = 3#2 then 4 else 2

theorem fetch_swap {σ : Cfg} (h : Inv Pt b' σ) (ho : Ordinary Pt σ)
    (hx : inRegions σ.w.regions (·.x) σ.s.pc.toNat (ilen σ.s) = true) :
    fetch (swapCfg b' σ).s = fetch σ.s := by
  have h16 := read16_pc h ho
  have hpc : (swapCfg b' σ).s.pc = σ.s.pc := rfl
  unfold fetch
  simp only [hpc, h16]
  split
  · rename_i h4
    have h4' : ilen σ.s = 4 := by unfold ilen; rw [if_pos h4]
    congr 2
    show (swapCfg b' σ).s.read8 (σ.s.pc + 2 + 1) ++ (swapCfg b' σ).s.read8 (σ.s.pc + 2) ++ _ =
      σ.s.read8 (σ.s.pc + 2 + 1) ++ σ.s.read8 (σ.s.pc + 2) ++ _
    rw [read8_swap h, read8_swap h]
    · intro hf e; exact d_odd_ne (k := 2) h.ok h.pc rfl (by omega) e
    · intro hf e
      have h3 := d_three h.ok h.pc e
      -- `d` is executable, so the page is intact and the instruction at `d - 3` is short
      have hcov := inRegions_cover hx Pt.d (by omega) (by rw [h4']; omega)
      obtain ⟨c1, c2⟩ := h.hidden hf
      rcases c2 with c2 | ⟨-, -, i3⟩
      · obtain ⟨r, hr, hrx, l1, l2⟩ := hcov
        have := c2 r hr l1 l2; simp_all
      · have hshort := h.ok.short
        have e3 : σ.s.mem σ.s.pc = Pt.code (Pt.d - 3) := by
          rw [h.mem]
          have := i3 (Pt.d - 3) (by have := h.ok.d_lo; omega) (by have := h.ok.d_hi; omega)
          rw [← this, ← h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        apply absurd h4
        show ¬ BitVec.extractLsb' 0 2 (σ.s.read8 (σ.s.pc + 1) ++ σ.s.read8 σ.s.pc) = 3#2
        show ¬ BitVec.extractLsb' 0 2 (σ.s.mem (σ.s.pc + 1) ++ σ.s.mem σ.s.pc) = 3#2
        rw [e3]
        intro e4
        apply hshort
        have : (BitVec.extractLsb' 0 2 (σ.s.mem (σ.s.pc + 1) ++ Pt.code (Pt.d - 3))).toNat =
            (Pt.code (Pt.d - 3)).toNat % 4 := by
          have e5 : ∀ a b : BitVec 8, BitVec.extractLsb' 0 2 (a ++ b) = BitVec.extractLsb' 0 2 b := by
            intro a b; bv_decide
          rw [e5, BitVec.extractLsb'_toNat]; simp
        rw [e4] at this; simp at this; omega
  · rfl

/-! ## The region guard -/

theorem wild_swap {σ : Cfg} (h : Inv Pt b' σ) (ho : Ordinary Pt σ) :
    wild σ.w.regions (swapCfg b' σ).s = wild σ.w.regions σ.s := by
  have h16 := read16_pc h ho
  have hpc : (swapCfg b' σ).s.pc = σ.s.pc := rfl
  have hfs := fetch_swap h ho
  have hda : ∀ i, dataAccesses (swapCfg b' σ).s i = dataAccesses σ.s i := fun i => by
    cases i <;> rfl
  unfold ilen at hfs
  unfold wild
  simp only [hpc, h16, hda]
  by_cases hl : BitVec.extractLsb' 0 2 (σ.s.read16 σ.s.pc) = 3#2
  · simp only [hl, ite_true] at hfs ⊢
    by_cases hx : inRegions σ.w.regions (fun x => x.x) σ.s.pc.toNat 4 = true
    · rw [hfs hx]
    · simp [hx]
  · simp only [hl, ite_false] at hfs ⊢
    by_cases hx : inRegions σ.w.regions (fun x => x.x) σ.s.pc.toNat 2 = true
    · rw [hfs hx]
    · simp [hx]

theorem wild_none_all {rs : List Region} {s : State} (h : wild rs s = none) :
    inRegions rs (·.x) s.pc.toNat 2 = true ∧ inRegions rs (·.x) s.pc.toNat (ilen s) = true ∧
      ∀ i len, fetch s = some (i, len) →
        ∀ a ∈ dataAccesses s i, inRegions rs a.perm a.addr a.size = true := by
  unfold wild at h
  unfold ilen
  cases h2 : inRegions rs (·.x) s.pc.toNat 2
  · simp [h2] at h
  refine ⟨rfl, ?_⟩
  simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have key : ∀ n, inRegions rs (·.x) s.pc.toNat n = true →
      (match fetch s with
        | none => none
        | some (i, _) => (dataAccesses s i).findSome? fun a =>
          if inRegions rs a.perm a.addr a.size then none
          else some s!"access [{a.addr}, {a.addr + a.size}) at pc {s.pc.toNat} not mapped with the needed permission") = none →
      ∀ i len, fetch s = some (i, len) →
        ∀ a ∈ dataAccesses s i, inRegions rs a.perm a.addr a.size = true := by
    intro n _ hm i len hf a ha
    rw [hf] at hm
    simp only at hm
    rw [List.findSome?_eq_none_iff] at hm
    have := hm a ha
    split at this
    · assumption
    · cases this
  by_cases hl : BitVec.extractLsb' 0 2 (s.read16 s.pc) = 3#2
  · simp only [hl, ite_true] at h ⊢
    by_cases h4 : inRegions rs (·.x) s.pc.toNat 4 = true
    · simp only [h4, Bool.not_true, Bool.false_eq_true, ite_false] at h
      exact ⟨h4, key 4 h4 h⟩
    · simp [h4] at h
  · simp only [hl, ite_false] at h ⊢
    simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false] at h
    exact ⟨h2, key 2 h2 h⟩

theorem wild_x_bad {rs : List Region} {s : State} (h : inRegions rs (·.x) s.pc.toNat 2 = false) :
    wild rs s = some s!"fetch at {s.pc.toNat} not executable" := by
  unfold wild; simp [h]

/-! ## The memory table update of an instruction -/

/-- the writes of `record`: the bytes `g` at the write accesses of `L` -/
def afold (L : List Access) (g : Nat → UInt8) (M : Mem) : Mem :=
  L.foldl (fun M a => if a.write then
    (List.range a.size).foldl (fun M k => M.write (a.addr + k) (g (a.addr + k))) M else M) M

theorem record_eq (s t : State) (M : Mem) : record s t M = match fetch s with
    | none => M
    | some (i, _) => afold (dataAccesses s i) (fun n => (t.mem (BitVec.ofNat 64 n)).toNat.toUInt8) M := rfl

/-- one access as a `wfold` -/
theorem afold_one (a : Access) (g : Nat → UInt8) (M : Mem) :
    (List.range a.size).foldl (fun M k => M.write (a.addr + k) (g (a.addr + k))) M =
      wfold (fun k => (a.addr + k, g (a.addr + k))) (List.range a.size) M := rfl

theorem afold_cons (a : Access) (L : List Access) (g : Nat → UInt8) (M : Mem) :
    afold (a :: L) g M = afold L g (if a.write then
      wfold (fun k => (a.addr + k, g (a.addr + k))) (List.range a.size) M else M) := rfl

theorem afold_swap (L : List Access) (g : Nat → UInt8) (M : Mem) :
    afold L g (swapMem b' M) = swapMem b' (afold L g M) := by
  induction L generalizing M with
  | nil => rfl
  | cons a L ih =>
    rw [afold_cons, afold_cons]
    split
    · rw [wfold_swap, ih]
    · exact ih M

theorem afold_base (L : List Access) (g : Nat → UInt8) (M : Mem) :
    (afold L g M).base = M.base ∧ (afold L g M).baseRanges = M.baseRanges := by
  induction L generalizing M with
  | nil => exact ⟨rfl, rfl⟩
  | cons a L ih =>
    rw [afold_cons]
    split
    · obtain ⟨h1, h2⟩ := ih (wfold _ _ M)
      obtain ⟨h3, h4⟩ := wfold_base (fun k => (a.addr + k, g (a.addr + k))) (List.range a.size) M
      exact ⟨h1.trans h3, h2.trans h4⟩
    · exact ih M

theorem afold_grow (L : List Access) (g : Nat → UInt8) (M : Mem) (x : Nat) (hx : M.ov.get? x ≠ none) :
    (afold L g M).ov.get? x ≠ none := by
  induction L generalizing M with
  | nil => exact hx
  | cons a L ih =>
    rw [afold_cons]
    split
    · exact ih _ (wfold_grow _ _ _ _ hx)
    · exact ih _ hx

theorem afold_out (L : List Access) (g : Nat → UInt8) (M : Mem) (x : Nat)
    (hx : ∀ a ∈ L, a.write = true → ∀ k < a.size, (a.addr + k) % 2 ^ 64 ≠ x) :
    (afold L g M).ov.get? x = M.ov.get? x := by
  induction L generalizing M with
  | nil => rfl
  | cons a L ih =>
    rw [afold_cons, ih _ (fun b hb => hx b (List.mem_cons_of_mem _ hb))]
    split
    · apply wfold_out
      intro k hk
      rw [List.mem_range] at hk
      exact hx a List.mem_cons_self (by assumption) k hk
    · rfl

theorem wfold_congr {α : Type} (g g' : α → Nat × UInt8) (L : List α) (M : Mem)
    (h : ∀ p ∈ L, g p = g' p) : wfold g L M = wfold g' L M := by
  induction L generalizing M with
  | nil => rfl
  | cons p L ih =>
    show wfold g L (M.write (g p).1 (g p).2) = wfold g' L (M.write (g' p).1 (g' p).2)
    rw [h p List.mem_cons_self]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem afold_congr (L : List Access) (g g' : Nat → UInt8) (M : Mem)
    (hg : ∀ a ∈ L, a.write = true → ∀ k < a.size, g (a.addr + k) = g' (a.addr + k)) :
    afold L g M = afold L g' M := by
  induction L generalizing M with
  | nil => rfl
  | cons a L ih =>
    rw [afold_cons, afold_cons, ih _ (fun b hb => hg b (List.mem_cons_of_mem _ hb))]
    split
    · rename_i hw
      congr 1
      apply wfold_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [hg a List.mem_cons_self hw k hk]
    · rfl

/-! ## One step -/

theorem acc_write_w {s : State} {i : Instr} {a : Access} (ha : a ∈ dataAccesses s i) (hw : a.write = true)
    {r : Region} (hr : a.perm r = true) : r.w = true := by
  cases i <;> simp only [dataAccesses, List.mem_singleton, List.not_mem_nil] at ha <;> subst ha <;>
    simp_all

theorem acc_rw {s : State} {i : Instr} {a : Access} (ha : a ∈ dataAccesses s i)
    {r : Region} (hr : a.perm r = true) : r.r = true ∨ r.w = true := by
  cases i <;> simp only [dataAccesses, List.mem_singleton, List.not_mem_nil] at ha <;> subst ha <;>
    simp_all

theorem avoids_of_wild {σ : Cfg} (h : Inv Pt b' σ) (hf : Fresh Pt σ.M) {i : Instr}
    (hacc : ∀ a ∈ dataAccesses σ.s i, inRegions σ.w.regions a.perm a.addr a.size = true) :
    Avoids σ.s i Pt.at := by
  intro a ha k hk
  have hin := hacc a ha
  have hb := inRegions_bound hin (by omega)
  have hc := inRegions_cover hin (a.addr + k) (by omega) (by omega)
  exact ofNat_ne_at h.ok (by omega)
    (ne_d_of_covered (σ := ⟨σ.s, σ.w, σ.pos, σ.M⟩) h.sinv hf (fun r hr => acc_rw ha hr) hc)

/-- the instruction does the same on both sides, up to the byte at `d` -/
theorem exec_swap {σ : Cfg} (h : Inv Pt b' σ) {i : Instr} (len : BitVec 64)
    (hacc : ∀ a ∈ dataAccesses σ.s i, inRegions σ.w.regions a.perm a.addr a.size = true) :
    ∃ f : State → State, (∀ t X, ({ f t with mem := X } : State) = { t with mem := X }) ∧
      exec i len (swapCfg b' σ).s = (exec i len σ.s).map f ∧
      ∀ t, ∀ a ∈ dataAccesses σ.s i, ∀ k < a.size,
        (f t).mem (BitVec.ofNat 64 (a.addr + k)) = t.mem (BitVec.ofNat 64 (a.addr + k)) := by
  by_cases hfr : Fresh Pt σ.M
  · have hav := avoids_of_wild h hfr hacc
    refine ⟨patch Pt.at ((swapMem b' σ.M).read Pt.at), fun t X => rfl, ?_, ?_⟩
    · rw [swap_s h]; exact exec_patch _ _ hav
    · intro t a ha k hk
      show upd t.mem Pt.at _ _ = _
      unfold upd; rw [if_neg (hav a ha k hk)]
  · refine ⟨id, fun t X => rfl, ?_, fun t a ha k hk => rfl⟩
    rw [swap_s_old h hfr]
    cases exec i len σ.s <;> rfl

theorem Done.of_run {c : Choices} {σ : Cfg} {w : World} {f : Finish} {why : String}
    (h : ∀ n, σ.run c (n + 1) = .done w f why) : Done c σ w f := ⟨why, h⟩

/-- Related configurations step to related ones, or end alike. -/
theorem step_sim (hps : PatchSim Pt b') (c : Choices) (σ σ' : Cfg) (hR : R Pt b' σ σ') :
    SimStep c (R Pt b') σ σ' := by
  obtain ⟨h, rfl⟩ := hR
  have hpc' : (swapCfg b' σ).s.pc = σ.s.pc := rfl
  by_cases hp : σ.s.pc = Pt.p ∧ Fresh Pt σ.M
  · by_cases hi : Intact Pt σ.w σ.M
    · exact hps c σ h hp.1 hp.2 hi
    · -- the patch page is not executable: the fetch fails alike
      left
      have hx : inRegions σ.w.regions (·.x) σ.s.pc.toNat 2 = false := by
        cases hx : inRegions σ.w.regions (·.x) σ.s.pc.toNat 2
        · rfl
        · exfalso
          obtain ⟨-, c2⟩ := h.hidden hp.2
          rcases c2 with c2 | c2
          · have hp1 : σ.s.pc.toNat = Pt.d - 1 := by
              rw [hp.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := d_lt h.ok; omega)]
            have := h.ok.d_lo
            obtain ⟨r, hr, hrx, l1, l2⟩ := inRegions_cover hx Pt.d (by omega) (by omega)
            have := c2 r hr l1 l2; simp_all
          · exact hi c2
      refine ⟨σ.w, .wildAccess, Done.of_run (why := s!"fetch at {σ.s.pc.toNat} not executable")
        fun n => ?_, Done.of_run (why := s!"fetch at {σ.s.pc.toNat} not executable") fun n => ?_⟩
      · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
        simp only [runIO, wild_x_bad hx]
      · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
        rw [← hpc'] at hx
        simp only [runIO, wild_x_bad hx]; rfl
  have ho : Ordinary Pt σ := fun e hf => hp ⟨e, hf⟩
  have hw := wild_swap h ho
  cases hwild : wild σ.w.regions σ.s with
  | some why =>
    left
    refine ⟨σ.w, .wildAccess, Done.of_run (why := why) fun n => ?_, Done.of_run (why := why) fun n => ?_⟩
    · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
      simp only [runIO, hwild]
    · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
      simp only [runIO, hw, hwild]
  | none =>
  obtain ⟨-, hxl, hacc⟩ := wild_none_all hwild
  have hfe := fetch_swap h ho hxl
  have hw' : wild σ.w.regions (swapCfg b' σ).s = none := hw.trans hwild
  cases hf : fetch σ.s with
  | none =>
    left
    have hst : step σ.s = .error .illegal := by unfold step; rw [hf]; rfl
    have hst' : step (swapCfg b' σ).s = .error .illegal := by unfold step; rw [hfe, hf]; rfl
    refine ⟨σ.w, .signal .SIGILL, Done.of_run (why := "illegal instruction") fun n => ?_,
      Done.of_run (why := "illegal instruction") fun n => ?_⟩
    · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
      simp only [runIO, hwild, hst, hf]
    · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
      simp only [runIO, hw', hst', hfe, hf]
  | some il =>
  obtain ⟨i, len⟩ := il
  have hacc := hacc i len hf
  obtain ⟨fx, hf1, hf2, hf3⟩ := exec_swap h len hacc
  have hstep : step (swapCfg b' σ).s = (step σ.s).map fx := by
    unfold step; rw [hfe, hf]; exact hf2
  have hda : dataAccesses (swapCfg b' σ).s i = dataAccesses σ.s i := by cases i <;> rfl
  cases hst : step σ.s with
  | ok t =>
    right
    have hst' : step (swapCfg b' σ).s = .ok (fx t) := by rw [hstep, hst]; rfl
    have hrec : record (swapCfg b' σ).s (fx t) (swapMem b' σ.M) = swapMem b' (record σ.s t σ.M) := by
      rw [record_eq, record_eq, hfe, hf]
      simp only [hda]
      rw [afold_congr _ _ (fun n => (t.mem (BitVec.ofNat 64 n)).toNat.toUInt8)]
      · exact afold_swap _ _ _
      · intro a ha _ k hk; rw [hf3 t a ha k hk]
    refine ⟨1, 1, ⟨{ t with mem := (record σ.s t σ.M).read }, σ.w, σ.pos, record σ.s t σ.M⟩, _, by omega,
      by omega, Steps.one fun n => ?_, Steps.one fun n => ?_, ⟨?_, rfl⟩⟩
    · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
      simp only [runIO, hwild, hst]; rfl
    · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
      simp only [runIO, hw', hst', hrec, hf1]; rfl
    · have hex : exec i len σ.s = .ok t := by unfold step at hst; rw [hf] at hst; exact hst
      obtain ⟨hl, hoff⟩ := fetch_even hf
      have hrb := record_eq σ.s t σ.M
      rw [hf] at hrb
      obtain ⟨hb, hbr⟩ := afold_base (dataAccesses σ.s i) (fun n => (t.mem (BitVec.ofNat 64 n)).toNat.toUInt8) σ.M
      refine ⟨h.ok, rfl, (exec_pc_even hex h.pc hl hoff :), ?_, h.baseD, ?_, ?_, ?_⟩
      · show ∀ a, a ≠ Pt.at → b' a = (record σ.s t σ.M).base a
        rw [hrb, hb]; exact h.base
      · show ∃ lh ∈ (record σ.s t σ.M).baseRanges, _
        rw [hrb, hbr]; exact h.inBase
      · show ∀ lh ∈ (record σ.s t σ.M).baseRanges, _
        rw [hrb, hbr]; exact h.bounded
      · show Hidden Pt σ.w (record σ.s t σ.M)
        rw [hrb]
        apply hidden_write h.ok h.hidden hb (afold_grow _ _ _ _)
        intro x hx hc
        apply afold_out
        intro a ha hwr k hk
        have hin := hacc a ha
        have hbd := inRegions_bound hin (by omega)
        rw [Nat.mod_eq_of_lt (by omega)]
        rintro rfl
        obtain ⟨r, hr, hp, l1, l2⟩ := inRegions_cover hin (a.addr + k) (by omega) (by omega)
        exact hc ⟨r, hr, acc_write_w ha hwr hp, l1, l2⟩
  | error e =>
    have hst' : step (swapCfg b' σ).s = .error e := by rw [hstep, hst]; rfl
    cases e with
    | ecall =>
      have hsw : (⟨(swapCfg b' σ).s, σ.w, σ.pos, swapMem b' σ.M⟩ : Sys) =
          swapSys b' ⟨σ.s, σ.w, σ.pos, σ.M⟩ := rfl
      obtain ⟨e1, i1⟩ := comm_doSyscall c _ h.sinv
      rcases hd : doSyscall c ⟨σ.s, σ.w, σ.pos, σ.M⟩ with ⟨r, sys⟩
      rw [hd] at e1 i1
      have hd' : ((doSyscall.run c).run).run ⟨(swapCfg b' σ).s, σ.w, σ.pos, swapMem b' σ.M⟩ =
          (r, swapSys b' sys) := by rw [hsw]; exact e1
      have hd0 : ((doSyscall.run c).run).run ⟨σ.s, σ.w, σ.pos, σ.M⟩ = (r, sys) := hd
      cases r with
      | ok u =>
        right
        refine ⟨1, 1, ⟨sys.m, sys.w, sys.pos, sys.mem⟩, _, by omega, by omega,
          Steps.one fun n => ?_, Steps.one fun n => ?_, ⟨⟨i1.ok, i1.mem, i1.pc, i1.base, h.baseD, i1.inBase,
            i1.bounded, i1.hidden⟩, rfl⟩⟩
        · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
          simp only [runIO, hwild, hst, hd0]; rfl
        · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
          simp only [runIO, hw', hst', hd']; rfl
      | error fw =>
        left
        obtain ⟨fin, why⟩ := fw
        refine ⟨sys.w, fin, Done.of_run (why := why) fun n => ?_, Done.of_run (why := why) fun n => ?_⟩
        · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
          simp only [runIO, hwild, hst, hd0]
        · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
          simp only [runIO, hw', hst', hd']; rfl
    | ebreak =>
      left
      refine ⟨σ.w, .signal .SIGTRAP, Done.of_run (why := "ebreak") fun n => ?_,
        Done.of_run (why := "ebreak") fun n => ?_⟩
      · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
        simp only [runIO, hwild, hst]
      · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
        simp only [runIO, hw', hst']
    | misalignedAtomic =>
      left
      refine ⟨σ.w, .signal .SIGBUS, Done.of_run (why := "misaligned atomic") fun n => ?_,
        Done.of_run (why := "misaligned atomic") fun n => ?_⟩
      · show runIO (n + 1) σ.s σ.w c σ.pos σ.M = _
        simp only [runIO, hwild, hst]
      · show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) = _
        simp only [runIO, hw', hst']
    | illegal =>
      left
      have e := fun (n : Nat) => show runIO (n + 1) (swapCfg b' σ).s σ.w c σ.pos (swapMem b' σ.M) =
          runIO (n + 1) σ.s σ.w c σ.pos σ.M by simp only [runIO, hw', hst', hwild, hst, hfe]
      cases hres : runIO 1 σ.s σ.w c σ.pos σ.M with
      | timeout => simp only [runIO, hwild, hst] at hres; split at hres <;> (try split at hres) <;> cases hres
      | done w0 f0 why0 =>
        have : ∀ n, runIO (n + 1) σ.s σ.w c σ.pos σ.M = .done w0 f0 why0 := by
          intro n; rw [← hres]; simp only [runIO, hwild, hst]
        exact ⟨w0, f0, Done.of_run this, Done.of_run fun n => (e n).trans (this n)⟩

end RV64.User.Env.Rel
