import T7Read
import T7Calls

/-!
# The system calls in the symbolic executor's terms

* `Rel.substAv`: a variable no term mentions may be given any value.
* `merge`: after `read(0, &n, 1)` at the end of input (`OPZ`) and after a read of one byte
  (`OPY`), both programs reach their `openat` in states that differ only in the read; both are
  related to one state `N`, where the byte `n` is the low byte of variable `inBase` (input byte 0),
  which is 0 at the end of input.
* `Reaches.openN`, `Reaches.writeFile`, `Reaches.close3`: the three file system calls.
-/

namespace Benchmark.Task0007
open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SymExec SysM

/-! ## Runs that stop with a message

A generated run that stops (at an undecided branch, say) is checked without its message: the kernel
would have to compute the message's text. -/

/-- the steps and the state of a run, without the message -/
def runTo (P : Prog) (k : Nat) (a : SState) : Nat × SState :=
  match symRun P k a with
  | (n, m, _) => (n, m)

theorem symRun_of_runTo {P : Prog} {k n : Nat} {a m : SState} (h : runTo P k a = (n, m)) :
    symRun P k a = (n, m, (symRun P k a).2.2) := by
  unfold runTo at h
  revert h
  cases symRun P k a with
  | mk n' r => cases r with
    | mk m' why => intro h; cases h; rfl

/-! ## Giving an unused variable a value -/

theorem _root_.RV64.User.Env.SymExec.Rel.substAv {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) (F : List (Nat × Term))
    (hav : ss.avoids F = true) (henv : EnvOk (ρ.subst F (ss.Γ ρ)) ss.vi) :
    Rel P (ρ.subst F (ss.Γ ρ)) ss s := by
  simp only [SState.avoids, Bool.and_eq_true, List.all_eq_true] at hav
  obtain ⟨⟨⟨⟨⟨hd, hr⟩, hm⟩, hf⟩, ha⟩, hrf⟩ := hav
  replace hd : ss.defs.all (·.avoids F) = true := List.all_eq_true.mpr hd
  have ev : ∀ t : Term, t.avoids F = true → t.eval (ss.Γ (ρ.subst F (ss.Γ ρ))) = t.eval (ss.Γ ρ) := by
    intro t ht
    simp only [SState.Γ]
    exact Term.eval_avoids' hd ht
  refine ⟨h.wf, henv, h.known, h.pc, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [h.regs r]
    symm
    apply ev
    by_cases r0 : r = 0
    · subst r0; simp [SState.reg, Term.avoids, Term.const]
    simp only [SState.reg, r0, if_false, List.getD_eq_getElem?_getD]
    cases e : ss.regs[r.toNat]? with
    | none => simp [Term.avoids, Term.const]
    | some t => exact hr t (List.mem_of_getElem? e)
  · rw [h.mem]
    have key : ∀ ws : List Wr, (∀ w ∈ ws, (w.addr.avoids F = true ∧ w.val.avoids F = true) ∧
        (match w.blk with
          | none => true
          | some (l, o) => l.avoids F && o.avoids F && F.all (·.1 < inBase)) = true) →
        evalMem (ss.Γ (ρ.subst F (ss.Γ ρ))) (ρ.subst F (ss.Γ ρ)).mem ws = evalMem (ss.Γ ρ) ρ.mem ws := by
      intro ws
      induction ws with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hw
        have h1 := hw w (List.mem_cons_self ..)
        rw [evalMem_cons', evalMem_cons', ih (fun w' h' => hw w' (List.mem_cons_of_mem _ h'))]
        have h2 := h1.2
        apply Wr.layer_eq (w := w) (w' := w) _ (ev _ h1.1.1) rfl (ev _ h1.1.2)
        · cases e : w.blk with
          | none => trivial
          | some p =>
            rw [e] at h2
            simp only [Bool.and_eq_true] at h2
            exact ⟨ev _ h2.1.1, ev _ h2.1.2⟩
        · intro hs i
          cases e : w.blk with
          | none => rw [e] at hs; cases hs
          | some p =>
            rw [e] at h2
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
            simp only [inByte8, SState.Γ, gam, Env.subst]
            rw [lookupF_none (fun q hq => by have := h2.2 q hq; omega)]
    exact (key ss.mem hm).symm
  · intro f hfa
    have := hf f hfa
    rw [ev _ this.1, ev _ this.2]
    exact h.facts f hfa
  · intro t ht
    rw [ev _ (ha t ht)]
    exact h.al t ht
  · intro f hfa
    rw [ev _ (hrf f hfa)]
    exact h.rf f hfa

/-! ## The two reads meet -/

/-- the byte `n` (at `a`) as the low byte of input variable 0 -/
def nW (a : Term) : Wr := ⟨a, 1, Term.ofRef (.var inBase), none⟩

/-- the block a read of one byte at `a` leaves (`SState.afterRead`, variable 10 its length) -/
def nB (a : Term) : Wr := ⟨a, 0, Term.const 0, some (Term.ofRef (.var 10), Term.const 0)⟩

/-- the state at `openat` after either read -/
def mkN (OPY : SState) (a : Term) : SState :=
  { OPY with mem := nW a :: OPY.mem, vi := OPY.vi.set 10 ⟨0, 1, 1⟩ }

/-- what the generated runs check about the two states at `openat` -/
structure MergeOk (P : Prog) (OPZ OPY : SState) (a : Term) (k : Nat) : Prop where
  regs : OPY.regs = OPZ.regs
  defs : OPY.defs = OPZ.defs
  pc : OPY.pc = OPZ.pc
  al : OPY.al = OPZ.al
  rf : OPY.rf = OPZ.rf
  mem : OPY.mem = OPZ.mem.take k ++ nB a :: OPZ.mem.drop k
  facts : OPY.facts = ⟨.bltu, Term.const 1, Term.ofRef (.var 10), false⟩ :: OPZ.facts
  viZ : OPZ.vi[10]? = some ⟨0, 0, 1⟩
  viN : OPY.vi.set 10 ⟨0, 1, 1⟩ = OPZ.vi.set 10 ⟨0, 1, 1⟩
  wfN : (mkN OPY a).wf = true
  avZ : OPZ.avoids [(inBase, Term.const 0)] = true
  viY : OPY.vi[10]? = some ⟨1, 1, 1⟩
  viLen : OPZ.vi.length < inBase
  readZ : (readSym P OPZ.vi OPZ.mem a 1 OPZ.defs).1 = some (Term.const 0)
  readY : readSym P OPY.vi OPY.mem a 1 OPY.defs = (some (Term.ofRef (.atom OPY.defs.length)),
    OPY.defs ++ [.inb (Term.const 0)])
  aw : a.wf OPY.defs.length = true

theorem evalMem_append (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (ws : List Wr) :
    ∀ pre : List Wr, evalMem Γ m (pre ++ ws) = evalMem Γ (evalMem Γ m ws) pre
  | [] => rfl
  | w :: pre => by rw [List.cons_append, evalMem_cons', evalMem_cons', evalMem_append Γ m ws pre]

theorem nW_layer (Γ : Ref → BitVec 64) (a : Term) (m : BitVec 64 → BitVec 8)
    (h : m (a.eval Γ) = (Γ (.var inBase)).setWidth 8) : (nW a).layer Γ m = m := by
  funext b
  simp only [Wr.layer, nW, Term.eval_ofRef]
  split
  · rename_i hb
    obtain rfl : b = a.eval Γ := by bv_omega
    rw [h, show (a.eval Γ - a.eval Γ).toNat = 0 by simp]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  · rfl

theorem nB_layer (Γ : Ref → BitVec 64) (a : Term) (m : BitVec 64 → BitVec 8) (h : Γ (.var 10) = 0) :
    (nB a).layer Γ m = m := by
  funext b
  simp only [Wr.layer, nB, Term.eval_ofRef, h]
  split
  · rename_i hb; simp at hb
  · rfl

theorem EnvOk.set {ρ : Env} {vi : List VarInfo} (h : EnvOk ρ vi) {i lo hi : Nat}
    (h1 : lo ≤ (ρ.var i).toNat) (h2 : (ρ.var i).toNat ≤ hi) : EnvOk ρ (vi.set i ⟨lo, hi, 1⟩) := by
  intro j v hv
  rw [List.getElem?_set] at hv
  split at hv
  · rename_i e
    subst e
    split at hv
    · simp only [Option.some.injEq] at hv; subst hv; exact ⟨h1, h2, Nat.mod_one _⟩
    · cases hv
  · exact h j v hv

/-- the value of the byte at `a` that a read finds -/
theorem byte_of_read {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {a t : Term}
    {d' : List Def} (hr : readSym P ss.vi ss.mem a 1 ss.defs = (some t, d')) (ha : a.wf ss.defs.length) :
    (s.mem (a.eval (ss.Γ ρ))).setWidth 64 = t.eval (gam ρ (vals ρ d')) := by
  have := (readSym_sound h.known h.env ss.mem a 1 ss.defs d' t (SState.wf_parts h.wf).mem ha hr).2.2
  rw [this, readLE_one, ← h.mem']
  rfl

theorem setWidth8_inj {x y : BitVec 8} (h : x.setWidth 64 = y.setWidth 64) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this

theorem merge_Y {P : Prog} {OPZ OPY : SState} {a : Term} {k : Nat} (hok : MergeOk P OPZ OPY a k)
    {ρ : Env} {s : State} {w : World} {M : Mem} (h : Sym P ρ OPY s w M) : Sym P ρ (mkN OPY a) s w M := by
  obtain ⟨hrs, hrel, hM⟩ := h
  refine ⟨hrs, ?_, hM⟩
  have hv10 : (ρ.var 10).toNat = 1 := by
    have := hrel.env 10 _ hok.viY; dsimp only at this; omega
  have hb := byte_of_read hrel hok.readY hok.aw
  rw [Term.eval_ofRef, gam, vals_append] at hb
  simp [vals_length, Def.eval, inByte, inByte8, gam] at hb
  have hb' := setWidth8_inj (by simpa using hb)
  have := hrel.modify (ss' := mkN OPY a) hok.wfN (EnvOk.set hrel.env (i := 10) (lo := 0) (hi := 1) (by omega) (by omega)) rfl rfl rfl rfl rfl
    (fun f hf => hrel.facts f hf) (X := s.mem) (by
      show s.mem = evalMem (OPY.Γ ρ) ρ.mem (nW a :: OPY.mem)
      rw [evalMem_cons', ← hrel.mem, nW_layer]
      rw [hb']; rfl)
  exact this

theorem merge_Z {P : Prog} {OPZ OPY : SState} {a : Term} {k : Nat} (hok : MergeOk P OPZ OPY a k)
    {ρ : Env} {s : State} {w : World} {M : Mem} (h : Sym P ρ OPZ s w M) :
    ∃ ρ', Sym P ρ' (mkN OPY a) s w M ∧ (ρ'.var inBase).setWidth 8 = 0 := by
  obtain ⟨hrs, hrel, hM⟩ := h
  let F : List (Nat × Term) := [(inBase, Term.const 0)]
  have hvar : ∀ i, i ≠ inBase → (ρ.subst F (OPZ.Γ ρ)).var i = ρ.var i := by
    intro i hi; simp [F, Env.subst, lookupF_single, hi]
  have hvb : (ρ.subst F (OPZ.Γ ρ)).var inBase = 0 := by simp [F, Env.subst, lookupF_single]
  have henv : EnvOk (ρ.subst F (OPZ.Γ ρ)) OPZ.vi := by
    intro i v hv
    have hi : i < OPZ.vi.length := by
      rcases Nat.lt_or_ge i OPZ.vi.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hv; cases hv
    have hl := hok.viLen
    rw [hvar i (by omega)]
    exact hrel.env i v hv
  have hrel' := hrel.substAv F hok.avZ henv
  refine ⟨_, ⟨hrs, ?_, hM⟩, by rw [hvb]; rfl⟩
  have hv10 : (ρ.subst F (OPZ.Γ ρ)).var 10 = 0 := by
    have := hrel'.env 10 _ hok.viZ; dsimp only at this
    apply BitVec.eq_of_toNat_eq; show _ = 0; omega
  have hz := hok.readZ
  obtain ⟨t, d', hr⟩ : ∃ t d', readSym P OPZ.vi OPZ.mem a 1 OPZ.defs = (some t, d') ∧ t = Term.const 0 := by
    revert hz; cases readSym P OPZ.vi OPZ.mem a 1 OPZ.defs with
    | mk t d' => intro hz; cases t with
      | none => cases hz
      | some t => exact ⟨t, d', rfl, Option.some.inj hz⟩
  obtain ⟨hr, rfl⟩ := hr
  have hb := byte_of_read hrel' hr (by rw [← hok.defs]; exact hok.aw)
  rw [Term.eval_const] at hb
  have hb' : s.mem (a.eval (OPZ.Γ (ρ.subst F (OPZ.Γ ρ)))) = 0 := setWidth8_inj (by simpa using hb)
  have := hrel'.modify (ss' := mkN OPY a) hok.wfN
    (by show EnvOk _ (OPY.vi.set 10 ⟨0, 1, 1⟩); rw [hok.viN]
        exact EnvOk.set hrel'.env (by rw [hv10]; simp) (by rw [hv10]; simp))
    hok.defs hok.pc hok.regs hok.al hok.rf
    (fun f hf => by
      show evalBranch f.op _ _ = f.res
      change f ∈ OPY.facts at hf
      rw [hok.facts] at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · simp only [SState.Γ] at hv10 ⊢
        simp only [Term.eval_const, Term.eval_ofRef, gam, hv10]; rfl
      · exact hrel'.facts f hf) (X := s.mem) (by
      show s.mem = evalMem (OPZ.Γ (ρ.subst F (OPZ.Γ ρ))) ρ.mem (nW a :: OPY.mem)
      rw [evalMem_cons', hok.mem, evalMem_append, evalMem_cons', nB_layer _ _ _ (by
          simp only [SState.Γ] at hv10 ⊢; simp only [gam, hv10]),
        ← evalMem_append, List.take_append_drop]
      have hm : s.mem = evalMem (OPZ.Γ (ρ.subst F (OPZ.Γ ρ))) ρ.mem OPZ.mem := hrel'.mem
      rw [← hm, nW_layer]
      rw [hb']
      simp only [SState.Γ] at hvb ⊢
      simp only [gam, hvb]; rfl)
  exact this

/-! ## After a call: `a0` a new variable in a range -/

theorem Sym.afterCallIn {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World} {M : Mem}
    (h : Sym P ρ ss s w M) (x : BitVec 64) (lo hi : Nat) (h1 : lo ≤ x.toNat) (h2 : x.toNat ≤ hi)
    (hav : ss.avoids [(ss.vi.length, Term.const 0)] = true) (hwf : ss.afterCall.wf = true)
    (w' : World) (hreg : w'.regions = w.regions) :
    Sym P (ρ.subst [(ss.vi.length, Term.const x)] (ss.Γ ρ)) (ss.afterCallIn lo hi)
      { s.setX 10 x with pc := s.pc + 4 } w' M := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have hr1 := hrel.fresh x (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf
  refine ⟨by rw [hreg]; exact hrs, ?_, by rw [setX_mem]; exact hM⟩
  have := Rel.modify (ss' := ss.afterCallIn lo hi) (X := ({ s.setX 10 x with pc := s.pc + 4 } : State).mem)
    hr1 hwf (EnvOk.tighten hr1.env (by rw [subst_var_self]; exact h1) (by rw [subst_var_self]; exact h2))
    rfl rfl rfl rfl rfl (fun f hf => hr1.facts f hf) hr1.mem
  exact this

theorem subst_var_other (ρ : Env) (v i : Nat) (x : BitVec 64) (Γ : Ref → BitVec 64) (h : i ≠ v) :
    (ρ.subst [(v, Term.const x)] Γ).var i = ρ.var i := by
  simp [Env.subst, lookupF_single, h]

/-! ## `openat` -/

/-- what the generated runs check at the `openat` -/
structure OpenOk (P : Prog) (N : SState) : Prop where
  r17 : N.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_openat)
  r10 : N.reg 10 = Term.const (BitVec.ofInt 64 (-100))
  r11 : N.reg 11 = Term.const 66048
  r12 : N.reg 12 = Term.const 0x8241
  r13 : N.reg 13 = Term.const 0x1a4
  path : (readOut P N.vi N.mem (Term.const 66048) 4 N.defs).map (·.1) =
    some [Term.const 111, Term.const 117, Term.const 116, Term.const 0]
  acc : (List.range 4).all (fun i => SysM.inRegions P.regions (·.r) (66048 + i) 1) = true
  av : N.avoids [(N.vi.length, Term.const 0)] = true
  wf : N.afterCall.wf = true
  len : N.vi.length < inBase

theorem eval_reg_const {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {r : BitVec 5}
    {k : BitVec 64} (hr : ss.reg r = Term.const k) : s.getX r = k := by
  rw [h.regs r, hr, Term.eval_const]

theorem path_bytes {P : Prog} {ρ : Env} {N : SState} {s : State} (h : Rel P ρ N s) (hk : OpenOk P N) :
    ∀ i (hi : i < 4), (s.mem (BitVec.ofNat 64 (66048 + i))).toNat.toUInt8 = outZ[i] := by
  have hp := hk.path
  cases hr : readOut P N.vi N.mem (Term.const 66048) 4 N.defs with
  | none => rw [hr] at hp; cases hp
  | some p =>
    obtain ⟨ts, d'⟩ := p
    rw [hr] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    subst hp
    have wp := SState.wf_parts h.wf
    obtain ⟨_, _, _, he⟩ := readOut_sound h.known h.env wp.mem (by simp [Term.wf, Term.const]) 4 _ d' hr
    intro i hi
    have := he i (by simpa using hi)
    rw [readLE_one, ← h.mem', Term.eval_const] at this
    have e : BitVec.ofNat 64 (66048 + i) = 66048 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [e]
    have h8 := congrArg BitVec.toNat this
    simp only [BitVec.toNat_setWidth] at h8
    have hlt := (s.mem (66048 + BitVec.ofNat 64 i)).isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h8
    rw [← h8]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

theorem fd_of_reg {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {v : Nat}
    (hr : ss.reg 10 = Term.ofRef (.var v)) (hv : ss.vi[v]? = some ⟨3, 3, 1⟩) :
    ((s.getX 10).setWidth 32).toInt = 3 := by
  have := h.env v _ hv
  dsimp only at this
  have e : s.getX 10 = 3 := by
    rw [h.regs, hr, Term.eval_ofRef]
    show ρ.var v = 3
    apply BitVec.eq_of_toNat_eq; show _ = 3; omega
  rw [e]; rfl

/-- **`openat(AT_FDCWD, "out", O_WRONLY|O_CREAT|O_TRUNC, 0644)`** from a state the executor
holds as `N`, on the initial file system `T`: the three outcomes of `openRes`. -/
theorem Reaches.openN {c : Choices} {P : Prog} {ρ : Env} {N : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {T : dir_heap_state} (h : Sym P ρ N s w M) (hs : symStep P N = .ecall)
    (hk : OpenOk P N) (hos : w.os = os0 T) :
    match openRes w.os (c.next pos) with
    | .unsup os' => ∀ fuel, ∃ w' why, runIO (fuel + 1) s w c pos M =
        .done w' (.unsupported LinuxAbi.SYS_openat) why ∧ w'.os = os' ∧ w'.out = w.out ∧ w'.err = w.err
    | .err _ os1 => Reaches c s w pos M (fun s' w' _ M' => (∃ pk, w' = { w with os := os1, picks := pk }) ∧
        ∃ ρ', Sym P ρ' (N.afterCallIn (2 ^ 64 - 4095) (2 ^ 64 - 1)) s' w' M' ∧
          ρ'.var inBase = ρ.var inBase)
    | .ok os1 => (∃ i, OpenFile os1 { ppsC with pps_pid_run_state := .RUNNING } 3 (.FID 1) (fstN i) i) ∧
        Reaches c s w pos M (fun s' w' _ M' => (∃ pk, w' = { w with os := os1, picks := pk }) ∧
        ∃ ρ', Sym P ρ' (N.afterCallIn 3 3) s' w' M' ∧ ρ'.var inBase = ρ.var inBase) := by
  have hS := h
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_openat := by rw [eval_reg_const hrel hk.r17]; rfl
  have hpath : readCString 66048 c ⟨s, w, pos, M⟩ = (.ok (some outPath), ⟨s, w, pos, M⟩) := by
    apply readCString_out
    · intro i hi
      show SysM.inRegions w.regions _ _ _ = true
      rw [hrs]
      have := hk.acc
      simp only [List.all_eq_true, List.mem_range] at this
      exact this i hi
    · intro i hi
      show (M.read _).toNat.toUInt8 = _
      rw [← hM]
      exact path_bytes hrel hk i hi
  have hr := openat_run (c := c) (pos := pos) (M := M) T e17 (eval_reg_const hrel hk.r10)
    (eval_reg_const hrel hk.r11) (eval_reg_const hrel hk.r12) (eval_reg_const hrel hk.r13) hpath hos
  have hne : inBase ≠ N.vi.length := by have := hk.len; omega
  generalize openRes w.os (c.next pos) = r at hr ⊢
  cases r with
  | unsup os' =>
    obtain ⟨σ', why, hsys, h1, h2, h3⟩ := hr
    intro fuel
    exact ⟨σ'.w, why, runIO_ecall_done hw hst hsys, h1, h2, h3⟩
  | err n os1 =>
    obtain ⟨⟨hn0, hn⟩, pk, hsys⟩ := hr
    refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, ⟨pk, rfl⟩, _,
      Sym.afterCallIn hS _ _ _ ?_ ?_ hk.av hk.wf _ rfl, subst_var_other _ _ _ _ _ hne⟩
    · have : (BitVec.ofInt 64 (-(n : Int))).toNat = 2 ^ 64 - n := by
        rw [BitVec.toNat_ofInt]; omega
      rw [this]; omega
    · have : (BitVec.ofInt 64 (-(n : Int))).toNat = 2 ^ 64 - n := by
        rw [BitVec.toNat_ofInt]; omega
      rw [this]; omega
  | ok os1 =>
    obtain ⟨hof, pk, hsys⟩ := hr
    exact ⟨hof, 1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, ⟨pk, rfl⟩, _,
      Sym.afterCallIn hS _ 3 3 (by decide) (by decide) hk.av hk.wf _ rfl, subst_var_other _ _ _ _ _ hne⟩

/-! ## `write(fd, buf, len)` to the open file, with `len` stars at `buf` -/

/-- what the generated runs check at a `write` of up to `K` stars to the file -/
structure WriteOk (P : Prog) (ss : SState) (K v : Nat) : Prop where
  r17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_write)
  r10 : ss.reg 10 = Term.ofRef (.var v)
  vi : ss.vi[v]? = some ⟨3, 3, 1⟩
  K64 : K < 2 ^ 64
  out : (readOut P ss.vi ss.mem (ss.reg 11) K ss.defs).map (·.1) = some (List.replicate K (Term.const 42))
  acc : accessOk P ss.vi ss.defs ss.rf (·.r) (ss.reg 11) K = true
  av : ss.avoids [(ss.vi.length, Term.const 0)] = true
  wf : ss.afterCall.wf = true

theorem Reaches.writeFile {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {K v : Nat} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (hk : WriteOk P ss K v) (hT : WriteTarget w 3) (hcnt : ((ss.reg 12).eval (ss.Γ ρ)).toNat ≤ K) :
    Reaches c s w pos M (fun s' w' _ M' => w' = wWrite w 3 (stars ((ss.reg 12).eval (ss.Γ ρ)).toNat) ∧
      ∃ ρ', Sym P ρ' (ss.afterCallIn 0 K) s' w' M' ∧ ∀ j, j ≠ ss.vi.length → ρ'.var j = ρ.var j) := by
  have hS := h
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_write := by rw [eval_reg_const hrel hk.r17]; rfl
  have e12 : s.getX 12 = (ss.reg 12).eval (ss.Γ ρ) := hrel.regs 12
  have e11 : s.getX 11 = (ss.reg 11).eval (ss.Γ ρ) := hrel.regs 11
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  have hreg := accessOk_sound hb hrel.rf hk.acc
  rw [← hrs] at hreg
  have hreg' : SysM.inRegions w.regions (·.r) (s.getX 11).toNat (s.getX 12).toNat = true := by
    rw [e11, e12]; exact inRegions_mono hreg hcnt
  obtain ⟨p, hsys⟩ := doSyscall_write_file (c := c) (pos := pos) e17 (fd_of_reg hrel hk.r10 hk.vi) hT hreg' hM
  -- the bytes are stars
  have hbytes : ((List.range (s.getX 12).toNat).map fun i =>
      (s.mem (BitVec.ofNat 64 ((s.getX 11).toNat + i))).toNat.toUInt8) = stars ((ss.reg 12).eval (ss.Γ ρ)).toNat := by
    have ho := hk.out
    cases hr : readOut P ss.vi ss.mem (ss.reg 11) K ss.defs with
    | none => rw [hr] at ho; cases ho
    | some q =>
      obtain ⟨ts, d'⟩ := q
      rw [hr] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      subst ho
      have wp := SState.wf_parts hrel.wf
      obtain ⟨_, _, _, he⟩ := readOut_sound hrel.known hrel.env wp.mem (SState.reg_wf hrel.wf 11) K _ d' hr
      rw [← e12]
      apply List.ext_getElem (by simp [stars])
      intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range, stars, List.getElem_replicate, star]
      have := he j (by simp only [List.length_replicate]; rw [e12] at hj1; omega)
      simp only [List.getElem_replicate, Term.eval_const] at this
      rw [readLE_one, ← hrel.mem'] at this
      have e : BitVec.ofNat 64 ((s.getX 11).toNat + j) = (ss.reg 11).eval (gam ρ (vals ρ ss.defs)) + BitVec.ofNat 64 j := by
        rw [← SState.Γ, ← e11]; apply BitVec.eq_of_toNat_eq; simp
      rw [e]
      have h8 := congrArg BitVec.toNat this
      simp only [BitVec.toNat_setWidth] at h8
      have hlt := (s.mem ((ss.reg 11).eval (gam ρ (vals ρ ss.defs)) + BitVec.ofNat 64 j)).isLt
      rw [Nat.mod_eq_of_lt (by omega)] at h8
      rw [← h8]; rfl
  rw [hbytes] at hsys
  have hx : (BitVec.ofInt 64 ((s.getX 12).toNat : Int)).toNat = (s.getX 12).toNat := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s.getX 12).isLt]
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, _,
    Sym.afterCallIn hS _ 0 K (Nat.zero_le _) (by rw [hx, e12]; exact hcnt) hk.av hk.wf _ ?_,
    fun j hj => subst_var_other _ _ _ _ _ hj⟩
  show (wWrite w 3 _).regions = w.regions
  unfold wWrite
  split
  · split
    · rfl
    · split <;> rfl
  · split
    · split <;> rfl
    · rfl

/-! ## `close(fd)` -/

/-- what the generated runs check at a `close` -/
structure CloseOk (ss : SState) (v : Nat) : Prop where
  r17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)
  r10 : ss.reg 10 = Term.ofRef (.var v)
  vi : ss.vi[v]? = some ⟨3, 3, 1⟩
  av : ss.avoids [(ss.vi.length, Term.const 0)] = true
  wf : ss.afterCall.wf = true

theorem Reaches.close3 {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {v : Nat} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall) (hk : CloseOk ss v)
    {pps : PPS} {fid : ty_fid} {fst : FST} {i : dh_file_ref} (hf : OpenFile w.os pps 3 fid fst i)
    (hd : w.dirs.lookup 3 = none) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os.oss_fs_state = w.os.oss_fs_state ∧ w'.out = w.out ∧
      w'.err = w.err ∧ ∃ ρ', Sym P ρ' (ss.afterCallIn 0 0) s' w' M') := by
  have hS := h
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_close := by rw [eval_reg_const hrel hk.r17]; rfl
  obtain ⟨os', hc, hfs⟩ := close_outcomes hf.solo.table hf.solo.running hf.fd
  have hsys := doSyscall_close3 (c := c) (pos := pos) (M := M) e17 (fd_of_reg hrel hk.r10 hk.vi) hd hc
  exact ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, hfs, rfl, rfl, _,
    Sym.afterCallIn hS _ 0 0 (by decide) (by decide) hk.av hk.wf _ rfl⟩

end Benchmark.Task0007
