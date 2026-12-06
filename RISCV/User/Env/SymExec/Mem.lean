import RISCV.User.Env.SymExec.Range

/-!
# Symbolic memory

The memory of a symbolic state is the memory before the run (`Env.mem`) under a list of writes,
newest first (`evalMem`). A load is resolved against the writes (`readSym`): for each write, from
the newest, the executor decides with `relOf` whether the load lies inside it (the loaded value
is then bits of the stored term), does not touch it (look further), or overlaps it partly (read
byte by byte). Below all writes, a load at a constant address in the program's image is a
constant (`Prog.byte`); any other load is an atom `Def.load`.

Atoms are created by `alloc`, which appends the definition to the list of definitions (or
computes a constant). Every function here passes that list along explicitly.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- A write of the low `n` bytes of `val` at `addr`; or, when `blk = some (len, off)`, a read of
the input: the `len` bytes at `addr` are input bytes `off`, `off + 1`, … (`n`, `val` unused). -/
structure Wr where
  addr : Term
  n : Nat
  val : Term
  blk : Option (Term × Term)
  deriving DecidableEq, Repr

/-- the memory `m` with the entry `w` on top -/
def Wr.layer (Γ : Ref → BitVec 64) (w : Wr) (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 := fun b =>
  match w.blk with
  | none =>
    if (b - w.addr.eval Γ).toNat < w.n then (w.val.eval Γ).extractLsb' (8 * (b - w.addr.eval Γ).toNat) 8
    else m b
  | some (len, off) =>
    if (b - w.addr.eval Γ).toNat < (len.eval Γ).toNat then
      inByte8 Γ ((off.eval Γ).toNat + (b - w.addr.eval Γ).toNat)
    else m b

def evalMem (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) : List Wr → BitVec 64 → BitVec 8
  | [] => m
  | w :: ws => w.layer Γ (evalMem Γ m ws)

/-- the input blocks `b` under `Γ` and `b'` under `Γ'` have the same values -/
def BlkEq (Γ Γ' : Ref → BitVec 64) : Option (Term × Term) → Option (Term × Term) → Prop
  | none, none => True
  | some (l, o), some (l', o') => l.eval Γ = l'.eval Γ' ∧ o.eval Γ = o'.eval Γ'
  | _, _ => False

theorem Wr.layer_eq {Γ Γ' : Ref → BitVec 64} {w w' : Wr} (m : BitVec 64 → BitVec 8)
    (ha : w.addr.eval Γ = w'.addr.eval Γ') (hn : w.n = w'.n) (hv : w.val.eval Γ = w'.val.eval Γ')
    (hb : BlkEq Γ Γ' w.blk w'.blk) (hi : w.blk.isSome → ∀ i, inByte8 Γ i = inByte8 Γ' i) :
    w.layer Γ m = w'.layer Γ' m := by
  funext b
  unfold Wr.layer
  cases hw : w.blk with
  | none =>
    cases hw' : w'.blk with
    | none => simp only [ha, hn, hv]
    | some p => rw [hw, hw'] at hb; exact hb.elim
  | some p =>
    obtain ⟨l, o⟩ := p
    cases hw' : w'.blk with
    | none => rw [hw, hw'] at hb; exact hb.elim
    | some p' =>
      obtain ⟨l', o'⟩ := p'
      rw [hw, hw'] at hb
      simp only [BlkEq] at hb
      simp only [ha, hb.1, hb.2, hi (by simp [hw])]

/-- The layer of `w` is the same under `Γ` and `Γ'` when they agree on its terms and on the
input bytes. -/
theorem Wr.layer_congr {Γ Γ' : Ref → BitVec 64} (w : Wr) (m : BitVec 64 → BitVec 8)
    (ha : w.addr.eval Γ = w.addr.eval Γ') (hv : w.val.eval Γ = w.val.eval Γ')
    (hb : ∀ len off, w.blk = some (len, off) → len.eval Γ = len.eval Γ' ∧ off.eval Γ = off.eval Γ')
    (hi : ∀ i, inByte8 Γ i = inByte8 Γ' i) : w.layer Γ m = w.layer Γ' m := by
  funext b
  unfold Wr.layer
  split
  · rw [ha, hv]
  · rename_i len off e
    rw [ha, (hb len off e).1, (hb len off e).2, hi]

def Wr.blkWf (N : Nat) (w : Wr) : Bool := match w.blk with
  | none => true
  | some (len, off) => len.wf N && off.wf N

def Wr.wf (N : Nat) (w : Wr) : Bool := w.addr.wf N && w.val.wf N && w.n ≤ 8 && w.blkWf N

/-- What the program's image says the memory held before the run, where it says anything, and
the mapped regions. -/
structure Prog where
  byte : Nat → Option UInt8
  regions : List Region

def Known (P : Prog) (m : BitVec 64 → BitVec 8) : Prop :=
  ∀ (a : BitVec 64) (v : UInt8), P.byte a.toNat = some v → m a = v.toBitVec

/-! ## Comparing two accesses -/

inductive Overlap
  /-- the first access lies inside the second, this many bytes after its start -/
  | inside (d : Nat)
  | disjoint
  | part
  | unknown
  deriving DecidableEq, Repr

/-- How the access of `n` bytes at `a` relates to the access of `m` bytes at `b`. -/
def relOf (vi : List VarInfo) (defs : List Def) (a : Term) (n : Nat) (b : Term) (m : Nat) : Overlap :=
  let d := a.sub b
  match d.asConst with
  | some dk =>
    if dk.toNat + n ≤ m then .inside dk.toNat
    else if m ≤ dk.toNat ∧ dk.toNat + n ≤ 2 ^ 64 then .disjoint else .part
  | none =>
    let R := termRange vi defs d
    let q := R.1 / 2 ^ 64
    if R.2 < (q + 1) * 2 ^ 64 ∧ (m : Int) ≤ R.1 - q * 2 ^ 64 ∧ R.2 - q * 2 ^ 64 + n ≤ 2 ^ 64 then
      .disjoint
    else .unknown

theorem relOf_inside {vi : List VarInfo} {defs : List Def} {a b : Term} {n m dn : Nat}
    (Γ : Ref → BitVec 64) (h : relOf vi defs a n b m = .inside dn) :
    (a.eval Γ - b.eval Γ).toNat = dn ∧ dn + n ≤ m := by
  unfold relOf at h
  dsimp only at h
  split at h
  · rename_i dk hk
    have e := Term.eval_of_asConst hk Γ
    simp only [Term.eval_sub] at e
    split at h
    · cases h; exact ⟨by rw [e], by assumption⟩
    · split at h <;> cases h
  · split at h <;> cases h

theorem relOf_disjoint {vi : List VarInfo} {defs : List Def} {a b : Term} {n m : Nat}
    {Γ : Ref → BitVec 64} (hb : BoundsOk vi defs Γ) (h : relOf vi defs a n b m = .disjoint) :
    m ≤ (a.eval Γ - b.eval Γ).toNat ∧ (a.eval Γ - b.eval Γ).toNat + n ≤ 2 ^ 64 := by
  unfold relOf at h
  dsimp only at h
  split at h
  · rename_i dk hk
    have e := Term.eval_of_asConst hk Γ
    simp only [Term.eval_sub] at e
    rw [e]
    split at h
    · cases h
    · split at h
      · assumption
      · cases h
  · split at h
    · rename_i hc
      have hr := termRange_sound hb (a.sub b)
      have ht := toNat_eval Γ (a.sub b)
      simp only [Term.eval_sub] at ht
      generalize (termRange vi defs (a.sub b)).1 = L at *
      generalize (termRange vi defs (a.sub b)).2 = H at *
      generalize (a.sub b).ival Γ = I at *
      have hlt := (a.eval Γ - b.eval Γ).isLt
      generalize (a.eval Γ - b.eval Γ).toNat = x at *
      have hq1 : L / 2 ^ 64 * 2 ^ 64 ≤ L := Int.ediv_mul_le L (by decide)
      have hq2 : L < (L / 2 ^ 64 + 1) * 2 ^ 64 := by
        have := Int.lt_ediv_add_one_mul_self L (b := 2 ^ 64) (by decide)
        rw [Int.add_mul, Int.one_mul] at this ⊢; omega
      generalize L / 2 ^ 64 = q at *
      omega
    · cases h

/-! ## Reading through the writes -/

theorem readLE_succ (m : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) :
    readLE m a (n + 1) = readLE m a n + ((m (a + BitVec.ofNat 64 n)).setWidth 64 <<< (8 * n)) := rfl

theorem readLE_congr {m m' : BitVec 64 → BitVec 8} {a : BitVec 64} :
    ∀ n, (∀ i < n, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) → readLE m a n = readLE m' a n
  | 0, _ => rfl
  | n + 1, h => by
    rw [readLE_succ, readLE_succ, readLE_congr n (fun i hi => h i (by omega)), h n (by omega)]

/-- Bytes of `v` from byte `d` on, read as `n` bytes. -/
theorem readLE_of_bytes {m : BitVec 64 → BitVec 8} {a v : BitVec 64} {d : Nat} :
    ∀ n, d + n ≤ 8 → (∀ i < n, m (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * (d + i)) 8) →
      readLE m a n = ((v >>> (8 * d)).setWidth (8 * n)).setWidth 64
  | 0, _, _ => by apply BitVec.eq_of_toNat_eq; simp [readLE, Nat.mod_one]
  | n + 1, hn, h => by
    rw [readLE_succ, readLE_of_bytes n (by omega) (fun i hi => h i (by omega)), h n (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have hv := v.isLt
    generalize v.toNat = V at *
    have e1 : V / 2 ^ (8 * (d + n)) = V / 2 ^ (8 * d) / 2 ^ (8 * n) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [e1]
    generalize V / 2 ^ (8 * d) = W
    have p1 : 2 ^ (8 * n) * 2 ^ 8 = 2 ^ (8 * (n + 1)) := by rw [← Nat.pow_add]; congr 1
    have p2 : 2 ^ (8 * (n + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have p3 : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have hm := @Nat.mod_mul (2 ^ (8 * n)) (2 ^ 8) W
    rw [p1] at hm
    have a1 : W % 2 ^ (8 * n) < 2 ^ (8 * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have a2 : W / 2 ^ (8 * n) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    have a3 : W % 2 ^ (8 * (n + 1)) < 2 ^ (8 * (n + 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have a4 : W / 2 ^ (8 * n) % 2 ^ 8 * 2 ^ (8 * n) ≤ (2 ^ 8 - 1) * 2 ^ (8 * n) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mod_eq_of_lt (a := W % 2 ^ (8 * n)) (by omega),
      Nat.mod_eq_of_lt (a := W / 2 ^ (8 * n) % 2 ^ 8) (by omega),
      Nat.mod_eq_of_lt (a := W % 2 ^ (8 * (n + 1))) (by omega),
      Nat.mod_eq_of_lt (a := W / 2 ^ (8 * n) % 2 ^ 8 * 2 ^ (8 * n)) (by omega)]
    rw [Nat.mul_comm (2 ^ (8 * n))] at hm
    rw [Nat.mod_eq_of_lt (by omega), hm]

theorem readLE_cons_disjoint {Γ : Ref → BitVec 64} {m : BitVec 64 → BitVec 8} {w : Wr} {ws : List Wr}
    {a : BitVec 64} {n : Nat} (hk : w.blk = none) (h1 : w.n ≤ (a - w.addr.eval Γ).toNat)
    (h2 : (a - w.addr.eval Γ).toNat + n ≤ 2 ^ 64) :
    readLE (evalMem Γ m (w :: ws)) a n = readLE (evalMem Γ m ws) a n := by
  apply readLE_congr
  intro i hi
  simp only [evalMem, Wr.layer, hk]
  rw [if_neg]
  have e : (a + BitVec.ofNat 64 i - w.addr.eval Γ).toNat = (a - w.addr.eval Γ).toNat + i := by
    have : a + BitVec.ofNat 64 i - w.addr.eval Γ = (a - w.addr.eval Γ) + BitVec.ofNat 64 i := by grind
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem readLE_cons_inside {Γ : Ref → BitVec 64} {m : BitVec 64 → BitVec 8} {w : Wr} {ws : List Wr}
    {a : BitVec 64} {n d : Nat} (hk : w.blk = none) (hd : (a - w.addr.eval Γ).toNat = d) (hn : d + n ≤ w.n)
    (hw : w.n ≤ 8) :
    readLE (evalMem Γ m (w :: ws)) a n = (((w.val.eval Γ) >>> (8 * d)).setWidth (8 * n)).setWidth 64 := by
  apply readLE_of_bytes n (by omega)
  intro i hi
  simp only [evalMem, Wr.layer, hk]
  have e : (a + BitVec.ofNat 64 i - w.addr.eval Γ).toNat = d + i := by
    have : a + BitVec.ofNat 64 i - w.addr.eval Γ = (a - w.addr.eval Γ) + BitVec.ofNat 64 i := by grind
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), hd,
      Nat.mod_eq_of_lt (by omega)]
  rw [if_pos (by omega), e]

/-! ## Constants from the image -/

def knownLE (P : Prog) (c : BitVec 64) : Nat → Option (BitVec 64)
  | 0 => some 0
  | n + 1 => do
    let lo ← knownLE P c n
    let b ← P.byte (c + BitVec.ofNat 64 n).toNat
    pure (lo + (b.toBitVec.setWidth 64 <<< (8 * n)))

theorem knownLE_sound {P : Prog} {m : BitVec 64 → BitVec 8} (hk : Known P m) (c : BitVec 64) :
    ∀ n v, knownLE P c n = some v → readLE m c n = v
  | 0, v, h => by cases h; rfl
  | n + 1, v, h => by
    simp only [knownLE, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨lo, hlo, b, hb, rfl⟩ := h
    rw [readLE_succ, knownLE_sound hk c n lo hlo, hk _ _ hb]

/-! ## Atoms -/

/-- `d` as a term: its value if it is constant, else a new atom. -/
def alloc (d : Def) (defs : List Def) : Term × List Def :=
  match d.evalConst with
  | some v => (Term.const v, defs)
  | none => (Term.ofRef (.atom defs.length), defs ++ [d])

/-- `defs'` extends `defs`. -/
def Grows (defs defs' : List Def) : Prop := ∃ ex, defs' = defs ++ ex

theorem Grows.refl (defs : List Def) : Grows defs defs := ⟨[], by simp⟩
theorem Grows.trans {a b c : List Def} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  obtain ⟨x, rfl⟩ := h1; obtain ⟨y, rfl⟩ := h2; exact ⟨x ++ y, by simp⟩
theorem Grows.le {a b : List Def} (h : Grows a b) : a.length ≤ b.length := by
  obtain ⟨x, rfl⟩ := h; simp

theorem vals_grows (ρ : Env) {defs defs' : List Def} (h : Grows defs defs') :
    ∃ zs, vals ρ defs' = vals ρ defs ++ zs := by
  obtain ⟨ex, rfl⟩ := h
  have : ∀ (ex : List Def) (vs : List (BitVec 64)),
      ∃ zs, ex.foldl (fun vs d => vs ++ [d.eval (gam ρ vs) ρ.mem]) vs = vs ++ zs := by
    intro ex
    induction ex with
    | nil => intro vs; exact ⟨[], by simp⟩
    | cons d ex ih =>
      intro vs
      obtain ⟨zs, hz⟩ := ih (vs ++ [d.eval (gam ρ vs) ρ.mem])
      exact ⟨[d.eval (gam ρ vs) ρ.mem] ++ zs, by simp [hz]⟩
  obtain ⟨zs, hz⟩ := this ex (vals ρ defs)
  exact ⟨zs, by simp only [vals, List.foldl_append] at hz ⊢; exact hz⟩

theorem Term.eval_grows (ρ : Env) {defs defs' : List Def} (h : Grows defs defs') {t : Term}
    (ht : t.wf defs.length) : t.eval (gam ρ (vals ρ defs')) = t.eval (gam ρ (vals ρ defs)) := by
  obtain ⟨zs, hz⟩ := vals_grows ρ h
  rw [hz]
  exact Term.eval_append ρ _ zs (by rw [vals_length]; exact ht)

theorem evalMem_grows (ρ : Env) {defs defs' : List Def} (h : Grows defs defs') :
    ∀ ws : List Wr, (∀ w ∈ ws, w.wf defs.length) →
      evalMem (gam ρ (vals ρ defs')) ρ.mem ws = evalMem (gam ρ (vals ρ defs)) ρ.mem ws
  | [], _ => rfl
  | w :: ws, hw => by
    have h1 := hw w (List.mem_cons_self ..)
    simp only [Wr.wf, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [evalMem, evalMem_grows ρ h ws (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw'))]
    apply Wr.layer_congr _ _ (Term.eval_grows ρ h h1.1.1.1) (Term.eval_grows ρ h h1.1.1.2)
    · intro len off e
      have h2 := h1.2
      simp only [Wr.blkWf, e, Bool.and_eq_true] at h2
      exact ⟨Term.eval_grows ρ h h2.1, Term.eval_grows ρ h h2.2⟩
    · intro i; rfl

theorem alloc_sound (ρ : Env) {d : Def} {defs defs' : List Def} {t : Term}
    (h : alloc d defs = (t, defs')) (hd : d.wf defs.length) :
    Grows defs defs' ∧ t.wf defs'.length ∧
      t.eval (gam ρ (vals ρ defs')) = d.eval (gam ρ (vals ρ defs)) ρ.mem := by
  unfold alloc at h
  split at h
  · rename_i v hv
    cases h
    refine ⟨Grows.refl _, by simp [Term.const, Term.wf], ?_⟩
    rw [Term.eval_const, Def.evalConst_eq hv]
  · cases h
    refine ⟨⟨[d], rfl⟩, by simp [Term.ofRef, Term.wf, Ref.wf], ?_⟩
    rw [Term.eval_ofRef, vals_append]
    simp only [gam, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [vals_length]; exact Nat.le_refl _)]
    simp [vals_length]

/-- The term's value lies in `[0, 2^b)`. -/
def below (vi : List VarInfo) (defs : List Def) (t : Term) (b : Nat) : Bool :=
  let R := termRange vi defs t
  decide (0 ≤ R.1 ∧ R.2 < 2 ^ b)

/-- The term's value lies in `[-2^31, 2^31)` (modulo `2^64`). -/
def fits32 (vi : List VarInfo) (defs : List Def) (t : Term) : Bool :=
  let R := termRange vi defs t
  decide (-2 ^ 31 ≤ R.1 ∧ R.2 < 2 ^ 31)

/-- A definition whose value is a linear term, by the ranges: extending or truncating a value that
fits, 32-bit arithmetic that does not overflow. -/
def simplify (vi : List VarInfo) (defs : List Def) : Def → Option Term
  | .extract 0 bits a => if bits ≤ 64 && below vi defs a bits then some a else none
  | .sext bits a => if 0 < bits && bits ≤ 64 && below vi defs a (bits - 1) then some a else none
  | .opImm .addiw imm a =>
    let t := a.addK (imm.signExtend 64)
    if fits32 vi defs t then some t else none
  | .op .addw a b => let t := a.add b; if fits32 vi defs t then some t else none
  | .op .subw a b => let t := a.sub b; if fits32 vi defs t then some t else none
  | _ => none

/-- `alloc`, with the simplifications of `simplify`. -/
def allocS (vi : List VarInfo) (d : Def) (defs : List Def) : Term × List Def :=
  match simplify vi defs d with
  | some t => (t, defs)
  | none => alloc d defs


/-! ### Soundness of the simplifications -/

theorem below_sound {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {t : Term} {b : Nat} (hb64 : b ≤ 64) (h : below vi defs t b) :
    (t.eval Γ).toNat < 2 ^ b := by
  simp only [below, decide_eq_true_eq] at h
  have hr := termRange_sound hb t
  have p : 2 ^ b ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb64
  have q : ((2 ^ b : Nat) : Int) = (2 : Int) ^ b := Int.natCast_pow 2 b
  have e := toNat_eval_of_range hr h.1 (by omega)
  omega

theorem setWidth_setWidth_of_lt {x : BitVec 64} {k : Nat} (h : x.toNat < 2 ^ k) :
    (x.setWidth k).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.isLt]

theorem signExtend_setWidth_of_lt {x : BitVec 64} {k : Nat} (hk : 0 < k) (h : x.toNat < 2 ^ (k - 1)) :
    (x.setWidth k).signExtend 64 = x := by
  have hk' : x.toNat < 2 ^ k := by
    have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false, setWidth_setWidth_of_lt hk']
  rw [BitVec.msb_eq_decide, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk']
  simp; omega

theorem sext32_low {x : BitVec 64} (h : x.toNat < 2 ^ 31) : (x.extractLsb' 0 32).signExtend 64 = x := by
  have e : x.extractLsb' 0 32 = x.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
  rw [e]; exact signExtend_setWidth_of_lt (by decide) h

theorem sext_setWidth32_fits {x : BitVec 64} (h : x.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ x.toNat) :
    (x.setWidth 32).signExtend 64 = x := by
  rcases h with h | h
  · exact signExtend_setWidth_of_lt (by decide) h
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hl := x.isLt
    have hm : x.toNat % 2 ^ 32 = x.toNat - (2 ^ 64 - 2 ^ 32) := by omega
    rw [hm, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos (by simp only [decide_eq_true_eq]; omega)]
    omega

theorem sext32_fits {x : BitVec 64} (h : x.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ x.toNat) :
    (x.extractLsb' 0 32).signExtend 64 = x := by
  have e : x.extractLsb' 0 32 = x.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
  rw [e]; exact sext_setWidth32_fits h

theorem fits32_sound {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {t : Term} (h : fits32 vi defs t = true) :
    (t.eval Γ).toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ (t.eval Γ).toNat := by
  simp only [fits32, decide_eq_true_eq] at h
  have hr := termRange_sound hb t
  have e := toNat_eval Γ t
  have hl := (t.eval Γ).isLt
  generalize t.ival Γ = I at *
  generalize termRange vi defs t = R at *
  generalize (t.eval Γ).toNat = x at *
  omega

theorem extractLsb'_sub32 (x y : BitVec 64) :
    (x - y).extractLsb' 0 32 = x.extractLsb' 0 32 - y.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_sub, Nat.shiftRight_zero]
  have := x.isLt; have := y.isLt
  omega

theorem simplify_sound {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) (m : BitVec 64 → BitVec 8) {d : Def} {t : Term}
    (h : simplify vi defs d = some t) : t.eval Γ = d.eval Γ m := by
  unfold simplify at h
  dsimp only at h
  split at h
  · rename_i bits a
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      have := below_sound hb hc.1 hc.2
      simp only [Def.eval, BitVec.ushiftRight_zero]
      rw [setWidth_setWidth_of_lt this]
    · cases h
  · rename_i bits a
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      have := below_sound hb (by omega) hc.2
      simp only [Def.eval]
      rw [signExtend_setWidth_of_lt hc.1.1 this]
    · cases h
  · rename_i imm a
    split at h
    · rename_i hc
      cases h
      have := fits32_sound hb hc
      simp only [Def.eval, evalOpImm, RV64.addiw, Term.eval_addK] at this ⊢
      rw [show BitVec.signExtend 64 imm + Term.eval Γ a = Term.eval Γ a + BitVec.signExtend 64 imm by
        grind]
      exact (sext_setWidth32_fits this).symm
    · cases h
  · rename_i a b
    split at h
    · rename_i hc
      cases h
      have := fits32_sound hb hc
      simp only [Term.eval_add] at this
      simp only [Def.eval, evalOp, RV64.addw, Term.eval_add, BitVec.add_eq]
      rw [← BitVec.extractLsb'_add (by decide), sext32_fits this]
    · cases h
  · rename_i a b
    split at h
    · rename_i hc
      cases h
      have := fits32_sound hb hc
      simp only [Term.eval_sub] at this
      simp only [Def.eval, evalOp, RV64.subw, Term.eval_sub, BitVec.sub_eq]
      rw [← extractLsb'_sub32, sext32_fits this]
    · cases h
  · cases h

theorem simplify_wf {vi : List VarInfo} {defs : List Def} {d : Def} {t : Term} {N : Nat}
    (hd : d.wf N) (h : simplify vi defs d = some t) : t.wf N := by
  unfold simplify at h
  dsimp only at h
  split at h <;> (try split at h) <;> (try cases h)
  all_goals simp only [Def.wf, Def.args, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at hd
  all_goals first
    | assumption
    | exact Term.wf_addK _ hd
    | exact Term.wf_add hd.1 hd.2
    | exact Term.wf_sub hd.1 hd.2

theorem allocS_sound (ρ : Env) {vi : List VarInfo} (henv : EnvOk ρ vi) {d : Def} {defs defs' : List Def}
    {t : Term} (h : allocS vi d defs = (t, defs')) (hd : d.wf defs.length) :
    Grows defs defs' ∧ t.wf defs'.length ∧
      t.eval (gam ρ (vals ρ defs')) = d.eval (gam ρ (vals ρ defs)) ρ.mem := by
  unfold allocS at h
  split at h
  · rename_i t' ht
    cases h
    exact ⟨Grows.refl _, simplify_wf hd ht, simplify_sound (boundsOk ρ vi defs henv) ρ.mem ht⟩
  · exact alloc_sound ρ h hd

end RV64.User.Env.SymExec
