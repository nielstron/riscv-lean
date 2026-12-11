import T8Start

/-!
# The submission's buffer

The submission reads into a buffer `buf` of 64 bytes on the stack. After a `read` the symbolic
memory holds the input block at `buf` (`SState.afterRead`), under writes that do not touch the
buffer (`bufFree`); in the inner loop, the buffer is in the concrete memory and no write of the
loop touches it. `Term.plus`: the addresses `buf + c + v`.
-/

namespace RV64.User.Env.SymExec

/-- `t + c + v` -/
def Term.plus (t : Term) (c : BitVec 64) (v : Nat) : Term := ⟨t.k + c, t.ts ++ [(.var v, 1)]⟩

theorem evalTs_append (Γ : Ref → BitVec 64) (a b : List (Ref × BitVec 64)) :
    evalTs Γ (a ++ b) = evalTs Γ a + evalTs Γ b := by
  induction a with
  | nil => simp [evalTs]
  | cons p a ih => obtain ⟨r, c⟩ := p; simp only [List.cons_append, evalTs, ih]; ac_rfl

theorem Term.eval_plus (Γ : Ref → BitVec 64) (t : Term) (c : BitVec 64) (v : Nat) :
    (t.plus c v).eval Γ = t.eval Γ + c + Γ (.var v) := by
  simp only [Term.plus, Term.eval, evalTs_append, evalTs]
  ac_rfl

/-- no write of `ws` touches the 64 bytes at `buf` -/
def bufFree (vi : List VarInfo) (defs : List Def) (ws : List Wr) (buf : Term) : Bool :=
  ws.all fun w => w.blk.isNone && relOf vi defs w.addr w.n buf 64 == .disjoint

theorem evalMem_append (Γ : Ref → BitVec 64) (m : BitVec 64 → BitVec 8) (a b : List Wr) :
    evalMem Γ m (a ++ b) = evalMem Γ (evalMem Γ m b) a := by
  induction a with
  | nil => rfl
  | cons w a ih => simp only [List.cons_append, evalMem, ih]

theorem evalMem_bufFree {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {ws : List Wr} {buf : Term} (h : bufFree vi defs ws buf = true)
    (m : BitVec 64 → BitVec 8) {j : Nat} (hj : j < 64) :
    evalMem Γ m ws (buf.eval Γ + BitVec.ofNat 64 j) = m (buf.eval Γ + BitVec.ofNat 64 j) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [bufFree, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
    obtain ⟨⟨hk, hr⟩, hws⟩ := h
    have ⟨h1, h2⟩ := relOf_disjoint (Γ := Γ) hb hr
    simp only [evalMem, Wr.layer, hk]
    rw [if_neg, ih hws]
    generalize w.addr.eval Γ = a at h1 h2
    generalize buf.eval Γ = B at h1 h2
    intro hlt
    have : (B + BitVec.ofNat 64 j - a).toNat = 2 ^ 64 - (a - B).toNat + j := by
      rw [show B + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j - (a - B) by bv_omega]
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    omega

/-- the input block of a `read` at `buf`, `len` bytes from input byte 0 -/
theorem blk_layer (Γ : Ref → BitVec 64) (buf len : Term) (m : BitVec 64 → BitVec 8) {j : Nat}
    (hj : j < 64) (hl : j < (len.eval Γ).toNat) :
    Wr.layer Γ ⟨buf, 0, Term.const 0, some (len, Term.const 0)⟩ m (buf.eval Γ + BitVec.ofNat 64 j) =
      inByte8 Γ j := by
  have e : (buf.eval Γ + BitVec.ofNat 64 j - buf.eval Γ).toNat = j := by
    rw [show buf.eval Γ + BitVec.ofNat 64 j - buf.eval Γ = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat]
    omega
  simp only [Wr.layer, e, Term.eval_const]
  rw [if_pos hl]
  simp

/-- the memory of a state with the block of a `read` at `buf` (entry `k`) under writes that do not
touch the buffer -/
theorem Rel.bufByte {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {buf len : Term}
    {k : Nat} (hk : ss.mem[k]? = some ⟨buf, 0, Term.const 0, some (len, Term.const 0)⟩)
    (hf : bufFree ss.vi ss.defs (ss.mem.take k) buf = true) {j : Nat} (hj : j < 64)
    (hl : j < (len.eval (ss.Γ ρ)).toNat) :
    s.mem (buf.eval (ss.Γ ρ) + BitVec.ofNat 64 j) = inByte8 (ss.Γ ρ) j := by
  have hkl : k < ss.mem.length := by
    rcases Nat.lt_or_ge k ss.mem.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hk; cases hk
  rw [h.mem, ← List.take_append_drop k ss.mem, evalMem_append,
    evalMem_bufFree (show BoundsOk ss.vi ss.defs (ss.Γ ρ) from boundsOk ρ ss.vi ss.defs h.env) hf _ hj,
    List.drop_eq_getElem_cons hkl]
  rw [List.getElem?_eq_getElem hkl] at hk
  simp only [Option.some.injEq] at hk
  rw [evalMem, hk]
  exact blk_layer _ _ _ _ hj hl

/-- the memory of a state whose writes do not touch the buffer -/
theorem Rel.bufFree {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {buf : Term}
    (hf : bufFree ss.vi ss.defs ss.mem buf = true) {j : Nat} (hj : j < 64) :
    s.mem (buf.eval (ss.Γ ρ) + BitVec.ofNat 64 j) = ρ.mem (buf.eval (ss.Γ ρ) + BitVec.ofNat 64 j) := by
  rw [h.mem]
  exact evalMem_bufFree (show BoundsOk ss.vi ss.defs (ss.Γ ρ) from boundsOk ρ ss.vi ss.defs h.env) hf _ hj

/-- a variable that a rebase sets -/
theorem rebase_var_of {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} {i : Nat} {u : Term} (hl : lookupF F i = some u) (hi : i < inBase) :
    (ρ.rebase F Γ k m).var i = u.eval Γ := by
  simp only [Env.rebase, hl]
  rw [if_neg (by omega)]

end RV64.User.Env.SymExec
