import CommonStart

/-!
# `write` of a symbolic count (copied from task0006/onewrite `proof/Write.lean`, shared), and the bytes of a buffer

`Reaches.writeN`: `write(1, a1, a2)` where the executor holds the count `a2` as a term (the
framework's `Reaches.writeStdout` wants a constant count). Standard output gets the `a2` bytes of
the machine's memory at `a1`, whatever they are; the symbolic state goes on with `a0 = a2`.

`evalMem_filter`: the bytes of a symbolic memory in a window `[A, A + N)` (`A` a term) are those
of the entries that may touch the window (`Wr.avoidsT`, decided by the ranges of the variables, as
`Wr.avoidsRange` of `Rebase.lean` does for a constant window): the others can be dropped.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- the state after `write(1, a1, a2)`: `a0` is the count -/
def SState.afterWriteN (ss : SState) : SState :=
  { ss.setReg 10 (ss.reg 12) with pc := ss.pc + 4 }

theorem ofInt_toNat (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]

/-- **`write(1, a1, a2)`** with a count the executor holds as a term, at most `K`: standard output
gets the bytes of the memory at `a1`. -/
theorem Reaches.writeN {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {K : Nat}
    (h : Sym P ρ ss s w M) (h1 : w.isStream 1 = true) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_write)) (h10 : ss.reg 10 = Term.const 1)
    (hacc : accessOk P ss.vi ss.defs ss.rf (·.r) (ss.reg 11) K = true)
    (hK : ((ss.reg 12).eval (ss.Γ ρ)).toNat ≤ K)
    (hwf : ss.afterWriteN.wf = true) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os = w.os ∧ w'.err = w.err ∧
      w'.out = w.out ++ (List.range ((ss.reg 12).eval (ss.Γ ρ)).toNat).map (fun i =>
        (s.mem (BitVec.ofNat 64 (((ss.reg 11).eval (ss.Γ ρ)).toNat + i))).toNat.toUInt8) ∧
      Sym P ρ ss.afterWriteN s' w' M') := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst'⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_write := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = 1 := by rw [hrel.regs, h10, Term.eval_const]
  have hfd : ((s.getX 10).setWidth 32).toInt = 1 := by rw [e10]; rfl
  have hb := boundsOk ρ ss.vi ss.defs hrel.env
  have hreg := accessOk_sound hb hrel.rf hacc
  have e11 : s.getX 11 = (ss.reg 11).eval (gam ρ (vals ρ ss.defs)) := hrel.regs 11
  have e12 : s.getX 12 = (ss.reg 12).eval (ss.Γ ρ) := hrel.regs 12
  rw [← e11, ← hrs] at hreg
  have hreg' := inRegions_mono hreg (show (s.getX 12).toNat ≤ K by rw [e12]; exact hK)
  have hsys := doSyscall_write_stdout (c := c) (pos := pos) e17 hfd h1 hreg' hM
  have wp := SState.wf_parts hrel.wf
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst' hsys, rfl, rfl, ?_, ?_⟩
  · show w.out ++ _ = _
    rw [e12, e11]; rfl
  · refine ⟨hrs, ?_, by rw [setX_mem]; exact hM⟩
    apply hrel.next hwf rfl (Grows.refl _) rfl rfl rfl (by show s.pc + 4 = ss.pc + 4; rw [hrel.pc])
    · intro r
      have hΓ : ss.afterWriteN.Γ ρ = ss.Γ ρ := rfl
      rw [hΓ]
      by_cases r10 : r = 10
      · subst r10
        show (s.setX 10 _).getX 10 = _
        rw [State.getX_setX_self _ _ _ (by decide), ofInt_toNat, e12]
        simp only [SState.afterWriteN, SState.reg, SState.setReg, show ¬((10 : BitVec 5) = 0) from by decide,
          if_false]
        have hl32 := wp.len
        simp [List.getD_eq_getElem?_getD, hl32]
      · show (s.setX 10 _).getX r = _
        rw [State.getX_setX_ne _ _ _ _ r10, hrel.regs r]
        have e : ss.afterWriteN.reg r = ss.reg r := by
          simp only [SState.afterWriteN, SState.reg, SState.setReg,
            show ¬((10 : BitVec 5) = 0) from by decide, if_false]
          split
          · rfl
          · have : ¬ (10 = r.toNat) := fun e => r10 (BitVec.eq_of_toNat_eq (by simpa using e.symm))
            simp [List.getD_eq_getElem?_getD, List.getElem?_set, this]
        rw [e]
    · rw [setX_mem, hrel.mem]; rfl

/-! ## The bytes of a window -/

/-- the entry touches no byte of `[A, A + N)` -/
def Wr.avoidsT (vi : List VarInfo) (defs : List Def) (A : Term) (N : Nat) (w : Wr) : Bool :=
  match w.blk with
  | none => relOf vi defs w.addr w.n A N == .disjoint
  | some (len, _) => match natRange vi defs len with
    | some (_, h) => relOf vi defs w.addr h A N == .disjoint
    | none => false

theorem Wr.layer_avoidsT {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) {w : Wr} {A : Term} {N : Nat} (h : w.avoidsT vi defs A N = true)
    (m : BitVec 64 → BitVec 8) {a : BitVec 64} (ha : (a - A.eval Γ).toNat < N) :
    w.layer Γ m a = m a := by
  -- an access of `n` bytes at `addr` that is disjoint from the window misses `a`
  have miss : ∀ n : Nat, relOf vi defs w.addr n A N = .disjoint → n ≤ (a - w.addr.eval Γ).toNat := by
    intro n hr
    have ⟨h1, h2⟩ := relOf_disjoint hb hr
    generalize w.addr.eval Γ = X at *
    generalize A.eval Γ = Y at *
    have := a.isLt
    bv_omega
  unfold Wr.avoidsT at h
  unfold Wr.layer
  split
  · rename_i e
    rw [e] at h
    simp only [beq_iff_eq] at h
    rw [if_neg (by have := miss _ h; omega)]
  · rename_i len off e
    rw [e] at h
    dsimp only at h
    cases hn : natRange vi defs len with
    | none => rw [hn] at h; cases h
    | some p =>
      obtain ⟨l1, h1⟩ := p
      rw [hn] at h
      simp only [beq_iff_eq] at h
      have := miss _ h
      have := (natRange_sound hb hn).2
      rw [if_neg (by omega)]

/-- **The bytes of a window** are those of the entries that may touch it. -/
theorem evalMem_filter {vi : List VarInfo} {defs : List Def} {Γ : Ref → BitVec 64}
    (hb : BoundsOk vi defs Γ) (A : Term) (N : Nat) (m : BitVec 64 → BitVec 8) {a : BitVec 64}
    (ha : (a - A.eval Γ).toNat < N) :
    ∀ ws : List Wr, evalMem Γ m ws a = evalMem Γ m (ws.filter (!·.avoidsT vi defs A N)) a
  | [] => rfl
  | w :: ws => by
    rw [evalMem_cons', List.filter_cons]
    by_cases hw : w.avoidsT vi defs A N = true
    · rw [Wr.layer_avoidsT hb hw _ ha, if_neg (by simp [hw])]
      exact evalMem_filter hb A N m ha ws
    · rw [if_pos (by simpa using hw), evalMem_cons']
      exact Wr.layer_pt w (evalMem_filter hb A N m ha ws)

/-- a byte stored at `A + i` -/
theorem layer_byte (Γ : Ref → BitVec 64) (A : Term) (i : Nat) (v : Term) (m : BitVec 64 → BitVec 8)
    (a : BitVec 64) :
    Wr.layer Γ ⟨A.addK (BitVec.ofNat 64 i), 1, v, none⟩ m a =
      if a = A.eval Γ + BitVec.ofNat 64 i then (v.eval Γ).extractLsb' 0 8 else m a := by
  simp only [Wr.layer, Term.eval_addK]
  by_cases e : a = A.eval Γ + BitVec.ofNat 64 i
  · subst e
    simp
  · rw [if_neg e, if_neg]
    intro hlt
    apply e
    have : (a - (A.eval Γ + BitVec.ofNat 64 i)).toNat = 0 := by omega
    have h0 : a - (A.eval Γ + BitVec.ofNat 64 i) = 0 := BitVec.eq_of_toNat_eq (by simpa using this)
    bv_omega

end RV64.User.Env.SymExec
