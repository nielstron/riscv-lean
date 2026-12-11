import T8SubRun
import T8Base

/-!
# The submission does what `spec` says

As for the baseline up to the first `read(3, buf, 64)` (`R1`). That read: a directory fails with
`EISDIR` (`close`, exit 254, `pathRD`, `pathRDE`); an empty file gives 0 bytes (`close`, exit 0,
`pathRZ`, `pathRZE`); otherwise `n` bytes, and the inner loop (`inner`).

The inner loop head `IH` (`InvI`): the chunk of `n` bytes from offset `o` of the file is in the
buffer (concrete memory, `ρ.mem`), `a1 = buf + v`, `a0 = buf + n`, `s1` the sum of the bytes before
`o + v` (mod `2^64`). One step (`pathX`, the branch `bne a1, a0`): taken, back to the head (`CT`,
`v + 1`); not taken (`v + 1 = n`), to the next `read` (`CTo`), which restarts as the outer head `OH`
(`InvO`, offset `o + n`). From `OH` (`outer`): 0 bytes, `close` and exit `s1 & 255`; `n` bytes, the
inner loop again (`S2`).
-/


namespace RV64.User.Env.SymExec

theorem eval_k_var (Γ : Ref → BitVec 64) (k : BitVec 64) (i : Nat) :
    Term.eval Γ ⟨k, [(.var i, 1#64)]⟩ = k + Γ (.var i) := by
  simp [Term.eval, evalTs]

theorem eval_var_atom (Γ : Ref → BitVec 64) (i j : Nat) :
    Term.eval Γ ⟨0#64, [(.var i, 1#64), (.atom j, 1#64)]⟩ = Γ (.var i) + Γ (.atom j) := by
  simp [Term.eval, evalTs]

theorem andi_ff (x : BitVec 64) : (evalOpImm .andi 0xff x).toNat % 256 = x.toNat % 256 := by
  have e : evalOpImm .andi 0xff x = x &&& 0xff#64 := by
    simp only [evalOpImm, RV64.andi]
    bv_decide
  rw [e, BitVec.toNat_and]
  rw [show (0xff#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end RV64.User.Env.SymExec

namespace Benchmark.Task0008.SubRun

open RV64.User RV64.User.Env RV64.User.Env.SymExec Sibyl


theorem readAt_len (c : List UInt8) (o len : Nat) : (readAt c o len).length = min len (c.length - o) := by
  simp [readAt, List.length_take, List.length_drop]

theorem readAt_getElem (c : List UInt8) (o len j : Nat) (hj : j < (readAt c o len).length) :
    (readAt c o len)[j] = List.getD c (o + j) 0 := by
  have h1 : o + j < c.length := by rw [readAt_len] at hj; omega
  simp only [readAt, List.getElem_take, List.getElem_drop]
  exact List.getElem_eq_getD 0

theorem readAt_ne_nil (c : List UInt8) (o len : Nat) (hl : 0 < len) (h : o < c.length) : readAt c o len ≠ [] := by
  intro e
  have := congrArg List.length e
  rw [readAt_len] at this
  simp at this
  omega

theorem sumB_take_succ' (bs : List UInt8) (o : Nat) (h : o < bs.length) :
    sumB (bs.take (o + 1)) = sumB (bs.take o) + (List.getD bs o 0).toNat := by
  rw [sumB_take_succ _ _ h, List.getElem_eq_getD 0]


theorem gvar (ρ : Env) (ss : SState) (i : Nat) : ss.Γ ρ (.var i) = ρ.var i := rfl

theorem buf_eval (ρ : Env) (vs : List (BitVec 64)) : buf.eval (gam ρ vs) = buf.eval (gam ρ []) :=
  Term.eval_wf0 bufw ρ vs

/-- after a `read` that ended the run: `close`, then `exit_group` -/
theorem close_exit {c : Choices} {P' : Prog} {ρ : Env} {CL EX : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P' ρ CL s w M) (hT' : isEcall P' CL = true)
    (h17 : CL.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)) (h10 : CL.reg 10 = Term.const 3)
    (hr : retOk CL 0 = true) (p : SymPath P' (CL.retK 0) EX) (eT : isEcall P' EX = true)
    (e17 : EX.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group))
    {os : dh_os_state} {fst : fid_state dh_dir_ref dh_file_ref} {fs : dir_heap_state}
    (hos : w.os = openedAt os fst fs) (hdirs : w.dirs = [])
    {o : Observation} (ho : ∀ ρ', Agree ρ ρ' CL.vi.length →
      (⟨view (openedAt os fst fs), w.out, w.err, .exit (((EX.reg 10).eval (EX.Γ ρ')).toNat % 256).toUInt8⟩ :
        Observation) = o) :
    Reaches c s w pos M (Ends c o) := by
  have hsolo : Solo w.os pps3 := by rw [hos]; exact solo3 os fst fs
  refine (Sym.close h (symStep_of_isEcall hT') h17 h10 hr hsolo lookup3 hdirs).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, ρ1, h1, hag⟩
  refine (Sym.path h1 p).mono ?_
  rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
  refine BaseRun.ends_exit h2 eT e17 ?_
  rw [← ho ρ1 hag]
  congr 1
  all_goals exact view_fs (by rw [hos])

/-- the inner loop head, in the chunk of `n` bytes from offset `o` of the file `i`, at byte `v` -/
def InvI (os : dh_os_state) (i : dh_file_ref) (fs : dir_heap_state) (o n v : Nat)
    (s : State) (w : World) (M : Mem) : Prop :=
  ∃ ρ, Sym Q ρ IH s w M ∧ ρ.mem = s.mem ∧
    w.os = openedAt os (atOfs (fst0 (.File_ref_entry i)) (o + n)) fs ∧
    w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧
    o + n ≤ (fileOf fs i).dhf_contents.length ∧ 1 ≤ n ∧ n ≤ 64 ∧ v < n ∧
    (ρ.var 14).toNat = n ∧ (ρ.var 15).toNat = v ∧
    (∀ j < n, s.mem (buf.eval (gam ρ []) + BitVec.ofNat 64 j) =
      (List.getD (fileOf fs i).dhf_contents (o + j) 0).toBitVec) ∧
    (ρ.var 13).toNat = sumB ((fileOf fs i).dhf_contents.take (o + v)) % 2 ^ 64

/-- the outer loop head, at offset `o` of the file `i` -/
def InvO (os : dh_os_state) (i : dh_file_ref) (fs : dir_heap_state) (o : Nat)
    (s : State) (w : World) (M : Mem) : Prop :=
  ∃ ρ, Sym Q ρ OH s w M ∧ w.os = openedAt os (atOfs (fst0 (.File_ref_entry i)) o) fs ∧
    w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧ o ≤ (fileOf fs i).dhf_contents.length ∧
    (ρ.var 18).toNat = sumB ((fileOf fs i).dhf_contents.take o) % 2 ^ 64

theorem ofNat_of_toNat {x : BitVec 64} {v : Nat} (h : x.toNat = v) : x = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- **The inner loop**: from byte `v` of the chunk to its end, then the continuation `K` at the
outer head -/
theorem inner (os : dh_os_state) {i : dh_file_ref} (fs : dir_heap_state) (c : Choices) (o n : Nat)
    (K : ∀ s w pos M, InvO os i fs (o + n) s w M →
      Reaches c s w pos M (Ends c (obsOf os (.File_ref_entry i) fs))) :
    ∀ k v s w pos M, n - v = k → InvI os i fs o n v s w M →
      Reaches c s w pos M (Ends c (obsOf os (.File_ref_entry i) fs)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro v s w pos M hk ⟨ρ, hS, hmem, hos, hout, herr, hdirs, hon, hn1, hn64, hvn, h14, h15, hbuf, hsum⟩
  refine (Sym.path hS pathX).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, h1⟩
  have hv15 := ofNat_of_toNat h15
  have hv14 := ofNat_of_toNat h14
  have e11 : (X.reg 11).eval (X.Γ ρ) = buf.eval (gam ρ []) + 1 + BitVec.ofNat 64 v := by
    rw [x11, Term.eval_plus, SState.Γ, buf_eval]; exact congrArg _ hv15
  have e10 : (X.reg 10).eval (X.Γ ρ) = buf.eval (gam ρ []) + 0 + BitVec.ofNat 64 n := by
    rw [x10, Term.eval_plus, SState.Γ, buf_eval]; exact congrArg _ hv14
  -- the byte the step adds
  have hC : o + v < (fileOf fs i).dhf_contents.length := by omega
  have ea : ∀ ss : SState, ss.defs[0]? = X.defs[0]? → ss.Γ ρ (.atom 0) =
      (List.getD (fileOf fs i).dhf_contents (o + v) 0).toBitVec.setWidth 64 := by
    intro ss hd
    rw [SState.Γ, gam_atom ρ (hd.trans xd0) (by decide)]
    simp only [Def.eval, readLE_one, Term.eval_plus, buf_eval]
    rw [show gam ρ (vals ρ ss.defs) (.var 15) = ρ.var 15 from rfl, hv15]
    rw [show buf.eval (gam ρ []) + 0 = buf.eval (gam ρ []) by simp, hmem, hbuf v hvn]
  by_cases hlast : v + 1 = n
  · -- the end of the chunk: on to the next `read`
    have h1' := h1.addFact fF wfF (by
      show evalBranch .bne ((X.reg 11).eval (X.Γ ρ)) ((X.reg 10).eval (X.Γ ρ)) = false
      rw [e11, e10]
      simp only [evalBranch, bne_eq_false_iff_eq]
      subst hlast
      bv_omega)
    refine (Sym.path h1' pathXF).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    replace h2 : Sym Q ρ CTo s2 _ M2 := h2
    have hR := h2.2.1.rebase 0 hr4 (h2.2.1.envFitsX en4 (by simp)) (h2.2.1.rfFits rf4)
    rw [show Q.restrict ro = Q from Prog.restrict_restrict P ro] at hR
    refine K s2 _ p2 M2 ⟨_, ⟨h2.1, hR, h2.2.2⟩, hos, hout, herr, hdirs, hon, ?_⟩
    rw [rebase_var_of F4s (by decide), eval_var_atom, ea _ CTod0,
      gvar, BitVec.toNat_add, hsum, ← hlast,
      ← Nat.add_assoc, sumB_take_succ' _ _ hC]
    simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    have := (List.getD (fileOf fs i).dhf_contents (o + v) 0).toNat_lt
    rw [Nat.mod_eq_of_lt (a := (List.getD (fileOf fs i).dhf_contents (o + v) 0).toNat) (by omega)]
    omega
  · -- back to the head, at `v + 1`
    have h1' := h1.addFact fT wfT (by
      show evalBranch .bne ((X.reg 11).eval (X.Γ ρ)) ((X.reg 10).eval (X.Γ ρ)) = true
      rw [e11, e10]
      simp only [evalBranch, bne_iff_ne, ne_eq]
      bv_omega)
    refine (Sym.path h1' pathXT).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    replace h2 : Sym Q ρ CT s2 _ M2 := h2
    have e15 : (1 + ρ.var 15).toNat = v + 1 := by
      rw [BitVec.toNat_add, h15, show (1 : BitVec 64).toNat = 1 from rfl]
      omega
    have hR := h2.2.1.rebase 0 hr2 (h2.2.1.envFitsX en2 (by
      intro j hj u vi hl hv
      simp only [List.mem_singleton] at hj
      subst hj
      rw [F2i] at hl
      cases hl
      rw [ivi15] at hv
      cases hv
      rw [eval_k_var]
      show 0 ≤ (1 + ρ.var 15).toNat ∧ (1 + ρ.var 15).toNat ≤ 63 ∧ (1 + ρ.var 15).toNat % 1 = 0
      rw [e15]
      omega)) (h2.2.1.rfFits rf2)
    rw [show Q.restrict ro = Q from Prog.restrict_restrict P ro] at hR
    refine ih (n - (v + 1)) (by omega) (v + 1) s2 _ p2 M2 rfl ⟨_, ⟨h2.1, hR, h2.2.2⟩, rfl, hos, hout, herr,
      hdirs, hon, hn1, hn64, by omega, ?_, ?_, ?_, ?_⟩
    · rw [rebase_var_of F2n (by decide), Term.eval_ofRef]; exact h14
    · rw [rebase_var_of F2i (by decide), eval_k_var]; exact e15
    · intro j hj
      rw [eval_varsBelow bufv (rebase_var F2v (by decide)) [] [], ← buf_eval ρ (vals ρ CT.defs),
        show gam ρ (vals ρ CT.defs) = CT.Γ ρ from rfl, h2.2.1.bufFree CTf (j := j) (by omega), hmem,
        show CT.Γ ρ = gam ρ (vals ρ CT.defs) from rfl, buf_eval]
      exact hbuf j hj
    · rw [rebase_var_of F2s (by decide), eval_var_atom, ea _ CTd0,
        gvar, BitVec.toNat_add, hsum,
        ← Nat.add_assoc, sumB_take_succ' _ _ hC]
      simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
      have := (List.getD (fileOf fs i).dhf_contents (o + v) 0).toNat_lt
      rw [Nat.mod_eq_of_lt (a := (List.getD (fileOf fs i).dhf_contents (o + v) 0).toNat) (by omega)]
      omega

theorem ozcvl : 19 ≤ OZC.vi.length := by decide +kernel

/-- **The outer loop**: the `read` at offset `o` -/
theorem outer (os : dh_os_state) (hops : os.oss_env.env_ops = dir_heap_ops) {i : dh_file_ref}
    (fs : dir_heap_state) (c : Choices) :
    ∀ m o s w pos M, (fileOf fs i).dhf_contents.length - o = m → InvO os i fs o s w M →
      Reaches c s w pos M (Ends c (obsOf os (.File_ref_entry i) fs)) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro o s w pos M hm ⟨ρ, hS, hos, hout, herr, hdirs, hle, hsum⟩
  have hof : OpenFile w.os pps3 3 (.FID 1) (atOfs (fst0 (.File_ref_entry i)) o) i := by
    rw [hos]; exact openedAt_file hops rfl
  refine (Sym.readFile hS (symStep_of_isEcall oT) ook o12 (by decide) or0 hof (readable_atOfs _ o)).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, -, hE, hB⟩
  have hbs : readBytesOf w.os (atOfs (fst0 (.File_ref_entry i)) o) i 64 =
      readAt (fileOf fs i).dhf_contents o 64 := by
    rw [hos]; rfl
  have hos1 : osRead w.os (.FID 1) (atOfs (fst0 (.File_ref_entry i)) o) i 64 =
      openedAt os (atOfs (fst0 (.File_ref_entry i)) (o + (readAt (fileOf fs i).dhf_contents o 64).length)) fs := by
    rw [hos, osRead_openedAt]; rfl
  rw [hbs] at hE hB
  by_cases hend : (fileOf fs i).dhf_contents.length ≤ o
  · -- the end of the file: `close`, exit with the sum
    obtain ⟨ρ1, hZ, hag⟩ := hE (readAt_end _ o 64 hend)
    refine (Sym.path hZ pathOZ).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine close_exit (CL := OZC) (EX := OZE) h2 ozcT ozc17 ozc10 ozcr pathOZE ozeT oze17
      (by rw [hos1, readAt_end _ o 64 hend]) hdirs fun ρ' hag' => ?_
    rw [oze10, Term.eval_ofRef, SState.Γ, gam_atom ρ' ozed0 (by decide)]
    simp only [Def.eval, Term.eval_ofRef]
    rw [andi_ff, show gam ρ' (vals ρ' OZE.defs) (.var 18) = ρ'.var 18 from rfl,
      hag'.2 18 (by have := ozcvl; omega), hag.2 18 (by rw [ohvl]; omega), hsum,
      show o = (fileOf fs i).dhf_contents.length by omega, List.take_length,
      Nat.mod_mod_of_dvd _ (by decide), hout, herr]
    exact congrArg (fun v => (⟨v, [], [], _⟩ : Observation)) (view_fs rfl)
  · -- a chunk: the inner loop
    have hlt : o < (fileOf fs i).dhf_contents.length := by omega
    have hne := readAt_ne_nil _ o 64 (by decide) hlt
    have hl := readAt_len (fileOf fs i).dhf_contents o 64
    obtain ⟨ρ1, hY, hlen, hin, hag⟩ := hB hne
    have hn1 : 1 ≤ (readAt (fileOf fs i).dhf_contents o 64).length := by
      rcases h : (readAt (fileOf fs i).dhf_contents o 64) with _ | ⟨x, xs⟩
      · exact absurd h hne
      · simp
    refine (Sym.path hY pathW).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    replace h2 : Sym Q ρ1 S2 s2 _ M2 := h2
    have hR := h2.2.1.rebase 0 hr3 (h2.2.1.envFitsX en3 (by
      intro j hj u vi hl hv
      simp only [List.mem_singleton] at hj
      subst hj
      rw [F3i] at hl
      cases hl
      rw [ivi15] at hv
      cases hv
      simp)) (h2.2.1.rfFits rf3)
    rw [show Q.restrict ro = Q from Prog.restrict_restrict P ro] at hR
    have hn : (ρ1.var 19).toNat = (readAt (fileOf fs i).dhf_contents o 64).length := by
      rw [← ohvl]; exact hlen
    refine inner os fs c o (readAt (fileOf fs i).dhf_contents o 64).length (fun s w pos M hI => ih _ (by omega) _ s w pos M rfl hI) _ 0 s2 _ p2 M2 rfl
      ⟨_, ⟨h2.1, hR, h2.2.2⟩, rfl, hos1, hout, herr, hdirs, by omega, hn1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [rebase_var_of F3n (by decide), Term.eval_ofRef]; exact hn
    · rw [rebase_var_of F3i (by decide)]; rfl
    · intro j hj
      rw [eval_varsBelow bufv (rebase_var F3v (by decide)) [] [], ← buf_eval ρ1 (vals ρ1 S2.defs),
        show gam ρ1 (vals ρ1 S2.defs) = S2.Γ ρ1 from rfl, h2.2.1.bufByte S2k S2f (j := j) (by omega)
        (by rw [Term.eval_ofRef]; exact hn ▸ hj)]
      rw [show inByte8 (S2.Γ ρ1) j = inByte8 (gam ρ1 []) j from rfl, hin j hj, readAt_getElem]
    · rw [rebase_var_of F3s (by decide), Term.eval_ofRef, gvar,
        hag.2 18 (by rw [ohvl]; omega), hsum, Nat.add_zero]

/-- **From the first `read`**: a directory, an empty file, or the first chunk -/
theorem first (os : dh_os_state) (hops : os.oss_env.env_ops = dir_heap_ops)
    (harch : os.oss_env.env_arch = .ARCH_LINUX) (ent : entry dh_dir_ref dh_file_ref) (fs : dir_heap_state)
    (c : Choices) (ρ : Env) (s : State) (w : World) (pos : Nat) (M : Mem) (hS : Sym P ρ R1 s w M)
    (hos : w.os = openedAt os (atOfs (fst0 ent) 0) fs) (hout : w.out = []) (herr : w.err = [])
    (hdirs : w.dirs = []) :
    Reaches c s w pos M (Ends c (obsOf os ent fs)) := by
  cases ent with
  | Dir_ref_entry d =>
    have hsolo : Solo w.os pps3 := by rw [hos]; exact solo3 _ _ _
    have hfid : fmap_lookup w.os.oss_fid_table (ty_fid.FID 1) = some (atOfs (fst0 (.Dir_ref_entry d)) 0) := by
      rw [hos]; exact lookupFid _ _ _
    refine (Sym.readDir hS (symStep_of_isEcall r1T) r117 r110 r1rD hsolo (by rw [hos]; exact harch) lookup3
      hfid rfl (readable_atOfs _ 0)).trans ?_
    rintro s1 w1 p1 M1 ⟨rfl, ρ1, h1, -⟩
    refine (Sym.path h1 pathRD).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine close_exit (CL := RDC) (EX := RDE) h2 rdcT rdc17 rdc10 rdcr pathRDE rdeT rde17 hos hdirs
      fun ρ' _ => ?_
    rw [rde10, Term.eval_const, hout, herr]
    rfl
  | File_ref_entry i =>
    have hof : OpenFile w.os pps3 3 (.FID 1) (atOfs (fst0 (.File_ref_entry i)) 0) i := by
      rw [hos]; exact openedAt_file hops rfl
    refine (Sym.readFile hS (symStep_of_isEcall r1T) r1ok r112 (by decide) r1r0 hof (readable_atOfs _ 0)).trans ?_
    rintro s1 w1 p1 M1 ⟨rfl, -, hE, hB⟩
    have hbs : readBytesOf w.os (atOfs (fst0 (.File_ref_entry i)) 0) i 64 =
        readAt (fileOf fs i).dhf_contents 0 64 := by
      rw [hos]; rfl
    have hos1 : osRead w.os (.FID 1) (atOfs (fst0 (.File_ref_entry i)) 0) i 64 =
        openedAt os (atOfs (fst0 (.File_ref_entry i)) (0 + (readAt (fileOf fs i).dhf_contents 0 64).length)) fs := by
      rw [hos, osRead_openedAt]; rfl
    rw [hbs] at hE hB
    by_cases hend : (fileOf fs i).dhf_contents.length ≤ 0
    · -- an empty file: `close`, exit 0
      obtain ⟨ρ1, hZ, -⟩ := hE (readAt_end _ 0 64 hend)
      refine (Sym.path hZ pathRZ).trans ?_
      rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
      refine close_exit (CL := RZC) (EX := RZE) h2 rzcT rzc17 rzc10 rzcr pathRZE rzeT rze17
        (by rw [hos1, readAt_end _ 0 64 hend]) hdirs fun ρ' _ => ?_
      have he : (fileOf fs i).dhf_contents = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [rze10, Term.eval_const, hout, herr]
      show _ = (⟨view (opened os (.File_ref_entry i) fs), [], [],
        .exit (sumB (fileOf fs i).dhf_contents % 256).toUInt8⟩ : Observation)
      rw [he]
      exact congrArg (fun v => (⟨v, [], [], _⟩ : Observation)) (view_fs rfl)
    · -- the first chunk
      have hlt : 0 < (fileOf fs i).dhf_contents.length := by omega
      have hne := readAt_ne_nil _ 0 64 (by decide) hlt
      have hl := readAt_len (fileOf fs i).dhf_contents 0 64
      obtain ⟨ρ1, hY, hlen, hin, -⟩ := hB hne
      have hn1 : 1 ≤ (readAt (fileOf fs i).dhf_contents 0 64).length := by
        rcases h : (readAt (fileOf fs i).dhf_contents 0 64) with _ | ⟨x, xs⟩
        · exact absurd h hne
        · simp
      refine (Sym.path hY pathY).trans ?_
      rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
      replace h2 : Sym P ρ1 S1 s2 _ M2 := h2
      have hR := h2.2.1.rebase 0 hr1 (h2.2.1.envFitsX en1 (by
        intro j hj u vi hl hv
        simp only [List.mem_singleton] at hj
        subst hj
        rw [F1i] at hl
        cases hl
        rw [ivi15] at hv
        cases hv
        simp)) (h2.2.1.rfFits rf1)
      have hn : (ρ1.var 11).toNat = (readAt (fileOf fs i).dhf_contents 0 64).length := by
        rw [← r1vl]; exact hlen
      refine inner os fs c 0 (readAt (fileOf fs i).dhf_contents 0 64).length (fun s w pos M hI => outer os hops fs c _ _ s w pos M rfl hI) _ 0 s2 _ p2 M2 rfl
        ⟨_, ⟨h2.1, hR, h2.2.2⟩, rfl, hos1, hout, herr, hdirs, by omega, hn1, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [rebase_var_of F1n (by decide), Term.eval_ofRef]; exact hn
      · rw [rebase_var_of F1i (by decide)]; rfl
      · intro j hj
        rw [eval_varsBelow bufv (rebase_var F1v (by decide)) [] [], ← buf_eval ρ1 (vals ρ1 S1.defs),
        show gam ρ1 (vals ρ1 S1.defs) = S1.Γ ρ1 from rfl, h2.2.1.bufByte S1k S1f (j := j) (by omega)
          (by rw [Term.eval_ofRef]; exact hn ▸ hj)]
        rw [show inByte8 (S1.Γ ρ1) j = inByte8 (gam ρ1 []) j from rfl, hin j hj, readAt_getElem]
      · rw [rebase_var_of F1s (by decide), Term.eval_const]
        rfl

/-! ## The whole run -/

theorem ofInt3 : BitVec.ofInt 64 ((3 : Int)) = (3 : BitVec 64) := rfl

/-- the `openat` failed: two branches on the error, and `exit_group(255)` -/
theorem open_error {c : Choices} {ρ : Env} {s : State} {w : World} {pos : Nat} {M : Mem} {x : BitVec 64}
    (h : Sym P ρ (OP.afterCallIn 18446744073709547521 18446744073709551615) s w M)
    (hx : ρ.var OP.vi.length = x) (hr : 2 ^ 64 - 4095 ≤ x.toNat) :
    Reaches c s w pos M (Ends c ⟨view w.os, w.out, w.err, .exit 255⟩) := by
  refine (Sym.path h pathE).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, h1⟩
  have hv : (EX1.reg 15).eval (EX1.Γ ρ) = x := by
    rw [e15, Term.eval_ofRef, SState.Γ, gam_atom ρ ed1 (by decide)]
    simp only [Def.eval, Term.eval_ofRef, gam]
    rw [show (10 : Nat) = OP.vi.length from ovl.symm, hx, err_addiw hr]
  have h1' := h1.addFact fE1 ewf1 (by
    show evalBranch .blt ((EX1.reg 15).eval (EX1.Γ ρ)) ((Term.const 0).eval (EX1.Γ ρ)) = true
    rw [hv, Term.eval_const]; exact err_blt hr)
  refine (Sym.path h1' pathE2).trans ?_
  rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
  have hv2 : (EX2.reg 10).eval (EX2.Γ ρ) = x := by
    rw [e2r10, Term.eval_ofRef, SState.Γ, gam_atom ρ e2d1 (by decide)]
    simp only [Def.eval, Term.eval_ofRef, gam]
    rw [show (10 : Nat) = OP.vi.length from ovl.symm, hx, err_addiw hr]
  have h2' := h2.addFact fE2 ewf2 (by
    show evalBranch .bltu ((EX2.reg 15).eval (EX2.Γ ρ)) ((EX2.reg 10).eval (EX2.Γ ρ)) = true
    rw [hv2, e2r15, Term.eval_const]; exact err_bltu hr)
  refine (Sym.path h2' pathE3).mono ?_
  rintro s3 w3 p3 M3 ⟨rfl, rfl, h3⟩
  exact BaseRun.ends_exit (ss := EE) h3 eeT ee17 (by rw [ee10, Term.eval_const]; rfl)

/-- **The submission does what `spec` says**, on every valid input and every choice of the
environment: the `open` picks `c.next q` for some `q`. -/
theorem runs (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    ∃ q n, Observe (runImage (Image.ofElfChunks cs csSize) wi c n) = some (spec (os0 wi) (c.next q)) := by
  simp only [runImage_eq]
  apply Reaches.endsQ (f := fun q => spec (os0 wi) (c.next q))
  refine (to_open hlay hseg hwf0 pathA hreset hloop hvi hrf hE pathB tT t17 tav twf pathC hv c).trans ?_
  rintro s w p M ⟨hos, hout, herr, hdirs, ρ, h⟩
  rcases Sym.openat (c := c) (pos := p) h oF with ⟨os', hr, w', why, hd, hos', hout', herr'⟩ | ⟨v, os', hr, pk, R⟩
  · refine Reaches.refl ⟨p, w', _, why, hd, ?_⟩
    rw [hos] at hr
    rw [spec_stop hr, hos', hout', herr', hout, herr]
  rw [hos] at hr
  refine R.trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, rfl⟩
  rcases openRes_ret (os0_init wi) hr with ⟨hneg, hv1, hv2⟩ | ⟨rfl, ent, fs1, rfl⟩
  · -- the `open` failed
    have hx := ofInt_err hv1 hv2
    obtain ⟨ρ1, h1, hx1, -⟩ := Sym.afterCallIn (x := BitVec.ofInt 64 v)
      (w' := { w with os := os', picks := pk }) h oav owf1 owfE ⟨by omega, by omega⟩ rfl
    refine (open_error h1 hx1 hx.1).mono ?_
    intro s2 w2 p2 M2 he
    refine ⟨p, ?_⟩
    rw [spec_error hr hneg]
    simpa [hout, herr] using he
  · -- the `open` returned 3
    obtain ⟨ρ1, h1, -⟩ := Sym.retK (w' := { w with os := opened (os0 wi) ent fs1, picks := pk }) h oK rfl
    rw [← ofInt3] at h1
    refine (Sym.path h1 pathK).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine (first (os0 wi) (os0_ops wi) (os0_arch wi) ent fs1 c ρ1 s2 _ p2 M2 h2 rfl hout herr hdirs).mono ?_
    intro _ _ _ _ he
    exact ⟨p, by rw [spec_opened hr]; exact he⟩

end Benchmark.Task0008.SubRun
