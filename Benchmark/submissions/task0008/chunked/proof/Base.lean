import T8BaseRun
import T8Calls

/-!
# The baseline does what `spec` says

After the `openat` (`Sym.openat`): if it left the modeled scope, so does the run; if it failed, the
baseline exits with 255 (`pathE`, two branches on the error, `pathE3`); if it returned 3, the
baseline reaches its first `read(3, &c, 1)` (`R1`), which restarts as the loop head `H`.

The loop (`loop`): at the head, `c` reads byte `o` of the file and the byte `s` at `aS` holds the
sum of the bytes before it (low 8 bits); `ρ.mem` is the memory of the state. A read of one byte
leads back to the head (`pathY`, `CT`), restarted with `o + 1`, the sum updated
(`readSym … aS` in `CT`: `extract 0 8 (s + c)`); at the end of the file, the read returns 0 and the
baseline closes the file and exits with `s` (`pathZ`, `pathZE`). A directory fails with `EISDIR`;
the baseline closes it and exits with 254 (`pathD`, `pathDE`).
-/

namespace RV64.User.Env

open Sibyl

/-- what a run observes after the `open` returned 3 on the entry `ent`, with file system `fs` -/
def obsOf (os : dh_os_state) (ent : entry dh_dir_ref dh_file_ref) (fs : dir_heap_state) : Observation :=
  match ent with
  | .File_ref_entry i => ⟨view (opened os ent fs), [], [], .exit (sumB (fileOf fs i).dhf_contents % 256).toUInt8⟩
  | .Dir_ref_entry _ => ⟨view (opened os ent fs), [], [], .exit 254⟩

theorem spec_opened {os : dh_os_state} {k : Nat} {ent : entry dh_dir_ref dh_file_ref} {fs : dir_heap_state}
    (h : openRes os k = .ret 3 (opened os ent fs)) : spec os k = obsOf os ent fs := by
  unfold spec
  rw [h]
  simp only [show ¬ ((3 : Int) < 0) by decide, if_false]
  rw [show fmap_lookup (opened os ent fs).oss_fid_table (.FID 1) = some (fst0 ent) from lookupFid os (fst0 ent) fs]
  cases ent <;> rfl

theorem spec_error {os : dh_os_state} {k : Nat} {v : Int} {os1 : dh_os_state}
    (h : openRes os k = .ret v os1) (hv : v < 0) : spec os k = ⟨view os1, [], [], .exit 255⟩ := by
  unfold spec
  rw [h]
  simp only [hv, if_true]

theorem spec_stop {os : dh_os_state} {k : Nat} {os1 : dh_os_state} (h : openRes os k = .stop os1) :
    spec os k = ⟨view os1, [], [], .unsupported LinuxAbi.SYS_openat⟩ := by
  unfold spec
  rw [h]

theorem readAt_one (c : ty_bytes) (o : Nat) (h : o < c.length) : readAt c o 1 = [c[o]] := by
  unfold readAt
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem readAt_end (c : ty_bytes) (o len : Nat) (h : c.length ≤ o) : readAt c o len = [] := by
  unfold readAt
  rw [List.drop_eq_nil_of_le h, List.take_nil]

end RV64.User.Env

namespace RV64.User.Env.SymExec

open RV64.User

/-- the low byte of the sum of two bytes -/
theorem byte_add (x y : BitVec 8) :
    (((x.setWidth 64 + y.setWidth 64) >>> 0).setWidth 8).toNat = (x.toNat + y.toNat) % 256 := by
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_add]
  have := x.isLt
  have := y.isLt
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat + y.toNat) (by omega)]

/-- an error of `openat`, as `musl` sees it: `addiw 0` keeps it, and it is negative and above
`-4096` -/
theorem err_addiw {x : BitVec 64} (h : 2 ^ 64 - 4095 ≤ x.toNat) : evalOpImm .addiw 0 x = x := by
  have h' : 0xfffffffffffff001#64 ≤ x := by rw [BitVec.le_def]; simp; omega
  simp only [evalOpImm, RV64.addiw]
  bv_decide

theorem err_blt {x : BitVec 64} (h : 2 ^ 64 - 4095 ≤ x.toNat) : evalBranch .blt x 0 = true := by
  have h' : 0xfffffffffffff001#64 ≤ x := by rw [BitVec.le_def]; simp; omega
  simp only [evalBranch]
  bv_decide

theorem err_bltu {x : BitVec 64} (h : 2 ^ 64 - 4095 ≤ x.toNat) :
    evalBranch .bltu 0xfffffffffffff000#64 x = true := by
  have h' : 0xfffffffffffff001#64 ≤ x := by rw [BitVec.le_def]; simp; omega
  simp only [evalBranch]
  bv_decide

theorem ofInt_err {v : Int} (h1 : 1 ≤ -v) (h2 : -v ≤ 4095) :
    2 ^ 64 - 4095 ≤ (BitVec.ofInt 64 v).toNat ∧ (BitVec.ofInt 64 v).toNat ≤ 2 ^ 64 - 1 := by
  rw [BitVec.toNat_ofInt]
  omega

/-- the end of a run that reaches its end -/
theorem Reaches.endsQ {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem} {α : Type}
    {f : α → Observation} (h : Reaches c s w pos M (fun s w p M => ∃ q, Ends c (f q) s w p M)) :
    ∃ q n, Observe (runIO n s w c pos M) = some (f q) := by
  obtain ⟨n, s', w', p', M', e, q, w'', fin, why, hd, ho⟩ := h
  refine ⟨q, 0 + 1 + n, ?_⟩
  rw [e, hd 0]
  simp only [Observe, ho]

end RV64.User.Env.SymExec

namespace Benchmark.Task0008.BaseRun

open RV64.User RV64.User.Env RV64.User.Env.SymExec Sibyl

theorem rdT : symStep Q H = .ecall := symStep_of_isEcall hT

/-- the loop head, at byte `o` of the entry `ent` of `in`, opened in `os` -/
def Inv (os : dh_os_state) (ent : entry dh_dir_ref dh_file_ref) (fs : dir_heap_state) (o : Nat)
    (s : State) (w : World) (M : Mem) : Prop :=
  ∃ ρ, Sym Q ρ H s w M ∧ ρ.mem = s.mem ∧ w.os = openedAt os (atOfs (fst0 ent) o) fs ∧
    w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧
    ∀ i, ent = .File_ref_entry i → o ≤ (fileOf fs i).dhf_contents.length ∧
      (s.mem (aS.eval (gam ρ []))).toNat = sumB ((fileOf fs i).dhf_contents.take o) % 256

theorem aS_eval {ρ : Env} (vs : List (BitVec 64)) : aS.eval (gam ρ vs) = aS.eval (gam ρ []) :=
  Term.eval_wf0 aSw ρ vs

/-- the end of a run, by `exit_group`, from a state with the world `w'` -/
theorem ends_exit {c : Choices} {P' : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P' ρ ss s w M) (hT' : isEcall P' ss = true)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)) {o : Observation}
    (ho : (⟨view w.os, w.out, w.err, .exit (((ss.reg 10).eval (ss.Γ ρ)).toNat % 256).toUInt8⟩ : Observation) = o) :
    Ends c o s w pos M :=
  ⟨w, _, _, fun fuel => exit_doneT h (symStep_of_isEcall hT') h17 fuel, ho⟩

/-- after a read that ended the loop: `close`, then `exit_group` (`ZC`, `ZE`; `DC`, `DE`) -/
theorem close_exit {c : Choices} {ρ : Env} {CL EX : SState} {s : State} {w : World} {pos : Nat} {M : Mem}
    (h : Sym Q ρ CL s w M) (hT' : isEcall Q CL = true)
    (h17 : CL.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)) (h10 : CL.reg 10 = Term.const 3)
    (hr : retOk CL 0 = true) (p : SymPath Q (CL.retK 0) EX) (eT : isEcall Q EX = true)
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
  refine ends_exit h2 eT e17 ?_
  rw [← ho ρ1 hag]
  congr 1
  all_goals exact view_fs (by rw [hos])

/-- the sum byte after one more byte (`CT`): `extract 0 8 (s + c)` -/
theorem ct_byte {ρ1 : Env} {s2 : State} (h : Rel Q ρ1 CT s2) :
    (s2.mem (aS.eval (gam ρ1 []))).toNat =
      ((ρ1.mem (aS.eval (gam ρ1 []))).toNat + (inByte8 (gam ρ1 []) 0).toNat) % 256 := by
  have hb := h.readByte (Term.wf_mono aSw (Nat.zero_le _)) cRd
  rw [show CT.Γ ρ1 = gam ρ1 (vals ρ1 CT.defs) from rfl, aS_eval, Term.eval_ofRef,
    gam_atom ρ1 dS2 (by decide)] at hb
  simp only [Def.eval] at hb
  rw [show ∀ Γ : Ref → BitVec 64, Term.eval Γ ⟨0, [(.atom 1, 1), (.atom 0, 1)]⟩ = Γ (.atom 1) + Γ (.atom 0) from
    fun Γ => by simp [Term.eval, evalTs]] at hb
  rw [gam_atom ρ1 dS1 (by decide), gam_atom ρ1 dS0 (by decide)] at hb
  simp only [Def.eval, Term.eval_const, aS_eval, readLE_one, inByte, BitVec.toNat_zero] at hb
  rw [show inByte8 (gam ρ1 (vals ρ1 dS)) (BitVec.toNat (0 : BitVec 64)) = inByte8 (gam ρ1 []) 0 from rfl] at hb
  generalize aS.eval (gam ρ1 []) = a at hb ⊢
  have := congrArg BitVec.toNat hb
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := (s2.mem a).isLt; omega), byte_add] at this
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

theorem zcvl : 4 ≤ ZC.vi.length := by decide +kernel

/-- the status of the exit at the end of the file: the sum byte -/
theorem ze_status (ρ : Env) : (ZE.reg 10).eval (ZE.Γ ρ) = (ρ.mem (aS.eval (gam ρ []))).setWidth 64 := by
  rw [ze10, Term.eval_ofRef, SState.Γ, gam_atom ρ zed0 (by decide)]
  simp only [Def.eval, readLE_one, aS_eval]

/-- **The loop, on a directory**: `EISDIR`, `close`, exit 254 -/
theorem loop_dir (os : dh_os_state) (harch : os.oss_env.env_arch = .ARCH_LINUX) {d : dh_dir_ref}
    (fs : dir_heap_state) (c : Choices) (o : Nat) (s : State) (w : World) (pos : Nat) (M : Mem)
    (hI : Inv os (.Dir_ref_entry d) fs o s w M) :
    Reaches c s w pos M (Ends c (obsOf os (.Dir_ref_entry d) fs)) := by
  obtain ⟨ρ, hS, -, hos, hout, herr, hdirs, -⟩ := hI
  have hsolo : Solo w.os pps3 := by rw [hos]; exact solo3 _ _ _
  have hfid : fmap_lookup w.os.oss_fid_table (ty_fid.FID 1) = some (atOfs (fst0 (.Dir_ref_entry d)) o) := by
    rw [hos]; exact lookupFid _ _ _
  refine (Sym.readDir hS rdT h17 h10 hrD hsolo (by rw [hos]; exact harch) lookup3 hfid rfl
    (readable_atOfs _ o)).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, ρ1, h1, -⟩
  refine (Sym.path h1 pathD).trans ?_
  rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
  refine close_exit (CL := DC) (EX := DE) h2 dcT dc17 dc10 dcr pathDE deT de17 hos hdirs fun ρ' _ => ?_
  rw [de10, Term.eval_const, hout, herr]
  rfl

/-- **The loop, on a regular file** `i`, from byte `o` -/
theorem loop_file (os : dh_os_state) (hops : os.oss_env.env_ops = dir_heap_ops) {i : dh_file_ref}
    (fs : dir_heap_state) (c : Choices) :
    ∀ m o s w pos M, (fileOf fs i).dhf_contents.length - o = m → Inv os (.File_ref_entry i) fs o s w M →
      Reaches c s w pos M (Ends c (obsOf os (.File_ref_entry i) fs)) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro o s w pos M hm ⟨ρ, hS, hmem, hos, hout, herr, hdirs, hsum⟩
  obtain ⟨hle, hs⟩ := hsum i rfl
  have hof : OpenFile w.os pps3 3 (.FID 1) (atOfs (fst0 (.File_ref_entry i)) o) i := by
    rw [hos]; exact openedAt_file hops rfl
  refine (Sym.readFile hS rdT hok h12 (by decide) hr0H hof (readable_atOfs _ o)).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, -, hE, hB⟩
  have hbs : readBytesOf w.os (atOfs (fst0 (.File_ref_entry i)) o) i 1 =
      readAt (fileOf fs i).dhf_contents o 1 := by
    rw [hos]; rfl
  have hos1 : osRead w.os (.FID 1) (atOfs (fst0 (.File_ref_entry i)) o) i 1 =
      openedAt os (atOfs (fst0 (.File_ref_entry i)) (o + (readAt (fileOf fs i).dhf_contents o 1).length)) fs := by
    rw [hos, osRead_openedAt]; rfl
  rw [hbs] at hE hB
  by_cases ho : o < (fileOf fs i).dhf_contents.length
  · -- one byte: back to the head
    have h1 := readAt_one _ o ho
    obtain ⟨ρ1, hY, hlen, hin, hag⟩ := hB (by rw [h1]; simp)
    refine (Sym.path hY pathY).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have hR := h2.2.1.rebase 0 hr1 (h2.2.1.envFitsX en1 (by simp)) (h2.2.1.rfFits rf1)
    rw [show Q.restrict ro = Q from Prog.restrict_restrict P ro] at hR
    refine ih _ (by omega) (o + 1) s2 _ p2 M2 rfl ⟨_, ⟨h2.1, hR, h2.2.2⟩, rfl,
      by rw [hos1, h1]; rfl, hout, herr, hdirs, fun i' hi' => ?_⟩
    cases hi'
    refine ⟨by omega, ?_⟩
    rw [eval_varsBelow aSv (rebase_var F1v (by decide)) [] [], ct_byte h2.2.1, hag.1, hmem,
      eval_varsBelow aSv (fun j hj => hag.2 j (by have := hvl; omega)) [] [], hs]
    have hin0 := hin 0 (by rw [h1]; simp)
    simp only [h1, List.getElem_cons_zero] at hin0
    rw [hin0, sumB_take_succ _ _ ho]
    simp only [UInt8.toNat_toBitVec]
    omega
  · -- the end of the file: `close`, exit with the sum
    have hend : (fileOf fs i).dhf_contents.length ≤ o := by omega
    obtain ⟨ρ1, hZ, hag⟩ := hE (readAt_end _ o 1 hend)
    refine (Sym.path hZ pathZ).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    refine close_exit (CL := ZC) (EX := ZE) h2 zcT zc17 zc10 zcr pathZE zeT ze17
      (by rw [hos1, readAt_end _ o 1 hend]) hdirs fun ρ' hag' => ?_
    rw [ze_status, hag'.1, hag.1, hmem,
      eval_varsBelow (ρ := ρ) (ρ' := ρ') aSv (fun j hj => by rw [hag'.2 j (by have := zcvl; omega), hag.2 j (by have := hvl; omega)]) [] []]
    have e : ((s.mem (aS.eval (gam ρ []))).setWidth 64).toNat = (s.mem (aS.eval (gam ρ []))).toNat := by
      simp only [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (s.mem (aS.eval (gam ρ []))).isLt; omega)
    rw [e, hs, show o = (fileOf fs i).dhf_contents.length by omega, List.take_length, Nat.mod_mod,
      hout, herr]
    exact congrArg (fun v => (⟨v, [], [], _⟩ : Observation)) (view_fs rfl)

/-! ## The whole run -/

theorem ofInt3 : BitVec.ofInt 64 ((3 : Int)) = (3 : BitVec 64) := rfl

/-- the sum byte at the first read: 0 -/
theorem r1_byte {ρ1 : Env} {s2 : State} (h : Rel P ρ1 R1 s2) : (s2.mem (aS.eval (gam ρ1 []))).toNat = 0 := by
  rcases e : readSym P R1.vi R1.mem aS 1 R1.defs with ⟨t0, d'⟩
  have ht := rbR
  rw [e] at ht
  simp only at ht
  subst ht
  have hb := h.readByte (Term.wf_mono aSw (Nat.zero_le _)) e
  rw [show R1.Γ ρ1 = gam ρ1 (vals ρ1 R1.defs) from rfl, aS_eval, Term.eval_const] at hb
  have := congrArg BitVec.toNat hb
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (s2.mem (aS.eval (gam ρ1 []))).isLt; omega)] at this
  exact this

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
  exact ends_exit (ss := EE) h3 eeT ee17 (by rw [ee10, Term.eval_const]; rfl)

/-- **The baseline does what `spec` says**, on every valid input and every choice of the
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
    obtain ⟨ρ1, h1, hx1, -⟩ := Sym.afterCallIn (x := BitVec.ofInt 64 v) (w' := { w with os := os', picks := pk }) h oav owf1 owfE
      ⟨by omega, by omega⟩ rfl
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
    have hR := h2.2.1.rebase 0 hr0 (h2.2.1.envFitsX en0 (by simp)) (h2.2.1.rfFits rf0)
    have hI : ∀ ent', ent' = ent → Inv (os0 wi) ent' fs1 0 s2 { w with os := opened (os0 wi) ent fs1, picks := pk } M2 := by
      rintro _ rfl
      refine ⟨_, ⟨h2.1, hR, h2.2.2⟩, rfl, rfl, hout, herr, hdirs, fun i _ => ⟨Nat.zero_le _, ?_⟩⟩
      rw [eval_varsBelow aSv (rebase_var F0v (by decide)) [] [], r1_byte h2.2.1]
      rfl
    have hsp := spec_opened hr
    cases ent with
    | File_ref_entry i =>
      refine (loop_file (os0 wi) (os0_ops wi) fs1 c _ 0 s2 _ p2 M2 rfl (hI _ rfl)).mono ?_
      intro _ _ _ _ he
      exact ⟨p, by rw [hsp]; exact he⟩
    | Dir_ref_entry d =>
      refine (loop_dir (os0 wi) (os0_arch wi) fs1 c 0 s2 _ p2 M2 (hI _ rfl)).mono ?_
      intro _ _ _ _ he
      exact ⟨p, by rw [hsp]; exact he⟩

end Benchmark.Task0008.BaseRun
