import T9Start

/-!
# Either program does what `moveSpec` says

`Facts cs n cnt` collects what the generator (`tools/emit.lean`) computes about one of the two
executables (`cs`, `n`) and the kernel checks (`proof/gen/*Run.lean`): the symbolic states, the
runs between them and the facts about them. `cnt` is the count of the program's `read`s (1 for the
baseline, 64 for the submission). `runs` derives, from such facts, that every run of the program
ends with the observation `moveSpec` gives, the `unlink` reading the choice at `qOf cnt`.

* start-up to the `openat` of `in` (`to_open`, position 17); it fails (`ErrPath`, exit 1), or
  returns 3;
* the `openat` of `out` (position 18); it fails (`ErrPath`, `close(3)`, exit 2), or returns 4,
  the run reaches the first `read` (`R1`), which restarts as the loop head `H`;
* `in` a directory: the `read` fails (`EISDIR`), `close`, `close`, exit 4 (`dir_case`);
* `in` a regular file (`loop`): at the head, `p` bytes are copied (`osAt … p`), after `k` rounds
  of a `read` and a `write`; a `read` of `n ≥ 1` bytes, the `write` of them, back to the head with
  `p + n`; a `read` of 0 bytes: `close`, `close`, `unlink` (`tailSpec`).
-/

namespace RV64.User.Env.SymExec

open RV64.User Sibyl Benchmark.Task0009

/-- the two branches on a failed call's result in musl's `open` (`sext.w`, `bltz`; then
`__syscall_ret`'s `bltu`), from `X0` to `Xe` -/
structure ErrPath (P : Prog) (V : Nat) (X0 Xe : SState) where
  X1 : SState
  p1 : SymPath P X0 X1
  r15 : X1.reg 15 = Term.ofRef (.atom 1)
  d1 : X1.defs[1]? = some (.opImm .addiw 0 (Term.ofRef (.var V)))
  dw : (Def.opImm .addiw 0 (Term.ofRef (.var V))).wf 1 = true
  w1 : (addF X1 ⟨.blt, X1.reg 15, Term.const 0, true⟩).wf = true
  X2 : SState
  p2 : SymPath P (addF X1 ⟨.blt, X1.reg 15, Term.const 0, true⟩) X2
  r15' : X2.reg 15 = Term.const 0xfffffffffffff000#64
  r10' : X2.reg 10 = Term.ofRef (.atom 1)
  d2 : X2.defs[1]? = some (.opImm .addiw 0 (Term.ofRef (.var V)))
  w2 : (addF X2 ⟨.bltu, X2.reg 15, X2.reg 10, true⟩).wf = true
  p3 : SymPath P (addF X2 ⟨.bltu, X2.reg 15, X2.reg 10, true⟩) Xe

/-- an `exit_group(k)` -/
structure ExitAt (P : Prog) (X : SState) (k : Nat) : Prop where
  ecall : isEcall P X = true
  r17 : X.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)
  r10 : X.reg 10 = Term.const (BitVec.ofNat 64 k)
  lt : k < 256

/-- a `close(fd)` -/
structure CloseAt (P : Prog) (X : SState) (fd : Nat) : Prop where
  ecall : isEcall P X = true
  r17 : X.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)
  r10 : X.reg 10 = Term.const (BitVec.ofNat 64 fd)
  ok : retOk X 0 = true

/-- what a program's proof needs of its symbolic runs (see the module doc) -/
structure Facts (cs : List Nat) (n cnt : Nat) where
  L : Elf.Layout
  hlay : Elf.layout ⟨chunkByte cs n, n⟩ = .ok L
  hseg : SegsOk n L = true
  hwf0 : (entrySState L).wf = true
  aLast : SState
  pA : SymPath (Prog.ofLayout cs n L) (entrySState L) aLast
  ssH : SState
  u7 : Term
  u8 : Term
  hreset : resetOk aLast ssH [(6, Term.const 0), (7, u7), (8, u8)] = true
  hloop : argvLoopOk (Prog.ofLayout cs n L) ssH = true
  hvi : ssH.vi = argvVi
  hrf : ssH.rf = [(strJ, stackTop - 2 ^ 22, stackTop - 1)]
  B0 : SState
  hE : lpE (Prog.ofLayout cs n L) ssH = B0
  bLast : SState
  pB : SymPath (Prog.ofLayout cs n L) B0 bLast
  tT : isEcall (Prog.ofLayout cs n L) bLast = true
  t17 : bLast.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address)
  tav : bLast.avoids [(bLast.vi.length, Term.const 0)] = true
  twf : bLast.afterCall.wf = true
  OP : SState
  pC : SymPath (Prog.ofLayout cs n L) bLast.afterCall OP
  -- the `openat` of `in`
  oIn : PathFacts (Prog.ofLayout cs n L) OP LinuxAbi.SYS_openat 0x10204 inPath
  o12 : OP.reg 12 = Term.const (BitVec.ofNat 64 0x8000)
  oav : OP.avoids [(OP.vi.length, Term.const 0)] = true
  owf1 : OP.afterCall.wf = true
  owfE : (OP.afterCallIn errLo errHi).wf = true
  EE1 : SState
  e1 : ErrPath (Prog.ofLayout cs n L) OP.vi.length (OP.afterCallIn errLo errHi) EE1
  ee1 : ExitAt (Prog.ofLayout cs n L) EE1 1
  oK : retOk OP 3 = true
  OQ : SState
  pK1 : SymPath (Prog.ofLayout cs n L) (OP.retK 3) OQ
  -- the `openat` of `out`
  qOut : PathFacts (Prog.ofLayout cs n L) OQ LinuxAbi.SYS_openat 0x10200 outPath
  q12 : OQ.reg 12 = Term.const (BitVec.ofNat 64 0x8241)
  q13 : OQ.reg 13 = Term.const (BitVec.ofNat 64 0x1a4)
  qav : OQ.avoids [(OQ.vi.length, Term.const 0)] = true
  qwf1 : OQ.afterCall.wf = true
  qwfE : (OQ.afterCallIn errLo errHi).wf = true
  EC2 : SState
  e2 : ErrPath (Prog.ofLayout cs n L) OQ.vi.length (OQ.afterCallIn errLo errHi) EC2
  ec2 : CloseAt (Prog.ofLayout cs n L) EC2 3
  EE2 : SState
  pE2 : SymPath (Prog.ofLayout cs n L) (EC2.retK 0) EE2
  ee2 : ExitAt (Prog.ofLayout cs n L) EE2 2
  qK : retOk OQ 4 = true
  R1 : SState
  pK2 : SymPath (Prog.ofLayout cs n L) (OQ.retK 4) R1
  -- the loop head
  ro : List (Nat × Nat)
  H : SState
  F0 : List (Nat × Term)
  rb0 : rebaseOk (Prog.ofLayout cs n L) ro R1 H F0 = true
  en0 : envFitsX R1 H F0 [] = true
  rf0 : rfFits R1 H F0 = true
  hT : isEcall ((Prog.ofLayout cs n L).restrict ro) H = true
  hok : fileReadOk ((Prog.ofLayout cs n L).restrict ro) H cnt = true
  h12 : H.reg 12 = Term.const (BitVec.ofNat 64 cnt)
  hcnt : 1 ≤ cnt ∧ cnt < 2 ^ 32
  hr0 : retOk H 0 = true
  hrD : retOk H (BitVec.ofInt 64 (-21)) = true
  -- a read of `n ≥ 1` bytes, their write, back to the head
  W : SState
  pY : SymPath ((Prog.ofLayout cs n L).restrict ro) (H.afterRead (Term.const 0) cnt) W
  wT : isEcall ((Prog.ofLayout cs n L).restrict ro) W = true
  wok : writeFileOk ((Prog.ofLayout cs n L).restrict ro) W 4 cnt = true
  wrt : retTOk W (W.reg 12) = true
  woff : Term
  wbl : blkOf W.mem = some (Term.ofRef (.var H.vi.length), woff)
  CT : SState
  pYW : SymPath ((Prog.ofLayout cs n L).restrict ro) (W.retT (W.reg 12)) CT
  F1 : List (Nat × Term)
  rb1 : rebaseOk ((Prog.ofLayout cs n L).restrict ro) ro CT H F1 = true
  en1 : envFitsX CT H F1 [] = true
  rf1 : rfFits CT H F1 = true
  -- the end of the file
  ZC : SState
  pZ : SymPath ((Prog.ofLayout cs n L).restrict ro) (H.retK 0) ZC
  zc : CloseAt ((Prog.ofLayout cs n L).restrict ro) ZC 3
  ZD : SState
  pZ2 : SymPath ((Prog.ofLayout cs n L).restrict ro) (ZC.retK 0) ZD
  zd : CloseAt ((Prog.ofLayout cs n L).restrict ro) ZD 4
  ZU : SState
  pZ3 : SymPath ((Prog.ofLayout cs n L).restrict ro) (ZD.retK 0) ZU
  zu : PathFacts ((Prog.ofLayout cs n L).restrict ro) ZU LinuxAbi.SYS_unlinkat 0x10204 inPath
  zu12 : ZU.reg 12 = Term.const 0
  zuK : retOk ZU 0 = true
  ZE0 : SState
  pZU0 : SymPath ((Prog.ofLayout cs n L).restrict ro) (ZU.retK 0) ZE0
  ze0 : ExitAt ((Prog.ofLayout cs n L).restrict ro) ZE0 0
  zav : ZU.avoids [(ZU.vi.length, Term.const 0)] = true
  zwf1 : ZU.afterCall.wf = true
  zwfE : (ZU.afterCallIn errLo errHi).wf = true
  ZE5 : SState
  pZU1 : SymPath ((Prog.ofLayout cs n L).restrict ro) (ZU.afterCallIn errLo errHi) ZE5
  ze5 : ExitAt ((Prog.ofLayout cs n L).restrict ro) ZE5 5
  -- a directory
  DC : SState
  pD : SymPath ((Prog.ofLayout cs n L).restrict ro) (H.retK (BitVec.ofInt 64 (-21))) DC
  dc : CloseAt ((Prog.ofLayout cs n L).restrict ro) DC 3
  DD : SState
  pD2 : SymPath ((Prog.ofLayout cs n L).restrict ro) (DC.retK 0) DD
  dd : CloseAt ((Prog.ofLayout cs n L).restrict ro) DD 4
  DE : SState
  pD3 : SymPath ((Prog.ofLayout cs n L).restrict ro) (DD.retK 0) DE
  de : ExitAt ((Prog.ofLayout cs n L).restrict ro) DE 4

/-! ## Ends of runs -/

theorem ExitAt.ends {c : Choices} {P : Prog} {ρ : Env} {X : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {k : Nat} (hx : ExitAt P X k) (h : Sym P ρ X s w M) (hout : w.out = [])
    (herr : w.err = []) {u : UInt8} (hu : k.toUInt8 = u) : Ends c (obs w.os (.exit u)) s w pos M :=
  ⟨w, _, _, fun fuel => exit_const h (symStep_of_isEcall hx.ecall) hx.r17 hx.lt hx.r10 fuel, by
    rw [hout, herr, hu]; rfl⟩

theorem CallEnd.stop {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem} {nr : Nat}
    {os' : dh_os_state} (h : CallEnd c s w pos M nr (.stop os')) (hout : w.out = []) (herr : w.err = []) :
    Reaches c s w pos M (Ends c (obs os' (.unsupported nr))) := by
  obtain ⟨w', why, hd, hos, hout', herr'⟩ := h
  exact Reaches.refl ⟨w', _, why, hd, by rw [hos, hout', herr', hout, herr]; rfl⟩

/-- the value of `sext.w` of a failed call's result -/
theorem err_val {ρ : Env} {X : SState} {V : Nat} (hd : X.defs[1]? = some (.opImm .addiw 0 (Term.ofRef (.var V))))
    (hw : (Def.opImm .addiw 0 (Term.ofRef (.var V))).wf 1 = true) {x : BitVec 64} (hx : ρ.var V = x)
    (hr : errLo ≤ x.toNat) : (Term.ofRef (.atom 1)).eval (X.Γ ρ) = x := by
  rw [Term.eval_ofRef, SState.Γ, gam_atom ρ hd hw]
  simp only [Def.eval, Term.eval_ofRef, gam, evalOpImm]
  rw [hx, addiw_err x hr]

/-- **A failed call's two branches** -/
theorem ErrPath.run {c : Choices} {P : Prog} {V : Nat} {X0 Xe : SState} (E : ErrPath P V X0 Xe)
    {ρ : Env} {s : State} {w : World} {pos : Nat} {M : Mem} (h : Sym P ρ X0 s w M) {x : BitVec 64}
    (hx : ρ.var V = x) (hr : errLo ≤ x.toNat) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ Sym P ρ Xe s' w' M') := by
  refine (Sym.path h E.p1).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, h1⟩
  have h1' := h1.addFact _ E.w1 (by
    show evalBranch .blt ((E.X1.reg 15).eval (E.X1.Γ ρ)) ((Term.const 0).eval (E.X1.Γ ρ)) = true
    rw [E.r15, err_val E.d1 E.dw hx hr, Term.eval_const]; exact blt_err x hr)
  refine (Sym.path h1' E.p2).trans ?_
  rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
  have h2' := h2.addFact _ E.w2 (by
    show evalBranch .bltu ((E.X2.reg 15).eval (E.X2.Γ ρ)) ((E.X2.reg 10).eval (E.X2.Γ ρ)) = true
    rw [E.r10', err_val E.d2 E.dw hx hr, E.r15', Term.eval_const]; exact bltu_err x hr)
  exact Sym.path h2' E.p3

/-! ## What a call returned -/

theorem callR_ret {os : dh_os_state} {cmd : ty_os_command} {p : ByteSeq} {k : Nat} {v : Int}
    {os1 : dh_os_state} (h : callR os cmd p k = .ret v os1) :
    ∃ ev, some (ev, os1) ∈ sibylOutcomes os cmd ∧ retVal ev = some v := by
  unfold callR at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i ev os1' hc
    split at h
    · rename_i v' hv
      cases h
      exact ⟨ev, callOut_mem hc, hv⟩
    · cases h

theorem retVal_err {e : error} {v : Int} (h : retVal (.Error e) = some v) : v < 0 ∧ -4095 ≤ v := by
  simp only [retVal] at h
  cases hm : errnoOf e with
  | none => rw [hm] at h; cases h
  | some m =>
    rw [hm] at h
    have h' : -(m : Int) = v := Option.some.inj h
    have := errno_bound e hm
    omega

theorem open1_ret {os : dh_os_state} (hi : InitTables os) {k : Nat} {v : Int} {os1 : dh_os_state}
    (h : callR os cmdIn inPath k = .ret v os1) :
    (v < 0 ∧ -4095 ≤ v) ∨ (v = 3 ∧ ∃ fs ent, os1 = st1 os fs ent) := by
  obtain ⟨ev, hm, hv⟩ := callR_ret h
  rcases open1_outcome hi hm with h1 | ⟨e, fs, h1⟩ | ⟨fs, ent, h1⟩
  · cases h1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    exact Or.inl (retVal_err hv)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [retVal, Option.some.injEq] at hv
    exact Or.inr ⟨hv.symm, fs, ent, rfl⟩

theorem open2_ret (os : dh_os_state) (henv : os.oss_env = I0.oss_env) (fs1 : dir_heap_state)
    (ent : entry dh_dir_ref dh_file_ref) {k : Nat} {v : Int} {os2 : dh_os_state}
    (h : callR (st1 os fs1 ent) cmdOut outPath k = .ret v os2) :
    (v < 0 ∧ -4095 ≤ v ∧ ∃ fs, os2 = st1 os fs ent) ∨
    (v = 4 ∧ ∃ fs j, os2 = st2 os fs ent (.File_ref_entry j) 0 0) := by
  obtain ⟨ev, hm, hv⟩ := callR_ret h
  rcases open2_outcome os henv fs1 ent hm with h1 | ⟨e, fs, h1⟩ | ⟨fs, j, h1⟩
  · cases h1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have := retVal_err hv
    exact Or.inl ⟨this.1, this.2, fs, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [retVal, Option.some.injEq] at hv
    exact Or.inr ⟨hv.symm, fs, j, rfl⟩

theorem unlink_ret {os : dh_os_state} {pps : PPS} (hs : Solo os pps)
    (harch : os.oss_env.env_arch = .ARCH_LINUX) {k : Nat} {v : Int} {os1 : dh_os_state}
    (h : callR os cmdUnlink inPath k = .ret v os1) : (v < 0 ∧ -4095 ≤ v) ∨ v = 0 := by
  obtain ⟨ev, hm, hv⟩ := callR_ret h
  rcases unlink_outcome hs harch hm with h1 | ⟨e, os', h1⟩ | ⟨os', h1⟩
  · cases h1
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    exact Or.inl (retVal_err hv)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    simp only [retVal, Option.some.injEq] at hv
    exact Or.inr hv.symm

theorem ofInt_err {v : Int} (h1 : v < 0) (h2 : -4095 ≤ v) :
    errLo ≤ (BitVec.ofInt 64 v).toNat ∧ (BitVec.ofInt 64 v).toNat ≤ errHi := err_range h1 h2

/-! ## The program -/

section
variable {cs : List Nat} {n cnt : Nat} (F : Facts cs n cnt)

/-- the program and the program restricted to its code -/
abbrev Facts.P : Prog := Prog.ofLayout cs n F.L
abbrev Facts.Q : Prog := F.P.restrict F.ro

theorem pps2c_solo (os : dh_os_state) : Solo (closeOs os pps2 3) pps2c := ⟨rfl, rfl⟩
theorem pps2c_fd4 : fmap_lookup pps2c.pps_fd_table (.FD 4) = some (fdsOf 2) := rfl
theorem pps1_fd3 : fmap_lookup pps1.pps_fd_table (.FD 3) = some (fdsOf 1) := rfl

/-- `close(3)`, `close(4)` from `X`, on to `Y` -/
theorem closeBoth_run {c : Choices} {X X3 Y : SState} {ρ : Env} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym F.Q ρ X s w M) (h3 : CloseAt F.Q X 3) (p3 : SymPath F.Q (X.retK 0) X3)
    (h4 : CloseAt F.Q X3 4) (p4 : SymPath F.Q (X3.retK 0) Y)
    (hsolo : Solo w.os pps2) (hdirs : w.dirs = []) :
    Reaches c s w pos M (fun s' w' pos' M' => pos' = pos + 2 ∧ w' = { w with os := closeBoth w.os } ∧
      ∃ ρ', Sym F.Q ρ' Y s' w' M') := by
  refine (Sym.close h (symStep_of_isEcall h3.ecall) h3.r17 h3.r10 (by decide) h3.ok hsolo lookup_fd3
    hdirs).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, ρ1, h1, -⟩
  refine (Sym.path h1 p3).trans ?_
  rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
  have hs2 : Solo ({ w with os := closeOs w.os pps2 3 } : World).os pps2c := by
    show Solo (closeOs w.os pps2 3) pps2c
    exact ⟨rfl, hsolo.running⟩
  refine (Sym.close h2 (symStep_of_isEcall h4.ecall) h4.r17 h4.r10 (by decide) h4.ok hs2 pps2c_fd4
    hdirs).trans ?_
  rintro s3 w3 p3' M3 ⟨rfl, rfl, ρ3, h3', -⟩
  refine (Sym.path h3' p4).mono ?_
  rintro s4 w4 p4' M4 ⟨rfl, rfl, h4'⟩
  exact ⟨rfl, rfl, _, h4'⟩

theorem h_ops {os : dh_os_state} (henv : os.oss_env = I0.oss_env) : os.oss_env.env_ops = dir_heap_ops := by
  rw [henv]; rfl
theorem h_arch {os : dh_os_state} (henv : os.oss_env = I0.oss_env) : os.oss_env.env_arch = .ARCH_LINUX := by
  rw [henv]; rfl

/-- the length of a read -/
theorem readAt_length (C : ty_bytes) (p len : Nat) : (readAt C p len).length = Min.min len (C.length - p) := by
  simp only [readAt, List.length_take, List.length_drop]

/-- the bytes written are the bytes read -/
theorem bytes_eq {ρ : Env} {V : Nat} {defs : List Def} {bs : List UInt8}
    (hlen : (ρ.var V).toNat = bs.length)
    (hin : ∀ j (hj : j < bs.length), inByte8 (gam ρ []) j = bs[j].toBitVec) :
    (List.range ((Term.ofRef (.var V)).eval (gam ρ (vals ρ defs))).toNat).map
      (fun k => (inByte8 (gam ρ (vals ρ defs)) k).toNat.toUInt8) = bs := by
  rw [Term.eval_ofRef]
  simp only [gam]
  rw [hlen]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have := hin k h2
    rw [show inByte8 (gam ρ (vals ρ defs)) k = inByte8 (gam ρ []) k from rfl, this]
    simp

/-- the loop head, `p` bytes copied after `k` rounds -/
def LoopInv (os : dh_os_state) (fs : dir_heap_state) (i j : dh_file_ref) (p k : Nat) (s : State)
    (w : World) (pos : Nat) (M : Mem) : Prop :=
  w.os = osAt os fs i j p ∧ w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧ pos = 19 + 2 * k ∧
  p = Min.min (k * cnt) (cOf fs i).length ∧ (k = 0 ∨ k * cnt - cnt < (cOf fs i).length) ∧
  ∃ ρ, Sym F.Q ρ F.H s w M

theorem ceil_eq {C k cnt : Nat} (hc : 1 ≤ cnt) (h1 : C ≤ k * cnt) (h2 : k = 0 ∨ k * cnt - cnt < C) :
    (C + cnt - 1) / cnt = k := by
  have hc' : 0 < cnt := hc
  rcases h2 with rfl | h2
  · simp at h1; subst h1; simp; omega
  · apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      have : k * cnt ≥ cnt := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h1 h2; omega
        · exact Nat.le_mul_of_pos_left cnt hk
      omega

/-- **The end of the copy**: `close`, `close`, `unlink`, exit -/
theorem eof_case (os : dh_os_state) (henv : os.oss_env = I0.oss_env) (fs : dir_heap_state)
    (i j : dh_file_ref) (c : Choices) {s : State} {w : World} {pos : Nat} {M : Mem} {ρ : Env}
    (h : Sym F.Q ρ (F.H.retK 0) s w M) (hos : w.os = osAt os fs i j (cOf fs i).length)
    (hout : w.out = []) (herr : w.err = []) (hdirs : w.dirs = []) {q : Nat} (hq : pos + 2 = q) :
    Reaches c s w pos M (Ends c (tailSpec (closeBoth (osAt os fs i j (cOf fs i).length)) (c.next q))) := by
  refine (Sym.path h F.pZ).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, hp1, h1⟩
  refine (closeBoth_run F h1 F.zc F.pZ2 F.zd F.pZ3 (by rw [hos]; exact solo2 ..) hdirs).trans ?_
  rintro s2 w2 p2 M2 ⟨hp2, rfl, ρ2, h2⟩
  have hq2 : q = p2 := by omega
  subst hq2
  have e := Sym.unlinkat (c := c) (pos := q) h2 F.zu F.zu12 (by decide) (by decide) (by decide)
  simp only [hos] at e ⊢
  unfold tailSpec
  generalize hr : callR (closeBoth (osAt os fs i j (cOf fs i).length)) (.OS_UNLINK (.CS_Some inPath)) inPath
    (c.next q) = r at e
  have hr' : callR (closeBoth (osAt os fs i j (cOf fs i).length)) cmdUnlink inPath (c.next q) = r := hr
  rw [hr']
  cases r with
  | stop o => exact e.stop hout herr
  | ret v o4 =>
    obtain ⟨pk, R⟩ := e
    refine R.trans ?_
    rintro s3 w3 p3 M3 ⟨rfl, hw3, rfl, rfl⟩
    have hsolo : Solo (closeBoth (osAt os fs i j (cOf fs i).length))
        { pps2c with pps_fd_table := fmap_remove pps2c.pps_fd_table (.FD 4) } := ⟨rfl, rfl⟩
    rcases unlink_ret hsolo (h_arch henv) hr' with ⟨hneg, hlo⟩ | rfl
    · obtain ⟨ρ3, h3, hx3, -⟩ := Sym.afterCallIn (x := BitVec.ofInt 64 v)
        (w' := w3) h2 F.zav F.zwf1 F.zwfE (ofInt_err hneg hlo) (by rw [hw3])
      refine (Sym.path h3 F.pZU1).mono ?_
      rintro s4 w4 p4 M4 ⟨rfl, -, h4⟩
      have := F.ze5.ends (c := c) (pos := p4) h4 (by rw [hw3]; exact hout) (by rw [hw3]; exact herr) (u := 5) rfl
      rw [hw3] at this ⊢
      simpa [hneg] using this
    · obtain ⟨ρ3, h3, -⟩ := Sym.retK (x := 0)
        (w' := w3) h2 F.zuK (by rw [hw3])
      refine (Sym.path h3 F.pZU0).mono ?_
      rintro s4 w4 p4 M4 ⟨rfl, -, h4⟩
      have := F.ze0.ends (c := c) (pos := p4) h4 (by rw [hw3]; exact hout) (by rw [hw3]; exact herr) (u := 0) rfl
      rw [hw3] at this ⊢
      simpa using this

/-- **The copy loop**, on the regular file `i`, to the file `j` -/
theorem loop (os : dh_os_state) (henv : os.oss_env = I0.oss_env) (fs : dir_heap_state)
    (i j : dh_file_ref) (c : Choices) :
    ∀ m p k s w pos M, (cOf fs i).length - p = m → LoopInv F os fs i j p k s w pos M →
      Reaches c s w pos M (Ends c (tailSpec (closeBoth (osAt os fs i j (cOf fs i).length))
        (c.next (22 + 2 * (((cOf fs i).length + cnt - 1) / cnt))))) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro p k s w pos M hm ⟨hos, hout, herr, hdirs, hpos, hp, hk, ρ, hS⟩
  have hcnt := F.hcnt
  have hle : p ≤ (cOf fs i).length := by rw [hp]; exact Nat.min_le_right _ _
  have hof : OpenFile w.os pps2 3 (.FID 1) (fstOf (.File_ref_entry i) rdFl p) i := by
    rw [hos]; exact openIn (h_ops henv) _ i _ p p
  refine (Sym.readFile hS (symStep_of_isEcall F.hT) F.hok F.h12 (by omega) F.hr0 hof (readable_rd _ p)).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, hE, hB⟩
  have hbs : readBytesOf w.os (fstOf (.File_ref_entry i) rdFl p) i cnt = readAt (cOf fs i) p cnt := by
    rw [hos]
    show readAt (cOf (fsAt fs i j p) i) p cnt = _
    rw [cOf_fsAt]
  rw [hbs] at hE hB
  by_cases hlt : p < (cOf fs i).length
  · -- a read of `n ≥ 1` bytes
    have hne : readAt (cOf fs i) p cnt ≠ [] := by
      intro h0
      have := readAt_length (cOf fs i) p cnt
      rw [h0] at this
      simp at this
      omega
    obtain ⟨ρ1, hY, hlen, hin, -⟩ := hB hne
    refine (Sym.path hY F.pY).trans ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    have hof2 : OpenFile ({ w with os := osRead w.os (.FID 1) (fstOf (.File_ref_entry i) rdFl p) i cnt } : World).os
        pps2 4 (.FID 2) (fstOf (.File_ref_entry j) wrFl p) j := by
      show OpenFile (osRead w.os _ _ i cnt) _ _ _ _ _
      rw [hos]
      unfold osAt
      rw [osRead_st2]
      exact openOut (h_ops henv) _ _ j _ p
    refine (Sym.writeFile h2 (symStep_of_isEcall F.wT) F.wok F.wrt F.wbl hof2 (writable_wr _ p) rfl).trans ?_
    rintro s3 w3 p3 M3 ⟨rfl, rfl, ρ3, h3, -⟩
    refine (Sym.path h3 F.pYW).trans ?_
    rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
    have hR := h4.2.1.rebase 0 F.rb1 (h4.2.1.envFitsX F.en1 (by simp)) (h4.2.1.rfFits F.rf1)
    rw [show F.Q.restrict F.ro = F.Q from Prog.restrict_restrict _ _] at hR
    have hb : (List.range ((Term.ofRef (.var F.H.vi.length)).eval (F.W.Γ ρ1)).toNat).map
        (fun k => (inByte8 (F.W.Γ ρ1) k).toNat.toUInt8) = readAt (cOf fs i) p cnt :=
      bytes_eq hlen hin
    have hcopy := copy_step os fs i j p cnt hle hne
    have hrl := readAt_length (cOf fs i) p cnt
    have hpk : p = k * cnt := by
      rw [hp]; rw [hp] at hlt; simp only [Nat.min_def] at hlt ⊢; split at hlt <;> simp_all
    refine ih _ (by omega) (p + (readAt (cOf fs i) p cnt).length) (k + 1) s4 _ _ M4 rfl
      ⟨?_, hout, herr, hdirs, by omega, ?_, Or.inr ?_, _, ⟨h4.1, hR, h4.2.2⟩⟩
    · show osWrite (osRead w.os _ _ i cnt) _ _ j _ = _
      rw [hb, hos]
      exact hcopy
    · rw [hrl, Nat.succ_mul]
      simp only [Nat.min_def]
      split <;> split <;> omega
    · rw [Nat.succ_mul]; omega
  · -- the end of the file
    have hpe : p = (cOf fs i).length := by omega
    have h0 : readAt (cOf fs i) p cnt = [] := by
      rw [hpe]; simp [readAt]
    obtain ⟨ρ1, hZ, -⟩ := hE h0
    have hos1 : osRead w.os (.FID 1) (fstOf (.File_ref_entry i) rdFl p) i cnt = osAt os fs i j (cOf fs i).length := by
      rw [hos]
      unfold osAt
      rw [osRead_st2, cOf_fsAt, h0, ← hpe]
      rfl
    have hkq : ((cOf fs i).length + cnt - 1) / cnt = k := by
      apply ceil_eq hcnt.1
      · rw [hp] at hpe
        simp only [Nat.min_def] at hpe
        split at hpe <;> omega
      · exact hk
    rw [hkq]
    exact eof_case F os henv fs i j c hZ hos1 hout herr hdirs (by omega)

/-- **`in` a directory**: the `read` fails, `close`, `close`, exit 4 -/
theorem dir_case (os : dh_os_state) (henv : os.oss_env = I0.oss_env) (fs : dir_heap_state)
    (d : dh_dir_ref) (j : dh_file_ref) (c : Choices) {s : State} {w : World} {pos : Nat} {M : Mem}
    {ρ : Env} (h : Sym F.Q ρ F.H s w M)
    (hos : w.os = st2 os fs (.Dir_ref_entry d) (.File_ref_entry j) 0 0)
    (hout : w.out = []) (herr : w.err = []) (hdirs : w.dirs = []) :
    Reaches c s w pos M (Ends c (obs (closeBoth (st2 os fs (.Dir_ref_entry d) (.File_ref_entry j) 0 0)) (.exit 4))) := by
  have hsolo : Solo w.os pps2 := by rw [hos]; exact solo2 ..
  refine (Sym.readDir h (symStep_of_isEcall F.hT) (fileReadOk_parts F.hok).1 (fileReadOk_parts F.hok).2.1
    F.hrD hsolo (by rw [hos]; exact h_arch henv) lookup_fd3
    (fst := fstOf (.Dir_ref_entry d) rdFl 0) (by rw [hos]; rfl) rfl (readable'_rd _ 0)).trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, ρ1, h1, -⟩
  refine (Sym.path h1 F.pD).trans ?_
  rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
  refine (closeBoth_run F h2 F.dc F.pD2 F.dd F.pD3 hsolo hdirs).mono ?_
  rintro s3 w3 p3 M3 ⟨-, rfl, ρ3, h3⟩
  have := F.de.ends (c := c) (pos := p3) h3 hout herr (u := 4) rfl
  simp only [hos] at this ⊢
  exact this

include F in
/-- **Either program does what `moveSpec` says** -/
theorem runs (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    ∃ k, Observe (runImage (Image.ofElfChunks cs n) wi c k) =
      some (moveSpec (os0 wi) (c.next 17) (c.next 18) (c.next (qOf cnt (os0 wi) (c.next 17) (c.next 18)))) := by
  simp only [runImage_eq]
  apply Reaches.ends
  refine (to_open F.hlay F.hseg F.hwf0 F.pA F.hreset F.hloop F.hvi F.hrf F.hE F.pB F.tT F.t17 F.tav F.twf
    F.pC hv c).trans ?_
  rintro s w pos M ⟨hos, hout, herr, hdirs, rfl, ρ, h⟩
  have henv : (os0 wi).oss_env = I0.oss_env := rfl
  -- the `openat` of `in`
  have e1 := Sym.openat (c := c) (pos := 17) h F.oIn F.o12 (by decide) (openArgs_in _) (by decide) (by decide)
    (by decide)
  rw [hos] at e1
  unfold moveSpec qOf
  generalize hr1 : callR (os0 wi) (.OS_OPEN (.CS_Some inPath) 0 none) inPath (c.next 17) = r1 at e1
  have hr1' : callR (os0 wi) cmdIn inPath (c.next 17) = r1 := hr1
  rw [hr1']
  cases r1 with
  | stop o => exact e1.stop hout herr
  | ret v o1 =>
  obtain ⟨pk, R⟩ := e1
  refine R.trans ?_
  rintro s1 w1 p1 M1 ⟨rfl, rfl, rfl, rfl⟩
  rcases open1_ret (os0_init wi) hr1' with ⟨hneg, hlo⟩ | ⟨rfl, fs1, ent, rfl⟩
  · -- `in` failed
    obtain ⟨ρ1, h1, hx1, -⟩ := Sym.afterCallIn (x := BitVec.ofInt 64 v)
      (w' := { w with os := o1, picks := pk }) h F.oav F.owf1 F.owfE (ofInt_err hneg hlo) rfl
    refine (F.e1.run h1 hx1 (ofInt_err hneg hlo).1).mono ?_
    rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
    simp only [hneg, if_true]
    exact F.ee1.ends h2 hout herr rfl
  simp only [show ¬ ((3 : Int) < 0) by decide, if_false]
  obtain ⟨ρ1, h1, -⟩ := Sym.retK (w' := { w with os := st1 (os0 wi) fs1 ent, picks := pk }) h F.oK rfl
  refine (Sym.path (c := c) (pos := 17 + 1) h1 F.pK1).trans ?_
  rintro s2 w2 p2 M2 ⟨rfl, rfl, h2⟩
  -- the `openat` of `out`
  have e13 : (s2.getX 13).toNat = 0x1a4 := by
    rw [h2.2.1.regs, F.q13, Term.eval_const]; rfl
  have e2 := Sym.openat (c := c) (pos := 18) h2 F.qOut F.q12 (by decide) (e13 ▸ openArgs_out) (by decide)
    (by decide) (by decide)
  generalize hr2 : callR (st1 (os0 wi) fs1 ent) (.OS_OPEN (.CS_Some outPath) 0x241 (some (.File_perm 0o644)))
    outPath (c.next 18) = r2 at e2
  have hr2' : callR (st1 (os0 wi) fs1 ent) cmdOut outPath (c.next 18) = r2 := hr2
  rw [hr2']
  cases r2 with
  | stop o => exact e2.stop hout herr
  | ret v2 o2 =>
  obtain ⟨pk2, R2⟩ := e2
  refine R2.trans ?_
  rintro s3 w3 p3 M3 ⟨rfl, rfl, rfl, rfl⟩
  rcases open2_ret (os0 wi) henv fs1 ent hr2' with ⟨hneg, hlo, fs2, rfl⟩ | ⟨rfl, fs2, j, rfl⟩
  · -- `out` failed: `close(3)`, exit 2
    simp only [hneg, if_true]
    obtain ⟨ρ3, h3, hx3, -⟩ := Sym.afterCallIn (x := BitVec.ofInt 64 v2)
      (w' := { w with os := st1 (os0 wi) fs2 ent, picks := pk2 }) h2 F.qav F.qwf1 F.qwfE (ofInt_err hneg hlo) rfl
    refine (F.e2.run h3 hx3 (ofInt_err hneg hlo).1).trans ?_
    rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
    refine (Sym.close h4 (symStep_of_isEcall F.ec2.ecall) F.ec2.r17 F.ec2.r10 (by decide) F.ec2.ok
      (solo1 _ _ _) pps1_fd3 hdirs).trans ?_
    rintro s5 w5 p5 M5 ⟨rfl, rfl, ρ5, h5, -⟩
    refine (Sym.path h5 F.pE2).mono ?_
    rintro s6 w6 p6 M6 ⟨rfl, rfl, h6⟩
    exact F.ee2.ends h6 hout herr rfl
  simp only [show ¬ ((4 : Int) < 0) by decide, if_false]
  obtain ⟨ρ3, h3, -⟩ := Sym.retK (w' := { w with os := st2 (os0 wi) fs2 ent (.File_ref_entry j) 0 0, picks := pk2 })
    h2 F.qK rfl
  refine (Sym.path (c := c) (pos := 18 + 1) h3 F.pK2).trans ?_
  rintro s4 w4 p4 M4 ⟨rfl, rfl, h4⟩
  have hR := h4.2.1.rebase 0 F.rb0 (h4.2.1.envFitsX F.en0 (by simp)) (h4.2.1.rfFits F.rf0)
  have hH : Sym F.Q _ F.H s4 { w with os := st2 (os0 wi) fs2 ent (.File_ref_entry j) 0 0, picks := pk2 } M4 :=
    ⟨h4.1, hR, h4.2.2⟩
  cases ent with
  | Dir_ref_entry d =>
    exact dir_case F (os0 wi) henv fs2 d j c hH rfl hout herr hdirs
  | File_ref_entry i =>
    show Reaches c s4 _ (18 + 1) M4 (Ends c (tailSpec (closeBoth (osAt (os0 wi) fs2 i j (cOf fs2 i).length))
      (c.next (22 + 2 * (((cOf fs2 i).length + cnt - 1) / cnt)))))
    refine loop F (os0 wi) henv fs2 i j c _ 0 0 s4 _ (18 + 1) M4 rfl ⟨?_, hout, herr, hdirs, rfl, ?_, Or.inl rfl, _, hH⟩
    · show st2 (os0 wi) fs2 _ _ 0 0 = st2 (os0 wi) (fsAt fs2 i j 0) _ _ 0 0
      simp [fsAt]
    · simp

end

/-! ## The obligation -/

/-- what `runs` gives, for a program whose reads ask for `cnt` bytes -/
def MovesBy (B : Image) (cnt : Nat) : Prop :=
  ∀ wi, wi.Valid → ∀ c, ∃ k, Observe (runImage B wi c k) =
    some (moveSpec (os0 wi) (c.next 17) (c.next 18) (c.next (qOf cnt (os0 wi) (c.next 17) (c.next 18))))

/-- **Two programs that do what `moveSpec` says** (the `unlink` reading the choice at different
positions): the second may replace the first. A run of the second with the choices `c` is matched
by a run of the first with `c` moved: the choice at the first's `unlink` is the one the second's
read. -/
theorem obligation_of_moves {B B' : Image} {cB cS : Nat} (hB : MovesBy B cB) (hS : MovesBy B' cS) :
    Obligation B B' := by
  intro wi hv _
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hS wi hv c
    exact ⟨k, _, hk⟩
  rintro o ⟨c, k, hk⟩
  obtain ⟨k', hk'⟩ := hS wi hv c
  have ho := observe_unique hk hk'
  subst ho
  have hq := qOf_ge cB (os0 wi) (c.next 17) (c.next 18)
  let c' : Choices := ⟨fun x => if x = qOf cB (os0 wi) (c.next 17) (c.next 18) then
    c.next (qOf cS (os0 wi) (c.next 17) (c.next 18)) else c.next x⟩
  have h17 : c'.next 17 = c.next 17 := if_neg (by omega)
  have h18 : c'.next 18 = c.next 18 := if_neg (by omega)
  obtain ⟨kb, hkb⟩ := hB wi hv c'
  rw [h17, h18] at hkb
  have hU : c'.next (qOf cB (os0 wi) (c.next 17) (c.next 18)) =
      c.next (qOf cS (os0 wi) (c.next 17) (c.next 18)) := if_pos rfl
  rw [hU] at hkb
  exact ⟨c', kb, hkb⟩

end RV64.User.Env.SymExec
