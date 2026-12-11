import T8SymIO

/-!
# What the two programs do, and the steps every run of them takes

* `spec os k`: the observation of a run on the initial state `os`, when the environment picks
  `k` for the `open` of `in`: the `open` leaves the modeled scope, fails (status 255), opens a
  directory (status 254) or a regular file (status: the sum of its bytes, low 8 bits);
* the start-up of a static musl program, to the `openat` (`to_open`, after task0005's `to_read`);
* `Sym.openat`: the `openat` itself, its outcome given by `openRes`;
* `Sym.readFile`, `Sym.readDir`, `Sym.close`: `read` of the open file or directory, `close`;
* `exit_doneT`: `exit_group`.
-/

namespace RV64.User.Env

open Sibyl

/-- the open file `in`, read up to `o`: `fst` is its description, `fs` the file system -/
def openedAt (os : dh_os_state) (fst : fid_state dh_dir_ref dh_file_ref) (fs : dir_heap_state) : dh_os_state :=
  { os with oss_fs_state := fs, oss_pid_table := ⟨[(pid1, pps3)]⟩,
            oss_fid_table := fmap_update I0.oss_fid_table (.FID 1, fst) }

theorem opened_eq (os : dh_os_state) (ent : entry dh_dir_ref dh_file_ref) (fs : dir_heap_state) :
    opened os ent fs = openedAt os (fst0 ent) fs := rfl

/-- `fst` at offset `o` -/
def atOfs (fst : fid_state dh_dir_ref dh_file_ref) (o : Nat) : fid_state dh_dir_ref dh_file_ref :=
  { fst with fids_offset := o }

theorem solo3 (os : dh_os_state) (fst : fid_state dh_dir_ref dh_file_ref) (fs : dir_heap_state) :
    Solo (openedAt os fst fs) pps3 := ⟨rfl, rfl⟩

theorem lookup3 : fmap_lookup pps3.pps_fd_table (.FD 3) = some { fds_fid := .FID 1, fds_FD_CLOEXEC := false } := by
  simp [pps3]

theorem lookupFid (os : dh_os_state) (fst : fid_state dh_dir_ref dh_file_ref) (fs : dir_heap_state) :
    fmap_lookup (openedAt os fst fs).oss_fid_table (.FID 1) = some fst := by
  simp [openedAt]

theorem openedAt_file {os : dh_os_state} {fst : fid_state dh_dir_ref dh_file_ref} {fs : dir_heap_state}
    (hops : os.oss_env.env_ops = dir_heap_ops) {i : dh_file_ref} (he : fst.fids_entry = .File_ref_entry i) :
    OpenFile (openedAt os fst fs) pps3 3 (.FID 1) fst i where
  solo := solo3 os fst fs
  ops := hops
  fd := by rw [lookup3]; rfl
  fid := lookupFid os fst fs
  entry := he

theorem osRead_openedAt (os : dh_os_state) (fst : fid_state dh_dir_ref dh_file_ref) (fs : dir_heap_state)
    (i : dh_file_ref) (len : Nat) :
    osRead (openedAt os fst fs) (.FID 1) fst i len =
      openedAt os (atOfs fst (fst.fids_offset + (readAt (fileOf fs i).dhf_contents fst.fids_offset len).length)) fs := by
  simp only [osRead, openedAt, fmap_update_update, atOfs]

theorem readable_atOfs (ent : entry dh_dir_ref dh_file_ref) (o : Nat) : Readable (atOfs (fst0 ent) o) := by
  unfold Readable atOfs fst0
  simp only
  rw [Sibyl.rdFlags_rd]; rfl

/-- the state after `close(3)` -/
def closed (os : dh_os_state) : dh_os_state :=
  { os with oss_pid_table := ⟨[(pid1, { pps3 with pps_fd_table := fmap_remove pps3.pps_fd_table (.FD 3) })]⟩ }

theorem view_fs {os os' : dh_os_state} (h : os'.oss_fs_state = os.oss_fs_state) : view os' = view os := by
  unfold view; rw [h]

/-- the sum of the bytes -/
def sumB (bs : List UInt8) : Nat := (bs.map (·.toNat)).sum

theorem sumB_take_succ (bs : List UInt8) (o : Nat) (h : o < bs.length) :
    sumB (bs.take (o + 1)) = sumB (bs.take o) + (bs[o]).toNat := by
  rw [show bs.take (o + 1) = bs.take o ++ [bs[o]] by rw [List.take_succ, List.getElem?_eq_getElem h]; rfl]
  simp only [sumB, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

/-- **What the two programs do.** The observation of a run from the initial state `os`, when the
environment picks `k` at the `open` of `in`. -/
def spec (os : dh_os_state) (k : Nat) : Observation :=
  match openRes os k with
  | .stop os' => ⟨view os', [], [], .unsupported LinuxAbi.SYS_openat⟩
  | .ret v os1 =>
    if v < 0 then ⟨view os1, [], [], .exit 255⟩ else
    match fmap_lookup os1.oss_fid_table (.FID 1) with
    | some fst => match fst.fids_entry with
      | .File_ref_entry i => ⟨view os1, [], [], .exit (sumB (fileOf os1.oss_fs_state i).dhf_contents % 256).toUInt8⟩
      | .Dir_ref_entry _ => ⟨view os1, [], [], .exit 254⟩
    | none => ⟨view os1, [], [], .exit 0⟩

/-- the initial state of the runs, whatever the image -/
def os0 (wi : WorldInput) : dh_os_state :=
  { dh_init_state .ARCH_LINUX true with
    oss_fs_state := buildTree wi.initTree (dh_init_state .ARCH_LINUX true).oss_fs_state }

theorem initWorld_os (img : Image) (wi : WorldInput) : (initWorld img wi).os = os0 wi := rfl

theorem os0_init (wi : WorldInput) : InitTables (os0 wi) := ⟨rfl, rfl, rfl⟩

theorem os0_ops (wi : WorldInput) : (os0 wi).oss_env.env_ops = dir_heap_ops := rfl
theorem os0_arch (wi : WorldInput) : (os0 wi).oss_env.env_arch = .ARCH_LINUX := rfl

/-- what an `open` returned, given by `openRes`: an error, or fd 3 on an entry -/
theorem openRes_ret {os : dh_os_state} (h : InitTables os) {k : Nat} {v : Int} {os1 : dh_os_state}
    (hr : openRes os k = .ret v os1) :
    (v < 0 ∧ 1 ≤ -v ∧ -v ≤ 4095) ∨ (v = 3 ∧ ∃ ent fs1, os1 = opened os ent fs1) := by
  unfold openRes at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  rename_i x xs hxs
  have hmem : ((x :: xs)[k % (xs.length + 1)]?).getD x ∈ sibylOutcomes os openCmd := by
    rw [hxs]
    have hl : k % (xs.length + 1) < (x :: xs).length := by simp; exact Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  generalize ((x :: xs)[k % (xs.length + 1)]?).getD x = y at hr hmem
  rcases open_outcomes h hmem with rfl | ⟨e, os2, rfl⟩ | ⟨ent, fs1, rfl⟩
  · cases hr
  · simp only at hr
    split at hr
    · rename_i v' hv
      simp only [OpenR.ret.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [retVal] at hv
      left
      cases hm : errnoOf e with
      | none => rw [hm] at hv; cases hv
      | some m =>
        rw [hm] at hv
        simp at hv
        subst hv
        have : 1 ≤ m ∧ m ≤ 4095 := by
          cases e <;> simp only [errnoOf, Option.some.injEq, reduceCtorEq] at hm <;> subst hm <;> decide
        omega
    · cases hr
  · simp only at hr
    split at hr
    · rename_i v' hv
      simp only [OpenR.ret.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [retVal, Option.some.injEq] at hv
      exact Or.inr ⟨hv.symm, ent, fs1, rfl⟩
    · cases hr

end RV64.User.Env

namespace RV64.User.Env.SymExec

open RV64.User Sibyl

/-! ## Start-up (task0005's `to_read`, keeping the directory handles too) -/

theorem doSyscall_tid_world {s : State} {w : World} {c : Choices} {pos : Nat} {M : Mem}
    (h : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address) :
    ∃ (p : Nat) (w' : World) (pos' : Nat),
      ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ =
        (.ok (), ⟨{ s.setX 10 (BitVec.ofInt 64 p) with pc := s.pc + 4 }, w', pos', M⟩) ∧
      w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧ w'.regions = w.regions ∧ w'.dirs = w.dirs := by
  rw [doSyscall_run h]
  rw [show (handlers LinuxAbi.SYS_set_tid_address).lookup LinuxAbi.SYS_set_tid_address =
      some (do SysM.ret (← tid)) from rfl]
  cases hp : w.pid with
  | some p =>
    refine ⟨p, w, pos, ?_, rfl, rfl, rfl, rfl, rfl⟩
    sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, tid, SysM.world_run, SysM.ret, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet]
    simp [hp, ReaderT.pure, StateT.pure, StateT.map, StateT.modifyGet, ReaderT.bind, StateT.bind,
      SysM.choice_run, SysM.modifyWorld_run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.pure] <;> rfl
  | none =>
    refine ⟨1 + c.next pos % (2 ^ 31 - 1), { w with pid := some (1 + c.next pos % (2 ^ 31 - 1)) },
      pos + 1, ?_, rfl, rfl, rfl, rfl, rfl⟩
    sysm_unfold [ExceptT.run, StateT.run, ReaderT.run, tid, SysM.world_run, SysM.ret, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, SysM.choice_run, SysM.modifyWorld_run, read, MonadReader.read,
      ReaderT.read, set, MonadStateOf.set, StateT.set]
    simp [hp, ReaderT.pure, StateT.pure, StateT.map, StateT.modifyGet, ReaderT.bind, StateT.bind,
      SysM.choice_run, SysM.modifyWorld_run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, ExceptT.pure] <;> rfl

theorem Reaches.tidW {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address))
    (hav : ss.avoids [(ss.vi.length, Term.const 0)] = true) (hwf : ss.afterCall.wf = true) :
    Reaches c s w pos M (fun s' w' _ M' => w'.os = w.os ∧ w'.out = w.out ∧ w'.err = w.err ∧
      w'.dirs = w.dirs ∧ ∃ ρ', Sym P ρ' ss.afterCall s' w' M') := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_set_tid_address := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  obtain ⟨p, w', pos', hsys, hos, hout, herr, hreg, hd⟩ :=
    doSyscall_tid_world (c := c) (pos := pos) (w := w) (M := M) e17
  refine ⟨1, _, w', pos', M, fun fuel => runIO_ecall hw hst hsys, hos, hout, herr, hd,
    _, by rw [hreg]; exact hrs,
    hrel.fresh (BitVec.ofInt 64 p) (by rw [SState.avoids_single _ _ _ (Term.const 0)]; exact hav) hwf, ?_⟩
  show (s.setX 10 (BitVec.ofInt 64 p)).mem = _
  unfold State.setX; split <;> exact hM

/-- runs of the executor chained -/
theorem Sym.path {c : Choices} {P : Prog} {ρ : Env} {a b : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ a s w M) (hp : SymPath P a b) :
    Reaches c s w pos M (fun s' w' pos' M' => w' = w ∧ pos' = pos ∧ Sym P ρ b s' w' M') := by
  induction hp generalizing s M with
  | refl => exact Reaches.refl ⟨rfl, rfl, h⟩
  | step hr _ ih =>
    refine (Reaches.sym (c := c) (pos := pos) h hr).trans ?_
    rintro s1 w1 pos1 M1 ⟨rfl, rfl, h1⟩
    exact ih h1

theorem initWorld_out (A : Image) (wi : WorldInput) : (initWorld A wi).out = [] := rfl
theorem initWorld_err (A : Image) (wi : WorldInput) : (initWorld A wi).err = [] := rfl
theorem initWorld_dirs (A : Image) (wi : WorldInput) : (initWorld A wi).dirs = [] := rfl

/-- **Start-up**: from the entry to the state `OP` (the `openat`), given the executor's runs -/
theorem to_open {cs : List Nat} {n : Nat} {L : Elf.Layout} {aLast ssH B0 bLast OP : SState}
    (hlay : Elf.layout ⟨chunkByte cs n, n⟩ = .ok L) (hseg : SegsOk n L = true)
    (hwf0 : (entrySState L).wf = true)
    (pA : SymPath (Prog.ofLayout cs n L) (entrySState L) aLast)
    {u7 u8 : Term} (hreset : resetOk aLast ssH [(6, Term.const 0), (7, u7), (8, u8)] = true)
    (hloop : argvLoopOk (Prog.ofLayout cs n L) ssH = true) (hvi : ssH.vi = argvVi)
    (hrf : ssH.rf = [(strJ, stackTop - 2 ^ 22, stackTop - 1)])
    (hE : lpE (Prog.ofLayout cs n L) ssH = B0)
    (pB : SymPath (Prog.ofLayout cs n L) B0 bLast) (tT : isEcall (Prog.ofLayout cs n L) bLast = true)
    (t17 : bLast.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address))
    (tav : bLast.avoids [(bLast.vi.length, Term.const 0)] = true) (twf : bLast.afterCall.wf = true)
    (pC : SymPath (Prog.ofLayout cs n L) bLast.afterCall OP)
    {wi : WorldInput} (hv : wi.Valid) (c : Choices) :
    Reaches c (entryState (Image.ofElfChunks cs n) wi c) (initWorld (Image.ofElfChunks cs n) wi)
      entryChoices (startMem (Image.ofElfChunks cs n) wi c)
      (fun s w _ M => w.os = os0 wi ∧ w.out = [] ∧ w.err = [] ∧ w.dirs = [] ∧
        ∃ ρ, Sym (Prog.ofLayout cs n L) ρ OP s w M) := by
  rw [image_ofElfChunks hlay]
  have h := start_sym (cs := cs) (n := n) (L := L) (c := c) hseg hwf0 hv
  refine (Sym.path h pA).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  have hinv := argv_reset (u6 := Term.const 0) (u7 := u7) (u8 := u8) (j := 0) hv rfl (fun _ _ => rfl) h
    (Nat.zero_le _) (by simp) hreset hvi hrf
  refine (argv_loop hv hloop _ 0 _ _ _ _ rfl hinv).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, _, h⟩
  rw [hE] at h
  refine (Sym.path h pB).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  refine (Reaches.tidW h (symStep_of_isEcall tT) t17 tav twf).trans ?_
  rintro _ _ _ _ ⟨hos, hout, herr, hd, _, h⟩
  refine (Sym.path h pC).mono ?_
  rintro _ _ _ _ ⟨rfl, rfl, h⟩
  exact ⟨hos, hout, herr, hd, _, h⟩

/-! ## `exit_group` -/

/-- `exit_group` with the status the executor holds in `a0`, whatever term it is. -/
theorem exit_doneT {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group)) (fuel : Nat) :
    runIO (fuel + 1) s w c pos M =
      .done w (.exit (((ss.reg 10).eval (ss.Γ ρ)).toNat % 256).toUInt8) "exit_group" := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_exit_group := by
    rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : s.getX 10 = (ss.reg 10).eval (ss.Γ ρ) := hrel.regs 10
  rw [runIO_ecall_done hw hst (doSyscall_exit_group (c := c) (pos := pos) (w := w) (M := M) e17), e10]

/-- The value of atom `j` is the value of its definition. -/
theorem gam_atom (ρ : Env) {defs : List Def} {j : Nat} {d : Def} (hd : defs[j]? = some d)
    (hw : d.wf j = true) : gam ρ (vals ρ defs) (.atom j) = d.eval (gam ρ (vals ρ defs)) ρ.mem := by
  have hj : j < defs.length := by
    rcases Nat.lt_or_ge j defs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hd; cases hd
  have hg : Grows (defs.take (j + 1)) defs := ⟨defs.drop (j + 1), (List.take_append_drop _ _).symm⟩
  obtain ⟨zs, hz⟩ := vals_grows ρ hg
  have ht : defs.take (j + 1) = defs.take j ++ [d] := by
    rw [List.take_succ, hd]; rfl
  rw [ht, vals_append] at hz
  have hl : (vals ρ (defs.take j)).length = j := by
    rw [vals_length, List.length_take]; omega
  show (vals ρ defs).getD j 0 = _
  rw [hz, List.append_assoc, Def.eval_append ρ _ _ (by rw [hl]; exact hw)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hl]

/-! ## Heads with variables the executor cannot bound -/

/-- `envFits`, except for the variables `skip` (the proof bounds them) and variables of full range -/
def envFitsX (ss ssT : SState) (F : List (Nat × Term)) (skip : List Nat) : Bool :=
  F.all fun p => skip.contains p.1 || match ssT.vi[p.1]? with
    | some v => (v.lo == 0 && v.hi == 2 ^ 64 - 1 && v.al == 1) || match factRange ss.vi ss.defs ss.facts p.2 with
      | some (lo, hi) => decide (v.lo ≤ lo) && decide (hi ≤ v.hi) && v.al == 1
      | none => false
    | none => true

theorem Rel.envFitsX {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {ssT : SState}
    {F : List (Nat × Term)} {skip : List Nat} (hok : envFitsX ss ssT F skip = true)
    (hskip : ∀ i ∈ skip, ∀ u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0) :
    ∀ i u v, lookupF F i = some u → ssT.vi[i]? = some v →
      v.lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ v.hi ∧ (u.eval (ss.Γ ρ)).toNat % v.al = 0 := by
  intro i u v hl hv
  have := List.all_eq_true.mp hok _ (lookupF_mem hl)
  simp only [Bool.or_eq_true] at this
  rcases this with hs | this
  · exact hskip i (by simpa using hs) u v hl hv
  rw [hv] at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with ⟨⟨h1, h2⟩, h3⟩ | this
  · have := (u.eval (ss.Γ ρ)).isLt
    refine ⟨by omega, by omega, by rw [h3]; exact Nat.mod_one _⟩
  split at this
  · rename_i lo hi hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    have hr' : lo ≤ (u.eval (ss.Γ ρ)).toNat ∧ (u.eval (ss.Γ ρ)).toNat ≤ hi :=
      factRange_sound (boundsOk ρ ss.vi ss.defs h.env) h.facts hr
    refine ⟨by omega, by omega, ?_⟩
    rw [this.2]; exact Nat.mod_one _
  · cases this

/-- the term names only variables below `n`, and no atoms -/
def varsBelow (t : Term) (n : Nat) : Bool :=
  t.ts.all fun p => match p.1 with | .var i => decide (i < n) | .atom _ => false

theorem eval_varsBelow {t : Term} {n : Nat} (h : varsBelow t n = true) {ρ ρ' : Env}
    (hv : ∀ i < n, ρ'.var i = ρ.var i) (vs vs' : List (BitVec 64)) :
    t.eval (gam ρ' vs) = t.eval (gam ρ vs') := by
  apply Term.eval_congr
  intro p hp
  have := List.all_eq_true.mp h p hp
  revert this
  rcases p with ⟨r, k⟩
  cases r with
  | var i => intro hi; simp only [decide_eq_true_eq] at hi; simp only [gam]; exact hv i hi
  | atom j => intro hj; cases hj

theorem rebase_var {ρ : Env} {F : List (Nat × Term)} {Γ : Ref → BitVec 64} {k : Nat}
    {m : BitVec 64 → BitVec 8} {n : Nat} (hF : F.all (fun p => decide (n ≤ p.1)) = true) (hn : n ≤ inBase) :
    ∀ i < n, (ρ.rebase F Γ k m).var i = ρ.var i := by
  intro i hi
  have hl : lookupF F i = none := by
    cases e : lookupF F i with
    | none => rfl
    | some u =>
      have := List.all_eq_true.mp hF _ (lookupF_mem e)
      simp only [decide_eq_true_eq] at this
      omega
  simp only [Env.rebase, hl, show ¬ inBase ≤ i by omega, if_false]

/-! ## A run's end -/

/-- the run from here ends with the observation `o` -/
def Ends (c : Choices) (o : Observation) (s : State) (w : World) (pos : Nat) (M : Mem) : Prop :=
  ∃ w' f why, (∀ fuel, runIO (fuel + 1) s w c pos M = .done w' f why) ∧ (⟨view w'.os, w'.out, w'.err, f⟩ : Observation) = o

theorem Reaches.ends {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem} {o : Observation}
    (h : Reaches c s w pos M (Ends c o)) : ∃ n, Observe (runIO n s w c pos M) = some o := by
  obtain ⟨n, s', w', p', M', e, w'', f, why, hd, ho⟩ := h
  refine ⟨0 + 1 + n, ?_⟩
  rw [e, hd 0]
  simp only [Observe, ho]

/-! ## `openat("in", O_RDONLY)` -/

/-- the facts about the state at the `openat` its proof needs -/
structure OpenFacts (P : Prog) (ss : SState) : Prop where
  ecall : symStep P ss = .ecall
  r17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_openat)
  r10 : ss.reg 10 = Term.const 0xffffffffffffff9c#64
  r11 : ss.reg 11 = Term.const 0x10200#64
  r12 : ss.reg 12 = Term.const 0x8000#64
  b0 : (readSym P ss.vi ss.mem (Term.const 0x10200#64) 1 ss.defs).1 = some (Term.const 105)
  b1 : (readSym P ss.vi ss.mem (Term.const 0x10201#64) 1 ss.defs).1 = some (Term.const 110)
  b2 : (readSym P ss.vi ss.mem (Term.const 0x10202#64) 1 ss.defs).1 = some (Term.const 0)
  a0 : accessOk P ss.vi ss.defs ss.rf (·.r) (Term.const 0x10200#64) 1 = true
  a1 : accessOk P ss.vi ss.defs ss.rf (·.r) (Term.const 0x10201#64) 1 = true
  a2 : accessOk P ss.vi ss.defs ss.rf (·.r) (Term.const 0x10202#64) 1 = true

theorem Rel.constByte {P : Prog} {ρ : Env} {ss : SState} {s : State} (h : Rel P ρ ss s) {a : BitVec 64}
    {k : BitVec 64} (hr : (readSym P ss.vi ss.mem (Term.const a) 1 ss.defs).1 = some (Term.const k)) :
    (s.mem a).toNat = k.toNat := by
  rcases hr' : readSym P ss.vi ss.mem (Term.const a) 1 ss.defs with ⟨t0, d'⟩
  rw [hr'] at hr
  simp only at hr
  subst hr
  have e := h.readByte (by simp [Term.const, Term.wf]) hr'
  rw [Term.eval_const, Term.eval_const] at e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_setWidth] at this
  rwa [Nat.mod_eq_of_lt (by have := (s.mem a).isLt; omega)] at this

theorem Sym.openat {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hf : OpenFacts P ss) :
    (∃ os', openRes w.os (c.next pos) = .stop os' ∧
      ∃ w' why, (∀ fuel, runIO (fuel + 1) s w c pos M = .done w' (.unsupported LinuxAbi.SYS_openat) why) ∧
        w'.os = os' ∧ w'.out = w.out ∧ w'.err = w.err) ∨
    (∃ v os', openRes w.os (c.next pos) = .ret v os' ∧ ∃ pk,
      Reaches c s w pos M (fun s' w' _ M' => s' = { s.setX 10 (BitVec.ofInt 64 v) with pc := s.pc + 4 } ∧
        w' = { w with os := os', picks := pk } ∧ M' = M)) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hf.ecall
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_openat := by rw [hrel.regs, hf.r17, Term.eval_const]; rfl
  have e10 : ((s.getX 10).setWidth 32).toInt = -100 := by rw [hrel.regs, hf.r10, Term.eval_const]; rfl
  have e11 : (s.getX 11).toNat = 0x10200 := by rw [hrel.regs, hf.r11, Term.eval_const]; rfl
  have e12 : (s.getX 12).toNat = 0x8000 := by rw [hrel.regs, hf.r12, Term.eval_const]; rfl
  have hacc : ∀ i < 3, SysM.inRegions w.regions (·.r) (0x10200 + i) 1 = true := by
    have hb := boundsOk ρ ss.vi ss.defs hrel.env
    intro i hi
    rw [hrs]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact accessOk_sound hb hrel.rf hf.a0
    · exact accessOk_sound hb hrel.rf hf.a1
    · exact accessOk_sound hb hrel.rf hf.a2
  have hb : ∀ (j : Nat) (k : BitVec 64), j < 3 →
      (readSym P ss.vi ss.mem (Term.const (BitVec.ofNat 64 (0x10200 + j))) 1 ss.defs).1 = some (Term.const k) →
      (M.read (BitVec.ofNat 64 (0x10200 + j))).toNat = k.toNat := by
    intro j k _ hr
    rw [← hM]; exact hrel.constByte hr
  have hsys := doSyscall_openat (c := c) (pos := pos) (w := w) (M := M) e17 e10 e11 e12 hacc
    (hb 0 _ (by omega) hf.b0) (hb 1 _ (by omega) hf.b1) (hb 2 _ (by omega) hf.b2)
  unfold OpenStep at hsys
  split at hsys
  · rename_i os' hr
    obtain ⟨why, σ', e, hos, hout, herr⟩ := hsys
    exact Or.inl ⟨os', hr, σ'.w, why, fun fuel => runIO_ecall_done hw hst e, hos, hout, herr⟩
  · rename_i v os' hr
    obtain ⟨pk, e⟩ := hsys
    exact Or.inr ⟨v, os', hr, pk, 1, _, _, _, _, fun fuel => runIO_ecall hw hst e, rfl, rfl, rfl⟩

end RV64.User.Env.SymExec
