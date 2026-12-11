import RISCV.User.Env.Task

/-!
# The file-system calls of `move`, in the SibylFS model

The two programs make the same calls on the same model states, except in the copy loop. This
module computes what the model allows for each of them:

* `callOut os cmd k`: the outcome a call takes when the choice stream gives `k` (`none`: the run
  ends as unsupported). Both programs consult the stream at each call in the same way, so equal
  choices give equal outcomes; nothing more needs to be known about most calls.
* `open`: a successful open adds fd `n` (the smallest free one) for a new open file description
  (`openOk`); a failed one changes only the file system.
* `close` of an open fd has one outcome; `read` through a description of a directory has one
  outcome, `EISDIR`; `unlink` succeeds with `RV_none` or fails.
* `osAt`: the state after the first `p` bytes of `in` have been copied to `out`, whatever the
  sizes of the reads and writes that did it.
-/

namespace Benchmark.Task0009

open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SysM

abbrev PPS := per_process_state dh_dir_ref
abbrev FST := fid_state dh_dir_ref dh_file_ref
abbrev Outcome9 := Option (error_or_value ret_value × dh_os_state)

/-! ## Picking an outcome -/

/-- the outcome of `cmd` in `os` that the choice `k` picks; `none`: the run ends unsupported -/
def callOut (os : dh_os_state) (cmd : ty_os_command) (k : Nat) : Outcome9 :=
  match sibylOutcomes os cmd with
  | [] => none
  | x :: xs => ((x :: xs)[k % (xs.length + 1)]?).getD x

theorem callOut_mem {os : dh_os_state} {cmd : ty_os_command} {k : Nat} {ev os'}
    (h : callOut os cmd k = some (ev, os')) : some (ev, os') ∈ sibylOutcomes os cmd := by
  unfold callOut at h
  split at h
  · cases h
  · rename_i x xs e
    rw [e]
    have hk : k % (xs.length + 1) < (x :: xs).length := by simp; exact Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem hk, Option.getD_some] at h
    rw [← h]; exact List.getElem_mem hk

theorem callOut_single {os : dh_os_state} {cmd : ty_os_command} {x : Outcome9}
    (h : sibylOutcomes os cmd = [x]) (k : Nat) : callOut os cmd k = x := by
  unfold callOut; rw [h]; simp [Nat.mod_one]

/-- a SibylFS call: unsupported when the picked outcome is special (or there is none), otherwise
the outcome, one choice consumed -/
theorem sibyl_callOut (nr : Nat) (cmd : ty_os_command) (c : Choices) (σ : Sys) :
    (callOut σ.w.os cmd (c.next σ.pos) = none ∧
      ∃ why σ', SysM.sibyl nr cmd c σ = (.error (.unsupported nr, why), σ') ∧ σ'.w.os = σ.w.os) ∨
    ∃ ev os, callOut σ.w.os cmd (c.next σ.pos) = some (ev, os) ∧ ∃ pk,
      SysM.sibyl nr cmd c σ =
        (.ok ev, { σ with w := { σ.w with os, picks := pk }, pos := σ.pos + 1 }) := by
  rw [sibyl_run]
  unfold callOut
  cases hl : sibylOutcomes σ.w.os cmd with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    simp only [pick, unsupported, finish, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, liftM,
      monadLift, MonadLift.monadLift, pure, StateT.pure]
    exact ⟨_, _, rfl, rfl⟩
  | cons x xs =>
    have hp : ∃ pk, pick (x :: xs) nr "SibylFS" c σ =
        (.ok (((x :: xs)[c.next σ.pos % (xs.length + 1)]?).getD x),
          { σ with w := { σ.w with picks := pk }, pos := σ.pos + 1 }) := by
      unfold pick choice
      by_cases h : xs = [] <;>
        simp [h, bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, get,
          getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
          pure, ReaderT.pure, ExceptT.pure, StateT.pure, Functor.map, StateT.map, read, readThe,
          MonadReaderOf.read, ReaderT.read, set, MonadStateOf.set, StateT.set, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet]
      · exact ⟨σ.w.picks, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨pk, hp⟩ := hp
    rw [hp]
    dsimp only
    generalize ((x :: xs)[c.next σ.pos % (xs.length + 1)]?).getD x = g
    cases g with
    | none =>
      left
      refine ⟨rfl, ?_⟩
      simp only [unsupported, finish, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, liftM,
        monadLift, MonadLift.monadLift, pure, StateT.pure]
      exact ⟨_, _, rfl, rfl⟩
    | some p =>
      right
      obtain ⟨ev, os⟩ := p
      exact ⟨ev, os, rfl, pk, rfl⟩

/-! ## One process -/

theorem lookup_pps {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩) :
    lookup_per_process_state os pid1 = pps := by
  simp only [lookup_per_process_state, h, fmap_lookup_single]; rfl

theorem update_run {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    (rs : ty_pps_pid_run_state) :
    update_run_state os pid1 rs =
      { os with oss_pid_table := ⟨[(pid1, { pps with pps_pid_run_state := rs })]⟩ } := by
  simp only [update_run_state, lookup_pps h, h, fmap_update_single]

/-- what a state reached by the internal step contributes to `sibylOutcomes` -/
def contrib : dh_os_state_or_special → List Outcome9
  | .OS_special .. => [none]
  | .OS_normal s2 =>
    (dh_allowed_results_for_pid pid1 s2).flatMap fun ev =>
      (dh_trans s2 (.OS_RETURN pid1 ev)).filterMap fun
        | .OS_normal s3 => some (some (ev, s3))
        | _ => none

theorem outcomes_eq {os : dh_os_state} {pps : PPS} (hs : Solo os pps) (cmd : ty_os_command) :
    sibylOutcomes os cmd =
      (os_trans_pid_core os.oss_env (update_run_state os pid1 (.BLOCKED_CALL cmd)) pid1 cmd).reverse.flatMap
        contrib := by
  have h1 := update_run hs.table (.BLOCKED_CALL cmd)
  unfold sibylOutcomes
  rw [trans_call hs]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau rfl rfl, ← h1]
  rfl

theorem contrib_normal {s2 : dh_os_state} {pps : PPS} (h : s2.oss_pid_table = ⟨[(pid1, pps)]⟩)
    {ev : error_or_value ret_value} (hr : pps.pps_pid_run_state = .PENDING_RETURN ev) :
    contrib (.OS_normal s2) =
      [some (ev, { s2 with oss_pid_table := ⟨[(pid1, { pps with pps_pid_run_state := .RUNNING })]⟩ })] := by
  obtain ⟨hal, hret⟩ := trans_return h hr
  simp only [contrib, hal, hret, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filterMap_cons, List.filterMap_nil]

theorem pps_running {pps : PPS} (h : pps.pps_pid_run_state = .RUNNING) (rs : ty_pps_pid_run_state) :
    ({ ({ pps with pps_pid_run_state := rs } : PPS) with pps_pid_run_state := .RUNNING } : PPS) = pps := by
  cases pps; simp only at h ⊢; rw [h]


/-! ## The monad -/

theorem normal_of_bind {ι α β : Type} {m : fsmonad ι α} {f : α → fsmonad ι β} {s s' : ι} {b : β}
    (h : .Normal_state s' b ∈ run_fsmonad (m >>= f) s) :
    ∃ s1 a, .Normal_state s1 a ∈ run_fsmonad m s ∧ .Normal_state s' b ∈ run_fsmonad (f a) s1 := by
  rw [mem_run_bind] at h
  obtain ⟨x, hx, hy⟩ := h
  cases x with
  | Normal_state s1 a => exact ⟨s1, a, hx, hy⟩
  | Error_state _ _ => simp [fsm_bind_process_single_state] at hy
  | Special_state _ _ => simp [fsm_bind_process_single_state] at hy

theorem run_get {ι α : Type} (f : ι → fsmonad ι α) (s : ι) :
    run_fsmonad (fsm_get_state >>= f) s = (run_fsmonad (f s) s).reverse := by
  show finset_bigunion_image _ _ = _
  simp [finset_bigunion_image, fsm_get_state, fsm_normal, run_fsmonad, finset_singleton,
    fsm_bind_process_single_state]

theorem truncate_normal {env : dh_environment} {rp : res_name dh_dir_ref dh_file_ref} {fl : UInt32}
    {ent : entry dh_dir_ref dh_file_ref} {s s' : dir_heap_state} {r : entry dh_dir_ref dh_file_ref × Finset open_flag}
    (h : .Normal_state s' r ∈ run_fsmonad (fsop_open_core_truncate env rp fl ent) s) :
    r.2 = (architecture_of_ty_arch env.env_arch).arch_open_flags_of_int fl ∧
      (finset_mem .O_TRUNC r.2 = true → ∃ i, r.1 = .File_ref_entry i) := by
  unfold fsop_open_core_truncate at h
  rw [run_get, List.mem_reverse] at h
  dsimp only at h
  by_cases ht : finset_mem open_flag.O_TRUNC ((architecture_of_ty_arch env.env_arch).arch_open_flags_of_int fl) = true
  · rw [if_pos ht] at h
    cases ent with
    | Dir_ref_entry d => simp [run_fsmonad, fsm_special, finset_singleton] at h
    | File_ref_entry i =>
      simp only [run_fsm_put_state_return, List.mem_singleton, monad_state.Normal_state.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  · rw [if_neg ht] at h
    simp only [run_fsm_return, List.mem_singleton, monad_state.Normal_state.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, fun h => absurd h ht⟩

/-- a successful open returns the flags of its argument, and a regular file when it truncates -/
theorem fsop_open_normal {env : dh_environment} {rp : res_name dh_dir_ref dh_file_ref} {fl : UInt32}
    {mode : Option file_perm} {fs fs' : dir_heap_state} {ent : entry dh_dir_ref dh_file_ref}
    {ofl : Finset open_flag}
    (h : .Normal_state fs' (ent, ofl) ∈ run_fsmonad (fsop_open env rp fl mode) fs) :
    ofl = (architecture_of_ty_arch env.env_arch).arch_open_flags_of_int fl ∧
      (finset_mem .O_TRUNC ofl = true → ∃ i, ent = .File_ref_entry i) := by
  unfold fsop_open at h
  rw [run_get, List.mem_reverse] at h
  obtain ⟨_, _, _, h⟩ := normal_of_bind h
  obtain ⟨_, _, _, h⟩ := normal_of_bind h
  unfold fsop_open_core at h
  obtain ⟨_, _, _, h⟩ := normal_of_bind h
  obtain ⟨_, r, h3, h⟩ := normal_of_bind h
  have := truncate_normal h3
  simp only [run_fsm_return, List.mem_singleton, monad_state.Normal_state.injEq] at h
  obtain ⟨-, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact this

/-! ## `open` -/

/-- the state after an open that resolved to `ent`, with flags `ofl`, leaving the file system
`fs`: fd `n` for the new open file description `f`, at offset 0 -/
def openOs (os : dh_os_state) (pps : PPS) (fs : dir_heap_state) (n f : Nat)
    (ent : entry dh_dir_ref dh_file_ref) (ofl : Finset open_flag) : dh_os_state :=
  { os with
    oss_fs_state := fs
    oss_pid_table := ⟨[(pid1, { pps with pps_fd_table := (fmap_update pps.pps_fd_table
      (.FD n, { fds_fid := .FID f, fds_FD_CLOEXEC := finset_mem .O_CLOEXEC ofl })) })]⟩
    oss_fid_table := fmap_update os.oss_fid_table
      (.FID f, { fids_offset := 0, fids_entry := ent, fids_oflags := ofl, fids_open_or_closed := .FID_OPEN }) }

theorem env_perm_arch (s : dh_os_state) (env : dh_environment) :
    (update_env_permissions_for_pid s pid1 env).env_arch = env.env_arch := rfl

/-- **The outcomes of `open`**: special, an error that changes at most the file system, or fd `n`
(the smallest free one) for a new open file description. -/
theorem open_outcome {os : dh_os_state} {pps : PPS} (hs : Solo os pps)
    (harch : os.oss_env.env_arch = .ARCH_LINUX) {p : ByteSeq} {fl : UInt32} {mode : Option file_perm}
    (h2 : path_starts_with_exactly_two_slashes (.CS_Some p) = false) {x : Outcome9}
    (hx : x ∈ sibylOutcomes os (.OS_OPEN (.CS_Some p) fl mode)) :
    x = none ∨ (∃ e fs, x = some (.Error e, { os with oss_fs_state := fs })) ∨
    ∃ fs ent, x = some (.Value (.RV_num (dest_FD (get_smallest_free_fd pid1 os))),
        openOs os pps fs (dest_FD (get_smallest_free_fd pid1 os)) (dest_FID (get_free_fid os)) ent
          (linux_arch.arch_open_flags_of_int fl)) ∧
      (finset_mem .O_TRUNC (linux_arch.arch_open_flags_of_int fl) = true → ∃ i, ent = .File_ref_entry i) := by
  rw [outcomes_eq hs] at hx
  have hs1 := update_run hs.table (.BLOCKED_CALL (.OS_OPEN (.CS_Some p) fl mode))
  generalize update_run_state os pid1 (.BLOCKED_CALL (.OS_OPEN (.CS_Some p) fl mode)) = s1 at hs1 hx
  subst hs1
  simp only [os_trans_pid_core, paths_of_ty_os_command, List.any_cons, List.any_nil, h2,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, os_run_os_command, os_open,
    List.mem_flatMap, List.mem_reverse, mem_finset_image] at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, hc⟩ := hx
  cases y with
  | Special_state ss msg => left; simpa [contrib] using hc
  | Error_state fs e =>
    right; left
    simp only at hc
    have ht : (update_pending_return_and_fs_state
        { os with oss_pid_table := ⟨[(pid1, { pps with pps_pid_run_state := .BLOCKED_CALL (.OS_OPEN (.CS_Some p) fl mode) })]⟩ }
        pid1 (.Error e) fs).oss_pid_table =
        ⟨[(pid1, { pps with pps_pid_run_state := .PENDING_RETURN (.Error e) })]⟩ := by
      simp only [update_pending_return_and_fs_state, lookup_per_process_state, fmap_lookup_single,
        fmap_update_single]; rfl
    rw [contrib_normal ht rfl, List.mem_singleton] at hc
    refine ⟨e, fs, ?_⟩
    rw [hc, pps_running hs.running]
    simp only [update_pending_return_and_fs_state]
    rw [← hs.table]
  | Normal_state fs r =>
    right; right
    obtain ⟨ent, ofl⟩ := r
    obtain ⟨hofl, htr⟩ := fsop_open_normal hy
    rw [env_perm_arch, harch] at hofl
    simp only [architecture_of_ty_arch] at hofl
    subst hofl
    refine ⟨fs, ent, ?_, htr⟩
    simp only [create_fd, get_smallest_free_fd, get_free_fid, lookup_per_process_state,
      fmap_lookup_single, fmap_update_single, Option.getD_some] at hc
    rw [contrib_normal rfl rfl, List.mem_singleton] at hc
    rw [hc]
    have hr := hs.running
    have ht := hs.table
    simp only [openOs, get_smallest_free_fd, get_free_fid, lookup_per_process_state, ht,
      fmap_lookup_single, Option.getD_some]
    cases pps
    simp only at hr ⊢
    subst hr
    rfl

/-! ## The tables of the runs -/

/-- the state the initial world starts from, before the file tree is built -/
def I0 : dh_os_state := dh_init_state .ARCH_LINUX true

/-- process 1 in the initial state -/
def pps0 : PPS := lookup_per_process_state I0 pid1

/-- the description of the standard streams in the initial state -/
def fst00 : FST := match I0.oss_fid_table.bindings with
  | [(_, x)] => x
  | _ => { fids_offset := 0, fids_entry := .File_ref_entry (.File_ref (.Inode 0)), fids_oflags := [],
           fids_open_or_closed := .FID_OPEN }

theorem I0_fid : I0.oss_fid_table = ⟨[(.FID 0, fst00)]⟩ := rfl
theorem I0_pid : I0.oss_pid_table = ⟨[(pid1, pps0)]⟩ := rfl

/-- the tables of `os` are those of the initial state; its file system may be any -/
structure InitTables (os : dh_os_state) : Prop where
  pid : os.oss_pid_table = I0.oss_pid_table
  fid : os.oss_fid_table = I0.oss_fid_table
  env : os.oss_env = I0.oss_env

theorem InitTables.solo {os : dh_os_state} (h : InitTables os) : Solo os pps0 :=
  ⟨by rw [h.pid]; rfl, rfl⟩

/-- the paths and the calls -/
def inPath : ByteSeq := [105, 110]
def outPath : ByteSeq := [111, 117, 116]
def rdFl : Finset open_flag := linux_arch.arch_open_flags_of_int 0
def wrFl : Finset open_flag := linux_arch.arch_open_flags_of_int 0x241
def cmdIn : ty_os_command := .OS_OPEN (.CS_Some inPath) 0 none
def cmdOut : ty_os_command := .OS_OPEN (.CS_Some outPath) 0x241 (some (.File_perm 0o644))
def cmdUnlink : ty_os_command := .OS_UNLINK (.CS_Some inPath)

theorem rdFl_cloexec : finset_mem .O_CLOEXEC rdFl = false := by decide
theorem wrFl_cloexec : finset_mem .O_CLOEXEC wrFl = false := by decide
theorem wrFl_trunc : finset_mem .O_TRUNC wrFl = true := by decide
theorem wrFl_append : finset_mem .O_APPEND wrFl = false := by decide

def fdsOf (f : Nat) : fd_state := { fds_fid := .FID f, fds_FD_CLOEXEC := false }

/-- an open file description for reading or writing `ent` at `o` -/
def fstOf (ent : entry dh_dir_ref dh_file_ref) (ofl : Finset open_flag) (o : Nat) : FST :=
  { fids_offset := o, fids_entry := ent, fids_oflags := ofl, fids_open_or_closed := .FID_OPEN }

/-- process 1 with `in` open as fd 3, and with `out` open as fd 4 -/
def pps1 : PPS := { pps0 with pps_fd_table := fmap_update pps0.pps_fd_table (.FD 3, fdsOf 1) }
def pps2 : PPS := { pps1 with pps_fd_table := fmap_update pps1.pps_fd_table (.FD 4, fdsOf 2) }

/-- the state after the `open` of `in` -/
def st1 (os : dh_os_state) (fs : dir_heap_state) (ent : entry dh_dir_ref dh_file_ref) : dh_os_state :=
  { os with oss_fs_state := fs, oss_pid_table := ⟨[(pid1, pps1)]⟩,
            oss_fid_table := ⟨[(.FID 0, fst00), (.FID 1, fstOf ent rdFl 0)]⟩ }

/-- the state with both open: `in` (`entA`) at `pa`, `out` (`entB`) at `pb` -/
def st2 (os : dh_os_state) (fs : dir_heap_state) (entA entB : entry dh_dir_ref dh_file_ref) (pa pb : Nat) :
    dh_os_state :=
  { os with oss_fs_state := fs, oss_pid_table := ⟨[(pid1, pps2)]⟩,
            oss_fid_table := ⟨[(.FID 0, fst00), (.FID 1, fstOf entA rdFl pa), (.FID 2, fstOf entB wrFl pb)]⟩ }

theorem fd3_eq : smallest_free_nat (fun n => !fmap_in_dom (ty_fd.FD n) pps0.pps_fd_table) 0
    (fmap_size pps0.pps_fd_table) = 3 := by
  have hs : fmap_size pps0.pps_fd_table = 3 := rfl
  rw [hs, smallest_free_nat, if_neg (by decide), smallest_free_nat, if_neg (by decide), smallest_free_nat,
    if_neg (by decide), smallest_free_nat, if_pos (by decide)]

theorem fd4_eq : smallest_free_nat (fun n => !fmap_in_dom (ty_fd.FD n) pps1.pps_fd_table) 0
    (fmap_size pps1.pps_fd_table) = 4 := by
  have hs : fmap_size pps1.pps_fd_table = 4 := rfl
  rw [hs, smallest_free_nat, if_neg (by decide), smallest_free_nat, if_neg (by decide), smallest_free_nat,
    if_neg (by decide), smallest_free_nat, if_neg (by decide), smallest_free_nat, if_pos (by decide)]

/-- **The `open` of `in`** -/
theorem open1_outcome {os : dh_os_state} (h : InitTables os) {x : Outcome9}
    (hx : x ∈ sibylOutcomes os cmdIn) :
    x = none ∨ (∃ e fs, x = some (.Error e, { os with oss_fs_state := fs })) ∨
    ∃ fs ent, x = some (.Value (.RV_num 3), st1 os fs ent) := by
  have harch : os.oss_env.env_arch = .ARCH_LINUX := by rw [h.env]; rfl
  rcases open_outcome h.solo harch (by decide) hx with h1 | h1 | ⟨fs, ent, rfl, -⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · right; right
    refine ⟨fs, ent, ?_⟩
    have e1 : dest_FD (get_smallest_free_fd pid1 os) = 3 := by
      simp only [get_smallest_free_fd, lookup_per_process_state, h.pid, I0_pid, fmap_lookup_single,
        Option.getD_some, dest_FD]
      exact fd3_eq
    have e2 : dest_FID (get_free_fid os) = 1 := by
      simp only [get_free_fid, h.fid]; rfl
    rw [e1, e2]
    simp only [openOs, st1]
    obtain ⟨hp, hf, he⟩ := h
    rw [hf]
    rfl

theorem solo1 (os : dh_os_state) (fs : dir_heap_state) (ent : entry dh_dir_ref dh_file_ref) :
    Solo (st1 os fs ent) pps1 := ⟨rfl, rfl⟩

/-- **The `open` of `out`** -/
theorem open2_outcome (os : dh_os_state) (henv : os.oss_env = I0.oss_env) (fs1 : dir_heap_state)
    (ent : entry dh_dir_ref dh_file_ref) {x : Outcome9}
    (hx : x ∈ sibylOutcomes (st1 os fs1 ent) cmdOut) :
    x = none ∨ (∃ e fs, x = some (.Error e, st1 os fs ent)) ∨
    ∃ fs j, x = some (.Value (.RV_num 4), st2 os fs ent (.File_ref_entry j) 0 0) := by
  have harch : (st1 os fs1 ent).oss_env.env_arch = .ARCH_LINUX := by
    show os.oss_env.env_arch = _; rw [henv]; rfl
  rcases open_outcome (solo1 os fs1 ent) harch (by decide) hx with h1 | ⟨e, fs, rfl⟩ | ⟨fs, ent2, rfl, ht⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨e, fs, rfl⟩)
  · right; right
    obtain ⟨j, rfl⟩ := ht wrFl_trunc
    refine ⟨fs, j, ?_⟩
    have e1 : dest_FD (get_smallest_free_fd pid1 (st1 os fs1 ent)) = 4 := by
      simp only [get_smallest_free_fd, lookup_per_process_state, st1, fmap_lookup_single,
        Option.getD_some, dest_FD]
      exact fd4_eq
    have e2 : dest_FID (get_free_fid (st1 os fs1 ent)) = 2 := by
      simp only [get_free_fid, st1]; rfl
    rw [e1, e2]
    simp only [openOs, st2, st1]
    rfl

/-! ## `close`, and `read` of a directory (after task0008's) -/

/-- the state after `close(fd)` -/
def closeOs (os : dh_os_state) (pps : PPS) (fd : Nat) : dh_os_state :=
  { os with oss_pid_table := ⟨[(pid1, { pps with pps_fd_table := fmap_remove pps.pps_fd_table (.FD fd) })]⟩ }

theorem sibylOutcomes_close {os : dh_os_state} {pps : PPS} (h : Solo os pps)
    {fd : Nat} {fds : fd_state} (hfd : fmap_lookup pps.pps_fd_table (.FD fd) = some fds) :
    sibylOutcomes os (.OS_CLOSE (.FD fd)) = [some (.Value .RV_none, closeOs os pps fd)] := by
  unfold sibylOutcomes
  rw [trans_call h]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau rfl rfl]
  simp only [os_trans_pid_core, paths_of_ty_os_command, List.any_nil,
    Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command, os_close, lookup_per_process_state,
    fmap_lookup_single, Option.getD_some, hfd, fmap_update_single]
  simp only [finset_singleton, List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  obtain ⟨hal, hret⟩ := trans_return (os := { os with oss_pid_table := ⟨[(pid1, { pps with
    pps_pid_run_state := .PENDING_RETURN (.Value .RV_none),
    pps_fd_table := fmap_remove pps.pps_fd_table (.FD fd) })]⟩ }) rfl rfl
  rw [hal, List.flatMap_singleton, hret]
  simp only [List.filterMap_cons, List.filterMap_nil, closeOs]
  rw [← h.running]

theorem run_pread_dir {env : dh_environment} (harch : env.env_arch = .ARCH_LINUX) {fs : dir_heap_state}
    {d : dh_dir_ref} {len o : Nat} :
    run_fsmonad (fsop_pread env (.Dir_ref_entry d) len (Int.ofNat o)) fs = [.Error_state fs .EISDIR] := by
  have ha : architecture_of_ty_arch env.env_arch = linux_arch := by rw [harch]; rfl
  unfold fsop_pread fsop_pread_checks
  simp only [ha]
  rfl

def Readable' (fst : FST) : Prop :=
  (finset_mem open_flag.O_RDONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true

theorem sibylOutcomes_read_dir {os : dh_os_state} {pps : PPS} (h : Solo os pps)
    (harch : os.oss_env.env_arch = .ARCH_LINUX)
    {fd : Nat} {fds : fd_state} (hfd : fmap_lookup pps.pps_fd_table (.FD fd) = some fds)
    {fst : FST} (hfid : fmap_lookup os.oss_fid_table fds.fds_fid = some fst)
    {d : dh_dir_ref} (hent : fst.fids_entry = .Dir_ref_entry d) (hr : Readable' fst) (len : Nat) :
    sibylOutcomes os (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd) len)) = [some (.Error .EISDIR, os)] := by
  unfold sibylOutcomes
  rw [trans_call h]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau rfl rfl]
  have hl : ∀ q : PPS, q.pps_fd_table = pps.pps_fd_table →
      lookup_fid_of_fd { os with oss_pid_table := ⟨[(pid1, q)]⟩ } pid1 (.FD fd) =
      some (fds.fds_fid, fst) := by
    intro q hq
    simp [lookup_fid_of_fd, lookup_per_process_state, hq, hfd, hfid]
  simp only [os_trans_pid_core, paths_of_ty_os_command, paths_of_ty_os_ext_command, List.any_nil,
    Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command, os_read]
  rw [hl { pps with pps_pid_run_state := .BLOCKED_CALL (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd) len)) } rfl]
  simp only
  simp only [show (finset_mem open_flag.O_RDONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true from hr,
    Bool.true_or, Bool.not_true, Bool.false_eq_true, if_false, hent]
  rw [run_pread_dir (by simp only [update_env_permissions_for_pid]; exact harch)]
  simp only [finset_image, List.map_cons, List.map_nil, os_determinise, finset_is_empty, finset_any, List.any_cons, List.any_nil]
  simp [update_pending_return_and_fs_state, lookup_per_process_state, get_run_state]
  obtain ⟨hal, hret⟩ := trans_return (os := { os with oss_pid_table := ⟨[(pid1, { pps with
    pps_pid_run_state := .PENDING_RETURN (.Error .EISDIR) })]⟩ }) rfl rfl
  rw [hal, List.flatMap_singleton, hret]
  simp only [List.filterMap_cons, List.filterMap_nil]
  obtain ⟨ht, hrun⟩ := h
  rw [← hrun]
  cases os; cases ht; rfl

/-! ## `unlink` -/

theorem unlink_core_normal {env : dh_environment} {rp : res_name dh_dir_ref dh_file_ref}
    {s s' : dir_heap_state} {v : ret_value}
    (h : .Normal_state s' v ∈ run_fsmonad (fsop_unlink_core env rp) s) : v = .RV_none := by
  unfold fsop_unlink_core at h
  rw [run_get, List.mem_reverse] at h
  dsimp only at h
  split at h
  · simp only [run_fsm_put_state, List.mem_singleton, monad_state.Normal_state.injEq] at h
    exact h.2
  · simp [run_fsmonad, fsm_special, finset_singleton] at h

theorem unlink_normal {env : dh_environment} (harch : env.env_arch = .ARCH_LINUX)
    {rp : res_name dh_dir_ref dh_file_ref} {s s' : dir_heap_state} {v : ret_value}
    (h : .Normal_state s' v ∈ run_fsmonad (fsop_unlink env rp) s) : v = .RV_none := by
  unfold fsop_unlink at h
  have hm : is_mac_os_x_arch env = false := by simp [is_mac_os_x_arch, harch]
  rw [hm] at h
  have h' : .Normal_state s' v ∈ run_fsmonad (fsop_unlink_checks env rp >>= fun _ => fsop_unlink_core env rp) s := by
    split at h
    · rename_i hc; simp at hc
    · exact h
  obtain ⟨_, _, _, h2⟩ := normal_of_bind h'
  exact unlink_core_normal h2

/-- **The outcomes of `unlink`**: special, an error, or success (`RV_none`) -/
theorem unlink_outcome {os : dh_os_state} {pps : PPS} (hs : Solo os pps)
    (harch : os.oss_env.env_arch = .ARCH_LINUX) {x : Outcome9}
    (hx : x ∈ sibylOutcomes os cmdUnlink) :
    x = none ∨ (∃ e os', x = some (.Error e, os')) ∨ ∃ os', x = some (.Value .RV_none, os') := by
  rw [outcomes_eq hs] at hx
  have hs1 := update_run hs.table (.BLOCKED_CALL cmdUnlink)
  generalize update_run_state os pid1 (.BLOCKED_CALL cmdUnlink) = s1 at hs1 hx
  subst hs1
  simp only [os_trans_pid_core, cmdUnlink, paths_of_ty_os_command, List.any_cons, List.any_nil,
    show path_starts_with_exactly_two_slashes (.CS_Some inPath) = false by decide,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, os_run_os_command, os_run_fs_command,
    List.mem_flatMap, List.mem_reverse, mem_finset_image, fs_trans, ty_fs_command_to_fsmonad] at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, hc⟩ := hx
  cases y with
  | Special_state ss msg => left; simpa [contrib] using hc
  | Error_state fs e =>
    right; left
    simp only at hc
    rw [contrib_normal (pps := { pps with pps_pid_run_state := .PENDING_RETURN (.Error e) })
      (by simp only [update_pending_return_and_fs_state, lookup_per_process_state, fmap_lookup_single,
        fmap_update_single]; rfl) rfl, List.mem_singleton] at hc
    exact ⟨e, _, hc⟩
  | Normal_state fs v =>
    right; right
    have hv := unlink_normal (by simp only [update_env_permissions_for_pid]; exact harch) hy
    subst hv
    simp only at hc
    rw [contrib_normal (pps := { pps with pps_pid_run_state := .PENDING_RETURN (.Value .RV_none) })
      (by simp only [update_pending_return_and_fs_state, lookup_per_process_state, fmap_lookup_single,
        fmap_update_single]; rfl) rfl, List.mem_singleton] at hc
    exact ⟨_, hc⟩

/-- errno values are in `[1, 4095]` -/
theorem errno_bound (e : error) {m : Nat} (h : errnoOf e = some m) : 1 ≤ m ∧ m ≤ 4095 := by
  cases e <;> simp only [errnoOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> decide

/-! ## The copy loop -/

/-- the contents of file `i` -/
def cOf (fs : dir_heap_state) (i : dh_file_ref) : ty_bytes := (fileOf fs i).dhf_contents

/-- the file system once the first `p` bytes of `in` (file `i`) are copied to `out` (file `j`) -/
def fsAt (fs : dir_heap_state) (i j : dh_file_ref) (p : Nat) : dir_heap_state :=
  if p = 0 then fs else dhops_write fs j (patch (cOf fs j) 0 ((cOf fs i).take p))

/-- the state once the first `p` bytes are copied: both descriptions at offset `p` -/
def osAt (os : dh_os_state) (fs : dir_heap_state) (i j : dh_file_ref) (p : Nat) : dh_os_state :=
  st2 os (fsAt fs i j p) (.File_ref_entry i) (.File_ref_entry j) p p

theorem fileOf_write_ne (fs : dir_heap_state) {i j : dh_file_ref} (c : ty_bytes) (h : i ≠ j) :
    fileOf (dhops_write fs j c) i = fileOf fs i := by
  simp only [fileOf, dhops_write, dh_lookup_file, dh_update_files, fmap_update_option]
  rw [fmap_lookup_update_ne _ _ h]

theorem patch_take_self (c : ty_bytes) (p : Nat) : patch c 0 (c.take p) = c := by
  rw [patch_eq]
  simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_take]
  have : c.drop (min p c.length) = c.drop p := by
    rcases Nat.le_total p c.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_of_length_le h, List.drop_of_length_le (Nat.le_refl _)]
  rw [this]; exact List.take_append_drop _ _

theorem cOf_fsAt (fs : dir_heap_state) (i j : dh_file_ref) (p : Nat) :
    cOf (fsAt fs i j p) i = cOf fs i := by
  unfold fsAt
  split
  · rfl
  · by_cases hij : i = j
    · subst hij
      simp only [cOf, fileOf_write, patch_take_self]
    · simp only [cOf, fileOf_write_ne _ _ hij]

theorem solo2 (os : dh_os_state) (fs : dir_heap_state) (a b : entry dh_dir_ref dh_file_ref) (pa pb : Nat) :
    Solo (st2 os fs a b pa pb) pps2 := ⟨rfl, rfl⟩

theorem readable_rd (ent : entry dh_dir_ref dh_file_ref) (o : Nat) : Readable (fstOf ent rdFl o) := by
  show (finset_mem open_flag.O_RDONLY rdFl || finset_mem open_flag.O_RDWR rdFl) = true; decide

theorem readable'_rd (ent : entry dh_dir_ref dh_file_ref) (o : Nat) : Readable' (fstOf ent rdFl o) := by
  show (finset_mem open_flag.O_RDONLY rdFl || finset_mem open_flag.O_RDWR rdFl) = true; decide

theorem writable_wr (ent : entry dh_dir_ref dh_file_ref) (o : Nat) : Writable (fstOf ent wrFl o) := by
  show (finset_mem open_flag.O_WRONLY wrFl || finset_mem open_flag.O_RDWR wrFl) = true; decide

theorem lookup_fd3 : fmap_lookup pps2.pps_fd_table (.FD 3) = some (fdsOf 1) := rfl
theorem lookup_fd4 : fmap_lookup pps2.pps_fd_table (.FD 4) = some (fdsOf 2) := rfl

theorem openIn {os : dh_os_state} (hops : os.oss_env.env_ops = dir_heap_ops) (fs : dir_heap_state)
    (i : dh_file_ref) (b : entry dh_dir_ref dh_file_ref) (pa pb : Nat) :
    OpenFile (st2 os fs (.File_ref_entry i) b pa pb) pps2 3 (.FID 1) (fstOf (.File_ref_entry i) rdFl pa) i where
  solo := solo2 ..
  ops := hops
  fd := by rw [lookup_fd3]; rfl
  fid := rfl
  entry := rfl

theorem openOut {os : dh_os_state} (hops : os.oss_env.env_ops = dir_heap_ops) (fs : dir_heap_state)
    (a : entry dh_dir_ref dh_file_ref) (j : dh_file_ref) (pa pb : Nat) :
    OpenFile (st2 os fs a (.File_ref_entry j) pa pb) pps2 4 (.FID 2) (fstOf (.File_ref_entry j) wrFl pb) j where
  solo := solo2 ..
  ops := hops
  fd := by rw [lookup_fd4]; rfl
  fid := rfl
  entry := rfl

/-- a read through `in` moves its offset -/
theorem osRead_st2 (os : dh_os_state) (fs : dir_heap_state) (i : dh_file_ref) (b : entry dh_dir_ref dh_file_ref)
    (pa pb len : Nat) :
    osRead (st2 os fs (.File_ref_entry i) b pa pb) (.FID 1) (fstOf (.File_ref_entry i) rdFl pa) i len =
      st2 os fs (.File_ref_entry i) b (pa + (readAt (cOf fs i) pa len).length) pb := by
  simp only [osRead, st2, fstOf, cOf]
  rfl

theorem take_append_readAt (c : ty_bytes) (p n : Nat) :
    c.take p ++ readAt c p n = c.take (p + n) := by
  simp only [readAt]
  rw [List.take_add]

/-- **A read and a write of what it returned**: the state of `p + |bs|` copied bytes -/
theorem copy_step (os : dh_os_state) (fs : dir_heap_state) (i j : dh_file_ref) (p len : Nat)
    (hp : p ≤ (cOf fs i).length) (hne : readAt (cOf fs i) p len ≠ []) :
    let bs := readAt (cOf fs i) p len
    osWrite (osRead (osAt os fs i j p) (.FID 1) (fstOf (.File_ref_entry i) rdFl p) i len) (.FID 2)
        (fstOf (.File_ref_entry j) wrFl p) j bs =
      osAt os fs i j (p + bs.length) := by
  intro bs
  unfold osAt
  rw [osRead_st2, cOf_fsAt]
  simp only [osWrite, st2, writeOfs, fstOf, wrFl_append, Bool.false_eq_true, if_false]
  have hn : bs.length ≠ 0 := by
    intro h; exact hne (List.eq_nil_of_length_eq_zero h)
  have e : fsWrite (fsAt fs i j p) j p bs = fsAt fs i j (p + bs.length) := by
    have hl : (cOf fs i).take (p + bs.length) = (cOf fs i).take p ++ bs := by
      rw [take_append_readAt, List.take_eq_take_iff]
      simp only [bs, readAt, List.length_take, List.length_drop]
      omega
    unfold fsWrite
    rw [if_neg hne]
    conv => rhs; unfold fsAt; rw [if_neg (by omega), hl]
    unfold fsAt
    by_cases h0 : p = 0
    · subst h0
      simp only [if_pos rfl, List.take_zero, List.nil_append, if_true]
      rfl
    · rw [if_neg h0, dhops_write_write, fileOf_write]
      have ht : ((cOf fs i).take p).length = p := by
        rw [List.length_take]; omega
      have := patch_patch (cOf fs j) 0 ((cOf fs i).take p) bs
      rw [Nat.zero_add, ht] at this
      rw [this]
  rw [e]
  rfl

end Benchmark.Task0009
