import RISCV.User.Env.Task

namespace Benchmark.Task0007
open RV64.User RV64.User.Env RV64.User.Env.Sibyl

/-! ## Finite maps -/

section Fmap
variable {κ ν : Type} [Ord κ]

/-- the keys' order: `compare` is `.eq` exactly on equal keys -/
def CmpEq (κ : Type) [Ord κ] : Prop := ∀ a b : κ, compare a b = .eq ↔ a = b

theorem cmpEq_pid : CmpEq ty_pid := by
  intro a b; cases a; cases b
  show compare (dest_PID (.Pid _)) (dest_PID (.Pid _)) = .eq ↔ _
  simp [dest_PID, Nat.compare_eq_eq]
theorem cmpEq_fid : CmpEq ty_fid := by
  intro a b; cases a; cases b
  show compare (dest_FID (.FID _)) (dest_FID (.FID _)) = .eq ↔ _
  simp [dest_FID, Nat.compare_eq_eq]
theorem cmpEq_fd : CmpEq ty_fd := by
  intro a b; cases a; cases b
  show compare (dest_FD (.FD _)) (dest_FD (.FD _)) = .eq ↔ _
  simp [dest_FD, Nat.compare_eq_eq]
theorem cmpEq_file : CmpEq dh_file_ref := by
  intro a b; rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
  show compare (dest_Inode (.Inode a)) (dest_Inode (.Inode b)) = .eq ↔ _
  simp [dest_Inode, Nat.compare_eq_eq]

/-- `fmap_update` on the bindings (its insertion function is private to the model) -/
def ins (k : κ) (v : ν) (l : List (κ × ν)) : List (κ × ν) := (fmap_update ⟨l⟩ (k, v)).bindings

theorem ins_nil (k : κ) (v : ν) : ins k v [] = [(k, v)] := rfl

theorem ins_cons (k : κ) (v : ν) (k' : κ) (v' : ν) (l : List (κ × ν)) :
    ins k v ((k', v') :: l) = match compare k k' with
      | .lt => (k, v) :: (k', v') :: l
      | .eq => (k, v) :: l
      | .gt => (k', v') :: ins k v l := rfl

theorem fmap_update_eq (m : Fmap κ ν) (k : κ) (v : ν) : fmap_update m (k, v) = ⟨ins k v m.bindings⟩ := rfl

theorem find_ins_self (h : CmpEq κ) (k : κ) (v : ν) : ∀ l : List (κ × ν),
    (ins k v l).find? (fun p => compare p.1 k == .eq) = some (k, v)
  | [] => by simp [ins_nil, (h k k).2 rfl]
  | (k', v') :: l => by
    rw [ins_cons]
    split
    · simp [(h k k).2 rfl]
    · simp [(h k k).2 rfl]
    · rename_i hg
      have : compare k' k ≠ .eq := by
        intro e; rw [(h _ _).1 e, (h k k).2 rfl] at hg; cases hg
      simp [this, find_ins_self h k v l]

theorem fmap_lookup_update_self (h : CmpEq κ) (m : Fmap κ ν) (k : κ) (v : ν) :
    fmap_lookup (fmap_update m (k, v)) k = some v := by
  rw [fmap_update_eq]; simp only [fmap_lookup]; rw [find_ins_self h]; rfl

theorem ins_ins (h : CmpEq κ) (k : κ) (v1 v2 : ν) : ∀ l : List (κ × ν),
    ins k v2 (ins k v1 l) = ins k v2 l
  | [] => by simp [ins_nil, ins_cons, (h k k).2 rfl]
  | (k', v') :: l => by
    rw [ins_cons k v1]
    split
    · rename_i hc; rw [ins_cons, (h k k).2 rfl, ins_cons, hc]
    · rename_i hc; rw [ins_cons, (h k k).2 rfl, ins_cons, hc]
    · rename_i hc; rw [ins_cons, hc, ins_ins h k v1 v2 l, ins_cons, hc]

theorem fmap_update_update (h : CmpEq κ) (m : Fmap κ ν) (k : κ) (v1 v2 : ν) :
    fmap_update (fmap_update m (k, v1)) (k, v2) = fmap_update m (k, v2) := by
  simp only [fmap_update_eq, ins_ins h]

theorem find_ins_ne (h : CmpEq κ) (k k2 : κ) (v : ν) (hne : k ≠ k2) : ∀ l : List (κ × ν),
    (ins k v l).find? (fun p => compare p.1 k2 == .eq) = l.find? (fun p => compare p.1 k2 == .eq)
  | [] => by
    have : compare k k2 ≠ .eq := fun e => hne ((h _ _).1 e)
    simp [ins_nil, this]
  | (k', v') :: l => by
    have : compare k k2 ≠ .eq := fun e => hne ((h _ _).1 e)
    rw [ins_cons]
    split
    · simp [this]
    · rename_i hc
      have hk := (h _ _).1 hc; subst hk
      simp [this]
    · simp only [List.find?_cons]
      split
      · rfl
      · exact find_ins_ne h k k2 v hne l

theorem fmap_lookup_update_ne (h : CmpEq κ) (m : Fmap κ ν) (k k2 : κ) (v : ν) (hne : k ≠ k2) :
    fmap_lookup (fmap_update m (k, v)) k2 = fmap_lookup m k2 := by
  rw [fmap_update_eq]; simp only [fmap_lookup]; rw [find_ins_ne h k k2 v hne]

end Fmap

/-! ## One process -/

abbrev PPS := per_process_state dh_dir_ref

theorem lookup_pps {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩) :
    lookup_per_process_state os pid1 = pps := by
  simp only [lookup_per_process_state, h]; rfl

theorem update_run {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    (rs : ty_pps_pid_run_state) :
    update_run_state os pid1 rs =
      { os with oss_pid_table := ⟨[(pid1, { pps with pps_pid_run_state := rs })]⟩ } := by
  simp only [update_run_state, lookup_pps h, h]; rfl

theorem trans_call {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    (hr : pps.pps_pid_run_state = .RUNNING) (cmd : ty_os_command) :
    dh_trans os (.OS_CALL pid1 cmd) = [.OS_normal (update_run_state os pid1 (.BLOCKED_CALL cmd))] := by
  have hp : fmap_dom os.oss_pid_table = [pid1] := by rw [h]; rfl
  simp only [dh_trans, os_trans, hp, finset_bigunion_image, List.foldl, os_trans_pid, lookup_pps h, hr]
  rfl

theorem trans_tau {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    {cmd : ty_os_command} (hr : pps.pps_pid_run_state = .BLOCKED_CALL cmd) :
    dh_trans os .OS_TAU = (os_trans_pid_core os.oss_env os pid1 cmd).reverse := by
  have hp : fmap_dom os.oss_pid_table = [pid1] := by rw [h]; rfl
  simp only [dh_trans, os_trans, hp, finset_bigunion_image, List.foldl, os_trans_pid, lookup_pps h, hr,
    os_trans_pcreate_destroy, os_trans_tau, finset_union, finset_empty, List.append_nil, List.reverse_reverse]

theorem trans_return {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    {ev : error_or_value ret_value} (hr : pps.pps_pid_run_state = .PENDING_RETURN ev) :
    dh_trans os (.OS_RETURN pid1 ev) = [.OS_normal (update_run_state os pid1 .RUNNING)] := by
  have hp : fmap_dom os.oss_pid_table = [pid1] := by rw [h]; rfl
  simp only [dh_trans, os_trans, hp, finset_bigunion_image, List.foldl, os_trans_pid, lookup_pps h, hr,
    os_trans_pcreate_destroy, os_trans_tau, finset_union, finset_empty, List.append_nil]
  simp [finset_singleton]

theorem allowed {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    {ev : error_or_value ret_value} (hr : pps.pps_pid_run_state = .PENDING_RETURN ev) :
    dh_allowed_results_for_pid pid1 os = [ev] := by
  simp only [dh_allowed_results_for_pid, allowed_results_for_pid, h]
  show (match (some pps : Option PPS) with
    | none => finset_empty ()
    | some pps => match pps.pps_pid_run_state with
      | .PENDING_RETURN ev => finset_singleton ev
      | _ => finset_empty ()) = _
  simp [hr, finset_singleton]

/-- what a state the command's internal step reaches contributes to `sibylOutcomes` -/
def contrib : dh_os_state_or_special → List (Option (error_or_value ret_value × dh_os_state))
  | .OS_special .. => [none]
  | .OS_normal s2 =>
    (dh_allowed_results_for_pid pid1 s2).flatMap fun ev =>
      (dh_trans s2 (.OS_RETURN pid1 ev)).filterMap fun
        | .OS_normal s3 => some (some (ev, s3))
        | _ => none

theorem outcomes_eq {os : dh_os_state} {pps : PPS} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    (hr : pps.pps_pid_run_state = .RUNNING) (cmd : ty_os_command) :
    sibylOutcomes os cmd =
      (os_trans_pid_core os.oss_env (update_run_state os pid1 (.BLOCKED_CALL cmd)) pid1 cmd).reverse.flatMap
        contrib := by
  have h1 := update_run h (.BLOCKED_CALL cmd)
  have h2 : (update_run_state os pid1 (.BLOCKED_CALL cmd)).oss_pid_table =
      ⟨[(pid1, { pps with pps_pid_run_state := .BLOCKED_CALL cmd })]⟩ := by rw [h1]
  unfold sibylOutcomes
  rw [trans_call h hr]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau h2 rfl]
  rw [h1]
  rfl
theorem contrib_normal {s2 : dh_os_state} {pps : PPS} (h : s2.oss_pid_table = ⟨[(pid1, pps)]⟩)
    {ev : error_or_value ret_value} (hr : pps.pps_pid_run_state = .PENDING_RETURN ev) :
    contrib (.OS_normal s2) = [some (ev, update_run_state s2 pid1 .RUNNING)] := by
  simp only [contrib, allowed h hr, List.flatMap_cons, List.flatMap_nil, List.append_nil, trans_return h hr]
  rfl

/-! ## Lists as sets -/

theorem mem_bigunion_aux {α β : Type} (f : α → List β) (x : β) : ∀ (l : List α) (acc : List β),
    x ∈ l.foldl (fun acc y => (f y).reverse ++ acc) acc ↔ x ∈ acc ∨ ∃ y ∈ l, x ∈ f y
  | [], acc => by simp
  | y :: l, acc => by
    rw [List.foldl_cons, mem_bigunion_aux f x l]
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, exists_eq_or_imp]
    by_cases ha : x ∈ f y <;> by_cases hb : x ∈ acc <;> simp [ha, hb]

theorem mem_bigunion_image {α β : Type} (f : α → List β) (l : List α) (x : β) :
    x ∈ finset_bigunion_image f l ↔ ∃ y ∈ l, x ∈ f y := by
  unfold finset_bigunion_image; rw [mem_bigunion_aux]; simp

theorem mem_image {α β : Type} (f : α → β) (l : List α) (x : β) :
    x ∈ finset_image f l ↔ ∃ y ∈ l, f y = x := by
  unfold finset_image; simp

theorem mem_bind {ι α β : Type} (u : fsmonad ι α) (f : α → fsmonad ι β) (s : ι) (x : monad_state ι β) :
    x ∈ run_fsmonad (u >>= f) s ↔ ∃ y ∈ run_fsmonad u s, x ∈ fsm_bind_process_single_state f y := by
  show x ∈ finset_bigunion_image _ _ ↔ _
  rw [mem_bigunion_image]

/-! ## The bytes of the file -/

def star : UInt8 := 42

def stars (k : Nat) : List UInt8 := List.replicate k star

theorem run_get {ι α : Type} (f : ι → fsmonad ι α) (s : ι) :
    run_fsmonad (fsm_get_state >>= f) s = (run_fsmonad (f s) s).reverse := by
  show finset_bigunion_image _ _ = _
  simp [finset_bigunion_image, fsm_get_state, fsm_normal, run_fsmonad, finset_singleton,
    fsm_bind_process_single_state]
/-! ## The open file -/

abbrev FST := fid_state dh_dir_ref dh_file_ref

theorem close_outcomes {os : dh_os_state} {pps : PPS} {fid : ty_fid}
    (hp : os.oss_pid_table = ⟨[(pid1, pps)]⟩) (hr : pps.pps_pid_run_state = .RUNNING)
    (hfd : (fmap_lookup pps.pps_fd_table (.FD 3)).map (·.fds_fid) = some fid) :
    ∃ os', sibylOutcomes os (.OS_CLOSE (.FD 3)) = [some (.Value .RV_none, os')] ∧
      os'.oss_fs_state = os.oss_fs_state := by
  rw [outcomes_eq hp hr]
  have hs1 := update_run hp (.BLOCKED_CALL (.OS_CLOSE (.FD 3)))
  have hp1 : (update_run_state os pid1 (.BLOCKED_CALL (.OS_CLOSE (.FD 3)))).oss_pid_table =
      ⟨[(pid1, { pps with pps_pid_run_state := .BLOCKED_CALL (.OS_CLOSE (.FD 3)) })]⟩ := by rw [hs1]
  have hfs1 : (update_run_state os pid1 (.BLOCKED_CALL (.OS_CLOSE (.FD 3)))).oss_fs_state = os.oss_fs_state := by
    rw [hs1]
  clear hs1
  generalize update_run_state os pid1 (.BLOCKED_CALL (.OS_CLOSE (.FD 3))) = s1 at hp1 hfs1 ⊢
  generalize hpps1 : ({ pps with pps_pid_run_state := .BLOCKED_CALL (.OS_CLOSE (.FD 3)) } : PPS) = pps1 at hp1
  have hfd1 : (fmap_lookup pps1.pps_fd_table (.FD 3)).map (·.fds_fid) = some fid := by rw [← hpps1]; exact hfd
  obtain ⟨fds, hfds⟩ : ∃ fds, fmap_lookup pps1.pps_fd_table (.FD 3) = some fds := by
    cases e : fmap_lookup pps1.pps_fd_table (.FD 3) with
    | none => rw [e] at hfd1; cases hfd1
    | some fds => exact ⟨fds, rfl⟩
  simp only [os_trans_pid_core, paths_of_ty_os_command, List.any_nil,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, os_run_os_command, os_close, lookup_pps hp1, hfds,
    finset_singleton, List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  have hp2 : ({ s1 with oss_pid_table := fmap_update s1.oss_pid_table (pid1,
      { { pps1 with pps_pid_run_state := .PENDING_RETURN (.Value .RV_none) } with
        pps_fd_table := fmap_remove pps1.pps_fd_table (.FD 3) }) } : dh_os_state).oss_pid_table =
      ⟨[(pid1, { { pps1 with pps_pid_run_state := .PENDING_RETURN (.Value .RV_none) } with
        pps_fd_table := fmap_remove pps1.pps_fd_table (.FD 3) })]⟩ := by rw [hp1]; rfl
  rw [contrib_normal hp2 rfl]
  exact ⟨_, rfl, by rw [← hfs1]; rfl⟩

/-! ## `open("out", O_WRONLY | O_CREAT | O_TRUNC, 0644)` -/

theorem mem_bind_normal {ι α β : Type} {u : fsmonad ι α} {f : α → fsmonad ι β} {s s' : ι} {b : β}
    (h : monad_state.Normal_state s' b ∈ run_fsmonad (u >>= f) s) :
    ∃ s1 a, monad_state.Normal_state s1 a ∈ run_fsmonad u s ∧
      monad_state.Normal_state s' b ∈ run_fsmonad (f a) s1 := by
  obtain ⟨y, hy, hx⟩ := (mem_bind u f s _).1 h
  cases y with
  | Normal_state s1 a => exact ⟨s1, a, hy, hx⟩
  | Error_state _ _ => simp [fsm_bind_process_single_state, finset_singleton] at hx
  | Special_state _ _ => simp [fsm_bind_process_single_state, finset_singleton] at hx

/-- the open flags of the programs, as the model receives them -/
def oflag : UInt32 := 0x241

def openFlags : Finset open_flag := linux_arch.arch_open_flags_of_int oflag

theorem openFlags_trunc : finset_mem open_flag.O_TRUNC openFlags = true := by decide
theorem openFlags_wr : finset_mem open_flag.O_WRONLY openFlags = true := by decide
theorem openFlags_app : finset_mem open_flag.O_APPEND openFlags = false := by decide

theorem truncate_normal (env : dh_environment) (hops : env.env_ops = dir_heap_ops)
    (harch : env.env_arch = .ARCH_LINUX) (rn : res_name dh_dir_ref dh_file_ref)
    (ent : dh_entry) (s s' : dir_heap_state) (r : dh_entry × Finset open_flag)
    (h : monad_state.Normal_state s' r ∈ run_fsmonad (fsop_open_core_truncate env rn oflag ent) s) :
    ∃ i, ent = .File_ref_entry i ∧ s' = dhops_write s i [] ∧ r = (.File_ref_entry i, openFlags) := by
  unfold fsop_open_core_truncate at h
  rw [run_get] at h
  simp only [harch, architecture_of_ty_arch, List.mem_reverse] at h
  rw [show linux_arch.arch_open_flags_of_int oflag = openFlags from rfl, if_pos openFlags_trunc] at h
  cases ent with
  | Dir_ref_entry d => simp [fsm_special, run_fsmonad, finset_singleton] at h
  | File_ref_entry i =>
    simp only [fsm_put_state_return, fsm_normal, run_fsmonad, finset_singleton, List.mem_singleton,
      monad_state.Normal_state.injEq, hops] at h
    exact ⟨i, rfl, by rw [h.1]; show dhops_write s i (lstr "") = _; simp [lstr], h.2⟩

theorem open_normal (env : dh_environment) (hops : env.env_ops = dir_heap_ops)
    (harch : env.env_arch = .ARCH_LINUX) (rn : res_name dh_dir_ref dh_file_ref) (mode : Option file_perm)
    (s s' : dir_heap_state) (r : dh_entry × Finset open_flag)
    (h : monad_state.Normal_state s' r ∈ run_fsmonad (fsop_open env rn oflag mode) s) :
    ∃ fs0 i, s' = dhops_write fs0 i [] ∧ r = (.File_ref_entry i, openFlags) := by
  unfold fsop_open at h
  rw [run_get, List.mem_reverse] at h
  obtain ⟨_, _, _, h⟩ := mem_bind_normal h
  obtain ⟨_, _, _, h⟩ := mem_bind_normal h
  unfold fsop_open_core at h
  obtain ⟨s2, ent, _, h⟩ := mem_bind_normal h
  obtain ⟨s3, r3, h3, h⟩ := mem_bind_normal h
  obtain ⟨i, rfl, rfl, rfl⟩ := truncate_normal env hops harch _ _ _ _ _ h3
  simp only [fsm_return, run_fsmonad, finset_singleton, List.mem_singleton,
    monad_state.Normal_state.injEq] at h
  exact ⟨s2, i, h.1, h.2⟩

/-- the initial OS state, with the tree `T` -/
def os0 (T : dir_heap_state) : dh_os_state :=
  { dh_init_state .ARCH_LINUX true with oss_fs_state := T }

def outPath : ByteSeq := [0x6f, 0x75, 0x74]

def openCmd : ty_os_command := .OS_OPEN (.CS_Some outPath) oflag (some (.File_perm 0o644))

def pps0 : PPS := default_pps (.User_id 1) (.Group_id 1) (.Dir_ref (.Inode 0))

theorem os0_pid (T : dir_heap_state) : (os0 T).oss_pid_table = ⟨[(pid1, pps0)]⟩ := rfl

theorem two_slashes : path_starts_with_exactly_two_slashes (.CS_Some outPath) = false := by decide

def fdsN : fd_state := { fds_fid := .FID 1, fds_FD_CLOEXEC := false }

def fstN (i : dh_file_ref) : FST :=
  { fids_offset := 0, fids_entry := .File_ref_entry i, fids_oflags := openFlags, fids_open_or_closed := .FID_OPEN }

theorem fd3 (pps : PPS) (S : dh_os_state) (hp : S.oss_pid_table = ⟨[(pid1, pps)]⟩)
    (hfd : pps.pps_fd_table = default_pps_fd_table) : get_smallest_free_fd pid1 S = .FD 3 := by
  have e : smallest_free_nat (fun n => !fmap_in_dom (ty_fd.FD n) default_pps_fd_table) 0 3 = 3 := by
    rw [smallest_free_nat, if_neg (by decide), smallest_free_nat, if_neg (by decide), smallest_free_nat,
      if_neg (by decide), smallest_free_nat, if_pos (by decide)]
  simp only [get_smallest_free_fd, lookup_pps hp, hfd, show fmap_size default_pps_fd_table = 3 from rfl]
  rw [e]

theorem fid1 (T : dir_heap_state) (S : dh_os_state) (hf : S.oss_fid_table = (os0 T).oss_fid_table) :
    get_free_fid S = .FID 1 := by
  simp only [get_free_fid, hf]; rfl

theorem pid_update_single (pps pps' : PPS) :
    fmap_update (⟨[(pid1, pps)]⟩ : Fmap ty_pid PPS) (pid1, pps') = ⟨[(pid1, pps')]⟩ := by
  rw [fmap_update_eq]; simp only [ins_cons, (cmpEq_pid pid1 pid1).2 rfl]

theorem create_fd_eq (T : dir_heap_state) (ops : fs_ops dh_dir_ref dh_file_ref dir_heap_state) (pps : PPS) (S : dh_os_state) (i : dh_file_ref)
    (hp : S.oss_pid_table = ⟨[(pid1, pps)]⟩) (hfd : pps.pps_fd_table = default_pps_fd_table)
    (hf : S.oss_fid_table = (os0 T).oss_fid_table) :
    create_fd ops pid1 (.File_ref_entry i) openFlags S =
      ({ S with oss_pid_table := ⟨[(pid1, { pps with pps_fd_table := fmap_update pps.pps_fd_table (.FD 3, fdsN) })]⟩,
                oss_fid_table := fmap_update S.oss_fid_table (.FID 1, fstN i) }, .FD 3, .FID 1) := by
  simp only [create_fd, fd3 pps S hp hfd, fid1 T S hf, lookup_pps hp, hp, pid_update_single]
  rfl

def ppsC : PPS :=
  { { pps0 with pps_pid_run_state := .BLOCKED_CALL openCmd } with
    pps_fd_table := fmap_update pps0.pps_fd_table (.FD 3, fdsN) }

theorem fstN_writable (i : dh_file_ref) : Writable (fstN i) := by
  simp only [Writable, fstN]; decide

theorem fstN_noappend (i : dh_file_ref) : finset_mem open_flag.O_APPEND (fstN i).fids_oflags = false := by
  simp only [fstN]; decide

theorem open_value (T : dir_heap_state) (v : ret_value) (os1 : dh_os_state)
    (h : some (.Value v, os1) ∈ sibylOutcomes (os0 T) openCmd) :
    v = .RV_num 3 ∧ ∃ i, OpenFile os1 { ppsC with pps_pid_run_state := .RUNNING } 3 (.FID 1) (fstN i) i := by
  rw [outcomes_eq (os0_pid T) rfl] at h
  have hs1 := update_run (os0_pid T) (.BLOCKED_CALL openCmd)
  generalize update_run_state (os0 T) pid1 (.BLOCKED_CALL openCmd) = s1 at hs1 h
  subst hs1
  simp only [os_trans_pid_core, openCmd, paths_of_ty_os_command, List.any_cons, List.any_nil, two_slashes,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, os_run_os_command, os_open,
    List.mem_flatMap, List.mem_reverse] at h
  obtain ⟨x, hx, hc⟩ := h
  rw [mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  cases y with
  | Special_state ss msg => simp [contrib] at hc
  | Error_state fs e =>
    simp only at hc
    rw [contrib_normal (pps := { { pps0 with pps_pid_run_state := .BLOCKED_CALL openCmd } with
      pps_pid_run_state := .PENDING_RETURN (.Error e) }) rfl rfl] at hc
    simp at hc
  | Normal_state fs r =>
    obtain ⟨fs0, i, rfl, rfl⟩ := open_normal (h := hy) (hops := rfl) (harch := rfl)
    simp only at hc
    rw [create_fd_eq T _ { pps0 with pps_pid_run_state := .BLOCKED_CALL openCmd }] at hc
    rotate_left
    · rfl
    · rfl
    · rfl
    rw [contrib_normal (pps := { ppsC with pps_pid_run_state := .PENDING_RETURN (.Value (.RV_num 3)) }) rfl rfl] at hc
    simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq, error_or_value.Value.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨rfl, i, ⟨?_, rfl⟩, rfl, ?_, ?_, rfl⟩
    · rw [update_run (pps := { ppsC with pps_pid_run_state := .PENDING_RETURN (.Value (.RV_num 3)) }) rfl]
    · show (fmap_lookup (fmap_update pps0.pps_fd_table (.FD 3, fdsN)) (.FD 3)).map (·.fds_fid) = some (.FID 1)
      rw [fmap_lookup_update_self cmpEq_fd]; rfl
    · show fmap_lookup (fmap_update (os0 T).oss_fid_table (.FID 1, fstN i)) (.FID 1) = some (fstN i)
      exact fmap_lookup_update_self cmpEq_fid _ _ _

end Benchmark.Task0007
