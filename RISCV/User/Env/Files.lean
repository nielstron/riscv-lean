import RISCV.User.Env.PortLemmas
import RISCV.User.Env.Choice
import RISCV.User.Env.Memory

/-!
# Regular files: writes coalesce, reads rechunk

On a regular file, `write` and `read` use SibylFS's deterministic variants (`OS_DET_WRITE`,
`OS_DET_READ`: the outcome transferring the most bytes). Here they are computed from the port:

* `sibylOutcomes_write`: a write of `bs` to a regular file open for writing has exactly one
  outcome: all of `bs` is written at the file offset (the end of the file with `O_APPEND`), and
  the offset moves past it (`osWrite`).
* `osWrite_append`: two writes in a row leave the same state as one write of the concatenation.
  With `write_coalesce` this gives the lemma programs use: `write(fd, a); write(fd, b)` has the
  same effect on the world as `write(fd, a ++ b)`, on a regular file as on stdout or stderr.
* `writev_as_writes`: `writev` has the effect of the `write`s of its buffers, one after another.
* `sibylOutcomes_read`, `read_rechunk`: likewise for `read`: two reads into adjacent buffers have
  the effect of one read of the total length into the whole buffer.

Each call consumes one value of the choice stream, which it ignores (the menu has one entry), so
the two sides of each lemma reach the same world at different positions in the stream.
-/

namespace RV64.User.Env

open Sibyl SysM

/-! ## The port's steps for process 1 -/

/-- process 1 is the only process and is running, with state `pps` -/
structure Solo (os : dh_os_state) (pps : per_process_state dh_dir_ref) : Prop where
  table : os.oss_pid_table = ⟨[(pid1, pps)]⟩
  running : pps.pps_pid_run_state = .RUNNING

theorem trans_call {os : dh_os_state} {pps} (h : Solo os pps) (cmd : ty_os_command) :
    dh_trans os (.OS_CALL pid1 cmd) =
      [.OS_normal { os with oss_pid_table :=
        ⟨[(pid1, { pps with pps_pid_run_state := .BLOCKED_CALL cmd })]⟩ }] := by
  simp [dh_trans, os_trans, h.table, os_trans_pid, lookup_per_process_state, h.running,
    update_run_state, finset_bigunion_image, os_trans_pcreate_destroy, os_trans_tau, finset_union,
    finset_singleton, finset_empty]

theorem trans_tau {os : dh_os_state} {pps} {cmd : ty_os_command}
    (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩) (hr : pps.pps_pid_run_state = .BLOCKED_CALL cmd) :
    dh_trans os .OS_TAU = (os_trans_pid_core os.oss_env os pid1 cmd).reverse := by
  simp [dh_trans, os_trans, h, os_trans_pid, lookup_per_process_state, hr, finset_bigunion_image,
    os_trans_pcreate_destroy, os_trans_tau, finset_union, finset_singleton, finset_empty]

theorem trans_return {os : dh_os_state} {pps} (h : os.oss_pid_table = ⟨[(pid1, pps)]⟩)
    {ev : error_or_value ret_value} (hr : pps.pps_pid_run_state = .PENDING_RETURN ev) :
    dh_allowed_results_for_pid pid1 os = [ev] ∧
    dh_trans os (.OS_RETURN pid1 ev) =
      [.OS_normal { os with oss_pid_table :=
        ⟨[(pid1, { pps with pps_pid_run_state := .RUNNING })]⟩ }] := by
  constructor
  · simp [dh_allowed_results_for_pid, allowed_results_for_pid, h, hr, finset_singleton]
  · simp [dh_trans, os_trans, h, os_trans_pid, lookup_per_process_state, hr, update_run_state,
      finset_bigunion_image, os_trans_pcreate_destroy, os_trans_tau, finset_union, finset_singleton,
      finset_empty]

/-! ## File contents after a write -/

def patch (c : ty_bytes) (o : Nat) (bs : ty_bytes) : ty_bytes :=
  (T_list_array.list_array_write (bs, 0, bs.length) (c, o)).getD c

theorem patch_eq (c : ty_bytes) (o : Nat) (bs : ty_bytes) :
    patch c o bs =
      (c ++ List.replicate (o - c.length) 0).take o ++ bs ++ c.drop (o + bs.length) := by
  simp only [patch, T_list_array.list_array_write, T_list_array.char_list_sub, Nat.zero_add,
    Nat.lt_irrefl, if_false, List.drop_zero, Option.getD_some, T_list_array.char_list_resize]
  rw [List.take_of_length_le (Nat.le_refl _)]
  by_cases h : c.length < Max.max c.length (o + bs.length)
  · have h1 : ¬ Max.max c.length (o + bs.length) < c.length := by omega
    simp only [h, h1, if_true, if_false]
    have hm : Max.max c.length (o + bs.length) = o + bs.length := by omega
    rw [hm]
    congr 1
    · congr 1
      rw [List.take_append, List.take_append]
      simp only [List.take_replicate]
      congr 1; congr 1; omega
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
      simp
  · simp only [h, if_false]
    have hm : Max.max c.length (o + bs.length) = c.length := by omega
    rw [hm]
    congr 1
    all_goals first
      | done
      | (congr 1; rw [List.take_append_of_le_length (by omega)])
      | rw [List.take_of_length_le (by simp <;> omega)]

theorem getD_append_zero (c : ty_bytes) (n i : Nat) : (c ++ List.replicate n 0).getD i 0 = c.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (show c.length ≤ i by omega), List.getElem?_replicate]
    split <;> rfl

theorem patch_length (c : ty_bytes) (o : Nat) (bs : ty_bytes) :
    (patch c o bs).length = Max.max c.length (o + bs.length) := by
  rw [patch_eq]; simp; omega

theorem patch_getD (c : ty_bytes) (o : Nat) (bs : ty_bytes) (i : Nat) :
    (patch c o bs).getD i 0 =
      if i < o then c.getD i 0 else if i < o + bs.length then bs.getD (i - o) 0 else c.getD i 0 := by
  rw [patch_eq]
  have hl : ((c ++ List.replicate (o - c.length) 0).take o).length = o := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, hl]
  by_cases h1 : i < o
  · rw [if_pos (by omega), if_pos h1, if_pos h1, List.getElem?_take, if_pos h1,
      ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, getD_append_zero]
  · by_cases h2 : i < o + bs.length
    · rw [if_pos (by omega), if_neg h1, if_neg h1, if_pos h2]
    · rw [if_neg (by omega), if_neg h1, if_neg h2, List.getElem?_drop]
      congr 2; omega

theorem list_ext_getD {l l' : ty_bytes} (hl : l.length = l'.length)
    (h : ∀ i, l.getD i 0 = l'.getD i 0) : l = l' := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

theorem patch_patch (c : ty_bytes) (o : Nat) (bs1 bs2 : ty_bytes) :
    patch (patch c o bs1) (o + bs1.length) bs2 = patch c o (bs1 ++ bs2) := by
  apply list_ext_getD
  · simp only [patch_length, List.length_append]; omega
  · intro i
    simp only [patch_getD, List.length_append]
    by_cases h1 : i < o
    · simp [h1, show i < o + bs1.length by omega]
    · by_cases h2 : i < o + bs1.length
      · simp only [h1, h2, if_true, if_false, show i < o + (bs1.length + bs2.length) by omega]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
        rw [if_pos (by omega)]
      · simp only [h1, h2, if_false]
        by_cases h3 : i < o + bs1.length + bs2.length
        · simp only [h3, if_true, show i < o + (bs1.length + bs2.length) by omega]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
          rw [if_neg (by omega)]; congr 2; omega
        · simp only [h3, if_false, show ¬ i < o + (bs1.length + bs2.length) by omega]

/-! ## The port's `pwrite` -/

theorem list_array_write_full (c : ty_bytes) (o : Nat) (bs : ty_bytes) :
    T_list_array.list_array_write (bs, 0, bs.length) (c, o) = some (patch c o bs) := by
  simp [patch, T_list_array.list_array_write]

theorem list_array_write_take (c : ty_bytes) (o : Nat) (bs : ty_bytes) {k : Nat} (hk : k ≤ bs.length) :
    T_list_array.list_array_write (bs, 0, k) (c, o) = some (patch c o (bs.take k)) := by
  rw [← list_array_write_full]
  simp [T_list_array.list_array_write, T_list_array.char_list_sub, Nat.min_eq_left hk, Nat.not_lt.mpr hk,
    List.take_take]

theorem mem_run_pwrite {fs : dir_heap_state} {i : dh_file_ref} {bs : ty_bytes} {o : Nat}
    (hb : bs ≠ []) {y : monad_state dir_heap_state ret_value} :
    y ∈ run_fsmonad (fsop_pwrite dir_heap_ops (.File_ref_entry i) bs bs.length (Int.ofNat o)) fs ↔
      ∃ k ≤ bs.length, y = .Normal_state
        (dhops_write fs i (patch ((dh_lookup_file fs i).getD default).dhf_contents o (bs.take k)))
        (.RV_num k) := by
  have hl : bs.length ≠ 0 := by simpa using hb
  unfold fsop_pwrite
  rw [mem_run_bind]
  have hc : run_fsmonad (fsop_pwrite_checks dir_heap_ops (.File_ref_entry i) bs bs.length (Int.ofNat o)) fs =
      [.Normal_state fs dummy_return_value] := by
    apply run_drop_normal <;>
      simp [fsm_cond_raise, fsm_cond_raises, fsm_cond_raises_specials, fsm_do_nothing, run_fsmonad,
        fsm_normal, is_dir_ref_entry, finset_singleton]
  rw [hc]
  simp only [List.mem_singleton, exists_eq_left, fsm_bind_process_single_state, fsop_pwrite_core]
  rw [mem_run_bind]
  simp only [run_fsm_get_state, List.mem_singleton, exists_eq_left, fsm_bind_process_single_state, hl, if_false]
  rw [mem_run_bind]
  simp only [mem_run_choose_nat]
  simp only [fsm_bind_process_single_state, dir_heap_ops, dhops_read, dest_RV_bytes]
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, h⟩
    refine ⟨k, hk, ?_⟩
    simp only [list_array_write_take _ _ _ hk, run_fsm_put_state_return, List.mem_singleton] at h
    exact h
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    simp only [list_array_write_take _ _ _ hk, run_fsm_put_state_return, List.mem_singleton]
    rfl

theorem run_pwrite_nil {fs : dir_heap_state} {i : dh_file_ref} {o : Nat} :
    run_fsmonad (fsop_pwrite dir_heap_ops (.File_ref_entry i) [] 0 (Int.ofNat o)) fs =
      [.Normal_state fs (.RV_num 0)] := by
  simp [fsop_pwrite, fsop_pwrite_checks, fsop_pwrite_core, fsm_cond_raise, fsm_cond_raises,
    fsm_cond_raises_specials, fsm_do_nothing, fsm_normal, is_dir_ref_entry, finset_singleton,
    fsm_parallel_composition_drop, finset_partition, is_Normal_state, finset_is_empty, finset_union,
    finset_insert, bind, fsm_bind, finset_bigunion_image, fsm_bind_process_single_state, run_fsmonad,
    fsm_get_state, fsm_return]

/-! ## A whole `write` -/

/-- the file `i` (the default file if there is none) -/
def fileOf (fs : dir_heap_state) (i : dh_file_ref) : dh_file := (dh_lookup_file fs i).getD default

/-- where a write through `fst` goes: the offset, or the end of the file with `O_APPEND` -/
def writeOfs (fs : dir_heap_state) (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref) : Nat :=
  if finset_mem open_flag.O_APPEND fst.fids_oflags then (fileOf fs i).dhf_contents.length
  else fst.fids_offset

/-- the file system after writing `bs` at `o` in file `i` -/
def fsWrite (fs : dir_heap_state) (i : dh_file_ref) (o : Nat) (bs : ty_bytes) : dir_heap_state :=
  if bs = [] then fs else dhops_write fs i (patch (fileOf fs i).dhf_contents o bs)

/-- the state after a write of `bs` through the open file `fid` (state `fst`, file `i`) -/
def osWrite (os : dh_os_state) (fid : ty_fid) (fst : fid_state dh_dir_ref dh_file_ref)
    (i : dh_file_ref) (bs : ty_bytes) : dh_os_state :=
  let o := writeOfs os.oss_fs_state fst i
  { os with
    oss_fs_state := fsWrite os.oss_fs_state i o bs
    oss_fid_table := fmap_update os.oss_fid_table (fid, { fst with fids_offset := o + bs.length }) }

/-- the state after the internal step of a write that wrote the first `k` bytes of `bs` -/
def wStep (s1 : dh_os_state) (q : per_process_state dh_dir_ref) (fid : ty_fid)
    (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref) (bs : ty_bytes) (k : Nat) : dh_os_state :=
  let o := writeOfs s1.oss_fs_state fst i
  { s1 with
    oss_fs_state := if bs = [] then s1.oss_fs_state
      else dhops_write s1.oss_fs_state i (patch (fileOf s1.oss_fs_state i).dhf_contents o (bs.take k))
    oss_pid_table := ⟨[(pid1, { q with pps_pid_run_state := .PENDING_RETURN (.Value (.RV_num k)) })]⟩
    oss_fid_table := fmap_update s1.oss_fid_table (fid, { fst with fids_offset := o + k }) }

theorem mem_os_write {env : dh_environment} {s1 : dh_os_state} {q : per_process_state dh_dir_ref}
    {fd : Nat} {fds : fd_state} {fst : fid_state dh_dir_ref dh_file_ref} {i : dh_file_ref}
    {bs : ty_bytes} (hops : env.env_ops = dir_heap_ops)
    (ht : s1.oss_pid_table = ⟨[(pid1, q)]⟩)
    (hfd : fmap_lookup q.pps_fd_table (.FD fd) = some fds)
    (hfid : fmap_lookup s1.oss_fid_table fds.fds_fid = some fst)
    (hent : fst.fids_entry = .File_ref_entry i)
    (hw : (finset_mem open_flag.O_WRONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true)
    {x : dh_os_state_or_special} :
    x ∈ os_write env pid1 (.FD fd) bs bs.length none s1 ↔
      ∃ k ≤ bs.length, x = .OS_normal (wStep s1 q fds.fds_fid fst i bs k) := by
  have hl : lookup_fid_of_fd s1 pid1 (.FD fd) = some (fds.fds_fid, fst) := by
    simp [lookup_fid_of_fd, lookup_per_process_state, ht, hfd, hfid]
  have ho : (if (!finset_mem open_flag.O_APPEND fst.fids_oflags) = true then Int.ofNat fst.fids_offset
      else Int.ofNat (file_get_size dir_heap_ops s1.oss_fs_state i)) =
      Int.ofNat (writeOfs s1.oss_fs_state fst i) := by
    unfold writeOfs
    cases finset_mem open_flag.O_APPEND fst.fids_oflags <;>
      simp [file_get_size, dir_heap_ops, dhops_read, dest_RV_bytes, fileOf, T_list_array.dim]
  unfold os_write
  simp only [hl, hw, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_false]
  rw [hent, hops]
  simp only [ho]
  simp only [mem_finset_image]
  by_cases hb : bs = []
  · subst hb
    simp only [List.length_nil, run_pwrite_nil, List.mem_singleton, exists_eq_left, Nat.le_zero,
      exists_eq_left]
    rw [eq_comm]
    simp [wStep, update_pending_return_and_fs_state, lookup_per_process_state, ht, hent]
  · simp only [mem_run_pwrite hb]
    constructor
    · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      simp [wStep, update_pending_return_and_fs_state, lookup_per_process_state, ht, hent, hb, fileOf]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
      simp [wStep, update_pending_return_and_fs_state, lookup_per_process_state, ht, hent, hb, fileOf]

/-- A write of `bs` to a regular file open for writing has one outcome: all of `bs` is written. -/
theorem sibylOutcomes_write {os : dh_os_state} {pps : per_process_state dh_dir_ref} {fd : Nat}
    {fds : fd_state} {fst : fid_state dh_dir_ref dh_file_ref} {i : dh_file_ref} {bs : ty_bytes}
    (hs : Solo os pps) (hops : os.oss_env.env_ops = dir_heap_ops)
    (hfd : fmap_lookup pps.pps_fd_table (.FD fd) = some fds)
    (hfid : fmap_lookup os.oss_fid_table fds.fds_fid = some fst)
    (hent : fst.fids_entry = .File_ref_entry i)
    (hw : (finset_mem open_flag.O_WRONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true) :
    sibylOutcomes os (.OS_EXTENDED_CMD (.OS_DET_WRITE (.FD fd) bs bs.length)) =
      [some (.Value (.RV_num bs.length), osWrite os fds.fds_fid fst i bs)] := by
  unfold sibylOutcomes
  rw [trans_call hs]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau rfl rfl]
  simp only [os_trans_pid_core, paths_of_ty_os_command, paths_of_ty_os_ext_command, List.any_nil,
    Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command]
  generalize hq : ({ pps with pps_pid_run_state := .BLOCKED_CALL (.OS_EXTENDED_CMD (.OS_DET_WRITE (.FD fd) bs bs.length)) } :
    per_process_state dh_dir_ref) = q
  generalize hs1 : ({ os with oss_pid_table := ⟨[(pid1, q)]⟩ } : dh_os_state) = s1
  have ht : s1.oss_pid_table = ⟨[(pid1, q)]⟩ := by rw [← hs1]
  have hfd' : fmap_lookup q.pps_fd_table (.FD fd) = some fds := by rw [← hq]; exact hfd
  have hfid' : fmap_lookup s1.oss_fid_table fds.fds_fid = some fst := by rw [← hs1]; exact hfid
  have hmem := fun x => mem_os_write (env := update_env_permissions_for_pid s1 pid1 s1.oss_env)
    (bs := bs) (by rw [← hs1]; exact hops) ht hfd' hfid' hent hw (x := x)
  have hrv : ∀ k, rvOf pid1 (.OS_normal (wStep s1 q fds.fds_fid fst i bs k) : dh_os_state_or_special) =
      some (.RV_num k) := by
    intro k; simp [rvOf, wStep, get_run_state, lookup_per_process_state]
  let val : dh_os_state_or_special → Nat := fun x =>
    match rvOf pid1 x with | some (.RV_num n) => n | _ => 0
  obtain ⟨p, hp, hdet, hmax⟩ := os_determinise_max os_determinise_less_read_write pid1
    (os_write (update_env_permissions_for_pid s1 pid1 s1.oss_env) pid1 (.FD fd) bs bs.length none s1) val
    (by
      intro e
      have := (hmem _).mpr ⟨0, Nat.zero_le _, rfl⟩
      rw [e] at this; cases this)
    (by
      intro x hx; obtain ⟨k, -, rfl⟩ := (hmem x).mp hx; exact ⟨_, hrv k⟩)
    (by
      intro x hx y hy a b ha hb
      obtain ⟨k, -, rfl⟩ := (hmem x).mp hx
      obtain ⟨l, -, rfl⟩ := (hmem y).mp hy
      rw [hrv] at ha hb; cases ha; cases hb
      simp [val, hrv, os_determinise_less_read_write])
  obtain ⟨k, hk, rfl⟩ := (hmem p).mp hp
  have hk' : k = bs.length := by
    have := hmax _ ((hmem _).mpr ⟨bs.length, Nat.le_refl _, rfl⟩)
    simp only [val, hrv] at this; omega
  subst hk'
  rw [show os.oss_env = s1.oss_env by rw [← hs1], hdet]
  have ht2 : (wStep s1 q fds.fds_fid fst i bs bs.length).oss_pid_table =
      ⟨[(pid1, { q with pps_pid_run_state := .PENDING_RETURN (.Value (.RV_num bs.length)) })]⟩ := rfl
  obtain ⟨hal, hret⟩ := trans_return ht2 rfl
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hal, hret, List.filterMap_cons, List.filterMap_nil]
  subst hs1; subst hq
  have hpps : ({ pps with pps_pid_run_state := ty_pps_pid_run_state.RUNNING } : per_process_state dh_dir_ref) = pps := by
    cases pps; simp only at hs ⊢; rw [← hs.running]
  simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
  obtain ⟨htab, -⟩ := hs
  cases os
  simp only at htab
  subst htab
  simp only [osWrite, wStep, fsWrite, List.take_length, hpps]

/-! ## Two writes are one -/

theorem fileOf_write (fs : dir_heap_state) (i : dh_file_ref) (c : ty_bytes) :
    fileOf (dhops_write fs i c) i = { fileOf fs i with dhf_contents := c } := by
  simp [fileOf, dhops_write, dh_lookup_file, dh_update_files, fmap_update_option]

theorem dhops_write_write (fs : dir_heap_state) (i : dh_file_ref) (c c' : ty_bytes) :
    dhops_write (dhops_write fs i c) i c' = dhops_write fs i c' := by
  rw [show dhops_write (dhops_write fs i c) i c' =
    dh_update_files (dhops_write fs i c) i (some { fileOf (dhops_write fs i c) i with dhf_contents := c' }) from rfl]
  rw [fileOf_write]
  simp only [dhops_write, dh_update_files, fmap_update_option, fmap_update_update]
  rfl

/-- the offset after a write -/
theorem writeOfs_after (fs : dir_heap_state) (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref)
    (bs : ty_bytes) :
    writeOfs (fsWrite fs i (writeOfs fs fst i) bs) { fst with fids_offset := writeOfs fs fst i + bs.length } i =
      writeOfs fs fst i + bs.length := by
  unfold writeOfs
  cases h : finset_mem open_flag.O_APPEND fst.fids_oflags
  · simp
  · simp only [if_true, fsWrite]
    split
    · simp_all
    · rw [fileOf_write, patch_length]; simp

/-- Writing `bs1` and then `bs2` through the same open file is writing `bs1 ++ bs2`. -/
theorem osWrite_append (os : dh_os_state) (fid : ty_fid) (fst : fid_state dh_dir_ref dh_file_ref)
    (i : dh_file_ref) (bs1 bs2 : ty_bytes) :
    osWrite (osWrite os fid fst i bs1) fid
        { fst with fids_offset := writeOfs os.oss_fs_state fst i + bs1.length } i bs2 =
      osWrite os fid fst i (bs1 ++ bs2) := by
  simp only [osWrite]
  rw [writeOfs_after, fmap_update_update]
  simp only [List.length_append, Nat.add_assoc]
  congr 1
  simp only [fsWrite]
  by_cases h1 : bs1 = []
  · subst h1; simp
  by_cases h2 : bs2 = []
  · subst h2; simp [h1]
  simp only [h1, h2, if_false, List.append_eq_nil_iff, and_false, dhops_write_write, fileOf_write,
    patch_patch]

/-! ## `write` in the model -/

/-- an open file description of process 1 that `write` (or `read`) reaches through `fd` -/
structure OpenFile (os : dh_os_state) (pps : per_process_state dh_dir_ref) (fd : Nat) (fid : ty_fid)
    (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref) : Prop where
  solo : Solo os pps
  ops : os.oss_env.env_ops = dir_heap_ops
  fd : (fmap_lookup pps.pps_fd_table (.FD fd)).map (·.fds_fid) = some fid
  fid : fmap_lookup os.oss_fid_table fid = some fst
  entry : fst.fids_entry = .File_ref_entry i

theorem OpenFile.write {os pps fd fid fst i} (h : OpenFile os pps fd fid fst i) (bs : ty_bytes) :
    OpenFile (osWrite os fid fst i bs) pps fd fid
      { fst with fids_offset := writeOfs os.oss_fs_state fst i + bs.length } i where
  solo := ⟨h.solo.table, h.solo.running⟩
  ops := h.ops
  fd := h.fd
  fid := by simp [osWrite]
  entry := h.entry

theorem sibylOutcomes_write' {os pps fd fid fst i} (h : OpenFile os pps fd fid fst i)
    (hw : (finset_mem open_flag.O_WRONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true)
    (bs : ty_bytes) :
    sibylOutcomes os (.OS_EXTENDED_CMD (.OS_DET_WRITE (.FD fd) bs bs.length)) =
      [some (.Value (.RV_num bs.length), osWrite os fid fst i bs)] := by
  obtain ⟨fds, hfd, rfl⟩ : ∃ fds, fmap_lookup pps.pps_fd_table (.FD fd) = some fds ∧ fds.fds_fid = fid := by
    have := h.fd
    cases e : fmap_lookup pps.pps_fd_table (.FD fd) with
    | none => rw [e] at this; cases this
    | some fds => rw [e] at this; exact ⟨fds, rfl, Option.some.inj this⟩
  exact sibylOutcomes_write h.solo h.ops hfd h.fid h.entry hw

/-! ## `write` in the model: stdout, stderr and regular files -/

/-- `fd` is open for writing in `fst` -/
def Writable (fst : fid_state dh_dir_ref dh_file_ref) : Prop :=
  (finset_mem open_flag.O_WRONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true

/-- a `write` to `fd` succeeds: `fd` is stdout or stderr, or a regular file open for writing -/
def WriteTarget (w : World) (fd : Nat) : Prop :=
  (fd = 1 ∧ w.isStream 1 = true) ∨ (fd = 2 ∧ w.isStream 2 = true) ∨
    (w.isStream fd = false ∧ ∃ pps fid fst i, OpenFile w.os pps fd fid fst i ∧ Writable fst)

/-- the world after `write(fd, bs)` -/
def wWrite (w : World) (fd : Nat) (bs : ByteSeq) : World :=
  if w.isStream fd then
    if fd = 1 then { w with out := w.out ++ bs }
    else if fd = 2 then { w with err := w.err ++ bs }
    else w
  else
    match lookup_fid_of_fd w.os pid1 (.FD fd) with
    | some (fid, fst) =>
      match fst.fids_entry with
      | .File_ref_entry i => { w with os := osWrite w.os fid fst i bs }
      | .Dir_ref_entry _ => w
    | none => w

theorem OpenFile.lookup {os pps fd fid fst i} (h : OpenFile os pps fd fid fst i) :
    lookup_fid_of_fd os pid1 (.FD fd) = some (fid, fst) := by
  have hfd := h.fd
  simp only [lookup_fid_of_fd, lookup_per_process_state, h.solo.table, fmap_lookup_single,
    Option.getD_some]
  cases e : fmap_lookup pps.pps_fd_table (.FD fd) with
  | none => rw [e] at hfd; cases hfd
  | some fds => rw [e] at hfd; cases hfd; simp [h.fid]

theorem isStream_osWrite (w : World) (fid fst i bs) (fd : Nat) :
    { w with os := osWrite w.os fid fst i bs }.isStream fd = w.isStream fd := rfl

theorem wWrite_file {w : World} {fd pps fid fst i} (hs : w.isStream fd = false)
    (h : OpenFile w.os pps fd fid fst i) (bs : ByteSeq) :
    wWrite w fd bs = { w with os := osWrite w.os fid fst i bs } := by
  simp [wWrite, hs, h.lookup, h.entry]

theorem wWrite_out {w : World} (hs : w.isStream 1 = true) (bs : ByteSeq) :
    wWrite w 1 bs = { w with out := w.out ++ bs } := by
  simp [wWrite, hs]

theorem wWrite_err {w : World} (hs : w.isStream 2 = true) (bs : ByteSeq) :
    wWrite w 2 bs = { w with err := w.err ++ bs } := by
  simp [wWrite, hs]

theorem wWrite_append {w : World} {fd : Nat} (h : WriteTarget w fd) (bs1 bs2 : ByteSeq) :
    wWrite (wWrite w fd bs1) fd bs2 = wWrite w fd (bs1 ++ bs2) := by
  rcases h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨hs, pps, fid, fst, i, hf, -⟩
  · rw [wWrite_out hs, wWrite_out hs, wWrite_out (by exact hs)]; simp
  · rw [wWrite_err hs, wWrite_err hs, wWrite_err (by exact hs)]; simp
  · rw [wWrite_file hs hf, wWrite_file hs hf, wWrite_file (by rw [isStream_osWrite]; exact hs) (hf.write bs1)]
    simp only [osWrite_append]

theorem WriteTarget.wWrite {w : World} {fd : Nat} (h : WriteTarget w fd) (bs : ByteSeq) :
    WriteTarget (wWrite w fd bs) fd := by
  rcases h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨hs, pps, fid, fst, i, hf, hw⟩
  · left; rw [wWrite_out hs]; exact ⟨rfl, hs⟩
  · right; left; rw [wWrite_err hs]; exact ⟨rfl, hs⟩
  · right; right
    rw [wWrite_file hs hf]
    exact ⟨by rw [isStream_osWrite]; exact hs, pps, fid, _, i, hf.write bs, hw⟩

/-- `writev`: writing the concatenation of the buffers is writing them one after another. (With
no buffer at all the two differ: `write(fd, "")` with `O_APPEND` moves the offset to the end.) -/
theorem writev_as_writes {w : World} {fd : Nat} (h : WriteTarget w fd) (bs : ByteSeq) :
    ∀ bss : List ByteSeq,
      wWrite w fd (bs :: bss).flatten = bss.foldl (fun w bs => wWrite w fd bs) (wWrite w fd bs) := by
  intro bss
  induction bss generalizing w bs with
  | nil => simp
  | cons b bss ih =>
    rw [List.foldl_cons, ← ih (h.wWrite bs), wWrite_append h]
    simp

/-! ## The `write` call -/

theorem pick_single {α : Type} {x : α} {nr : Nat} {what : String} {c : Choices} {σ : Sys} :
    pick [x] nr what c σ = (.ok x, { σ with pos := σ.pos + 1 }) := by
  unfold pick choice
  simp [bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, get,
    getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
    pure, ReaderT.pure, ExceptT.pure, StateT.pure, Functor.map, StateT.map, read, readThe,
    MonadReaderOf.read, ReaderT.read, set, MonadStateOf.set, StateT.set, Nat.mod_one]

/-- a SibylFS call with a single outcome takes it, reading (and ignoring) one choice -/
theorem sibyl_single {nr : Nat} {cmd : ty_os_command} {c : Choices} {σ : Sys}
    {ev : error_or_value ret_value} {os : dh_os_state}
    (h : sibylOutcomes σ.w.os cmd = [some (ev, os)]) :
    SysM.sibyl nr cmd c σ = (.ok ev, { σ with w := { σ.w with os }, pos := σ.pos + 1 }) := by
  rw [sibyl_run, h, pick_single]

theorem write_run {σ : Sys} {c : Choices} {nr fd : Nat} {bs : ByteSeq} (h : WriteTarget σ.w fd) :
    ∃ p, Sys.write nr fd bs c σ =
      (.ok (), { σ with w := wWrite σ.w fd bs, pos := p,
                        m := { σ.m.setX 10 (BitVec.ofInt 64 bs.length) with pc := σ.m.pc + 4 } }) := by
  rcases h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨hs, pps, fid, fst, i, hf, hw⟩
  · exact ⟨σ.pos, by rw [show ((1 : Nat) : Int) = 1 from rfl, write_stdout hs, wWrite_out hs]⟩
  · exact ⟨σ.pos, by rw [show ((2 : Nat) : Int) = 2 from rfl, write_stderr hs, wWrite_err hs]⟩
  · refine ⟨σ.pos + 1, ?_⟩
    rw [wWrite_file hs hf]
    have hso := sibylOutcomes_write' hf hw bs
    unfold Sys.write
    rw [bind_run, isStream_run]
    simp only [Int.toNat_natCast, hs, Bool.and_false, Bool.false_eq_true, if_false]
    rw [bind_run, sibyl_single (nr := nr) (c := c) hso]
    simp only [retEv, ret_run]

/-- **Writes coalesce.** `write(fd, bs1); write(fd, bs2)` leaves the world as `write(fd, bs1 ++ bs2)`
does, when `fd` is stdout, stderr or a regular file open for writing. -/
theorem write_coalesce {σ : Sys} {c : Choices} {nr fd : Nat} (h : WriteTarget σ.w fd)
    (bs1 bs2 : ByteSeq) :
    ∃ σ1 σ2 σ', Sys.write nr fd bs1 c σ = (.ok (), σ1) ∧ Sys.write nr fd bs2 c σ1 = (.ok (), σ2) ∧
      Sys.write nr fd (bs1 ++ bs2) c σ = (.ok (), σ') ∧ σ2.w = σ'.w := by
  obtain ⟨p1, h1⟩ := write_run (nr := nr) (c := c) (bs := bs1) h
  let σ1 : Sys := { σ with w := wWrite σ.w fd bs1, pos := p1, m := { σ.m.setX 10 (BitVec.ofInt 64 bs1.length) with pc := σ.m.pc + 4 } }
  obtain ⟨p2, h2⟩ := write_run (σ := σ1) (nr := nr) (c := c) (bs := bs2) (h.wWrite bs1)
  obtain ⟨p3, h3⟩ := write_run (nr := nr) (c := c) (bs := bs1 ++ bs2) h
  exact ⟨_, _, _, h1, h2, h3, wWrite_append h bs1 bs2⟩

/-! ## Reads -/

/-- the bytes a read of `len` at `o` returns from contents `c` -/
def readAt (c : ty_bytes) (o len : Nat) : ty_bytes := (c.drop o).take len

theorem mem_run_pread {env : dh_environment} (hops : env.env_ops = dir_heap_ops)
    {fs : dir_heap_state} {i : dh_file_ref} {len o : Nat} {y : monad_state dir_heap_state ret_value} :
    y ∈ run_fsmonad (fsop_pread env (.File_ref_entry i) len (Int.ofNat o)) fs ↔
      ∃ k ≤ (if o + len ≤ (fileOf fs i).dhf_contents.length then len
             else (fileOf fs i).dhf_contents.length - o),
        y = .Normal_state fs (.RV_bytes (readAt (fileOf fs i).dhf_contents o k)) := by
  have hc : run_fsmonad (fsop_pread_checks env (.File_ref_entry i) len (Int.ofNat o)) fs =
      [.Normal_state fs dummy_return_value] := by
    apply run_drop_normal <;>
      simp [fsm_cond_raise, fsm_cond_raises, fsm_cond_raises_specials, fsm_do_nothing, run_fsmonad,
        fsm_normal, finset_singleton]
  unfold fsop_pread
  rw [mem_run_bind, hc]
  simp only [List.mem_singleton, exists_eq_left, fsm_bind_process_single_state, fsop_pread_core]
  rw [mem_run_bind]
  simp only [run_fsm_get_state, List.mem_singleton, exists_eq_left, fsm_bind_process_single_state]
  rw [mem_run_bind]
  simp only [hops, dir_heap_ops, dhops_read, run_fsm_put_state, List.mem_singleton, exists_eq_left,
    fsm_bind_process_single_state, dest_RV_bytes, T_list_array.dim]
  rw [mem_run_bind]
  simp only [mem_run_choose_nat, fsm_bind_process_single_state, run_fsm_return]
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, h⟩
    simp only [List.mem_singleton] at h
    exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    simp only [List.mem_singleton]; rfl

/-- `fd` is open for reading in `fst` -/
def Readable (fst : fid_state dh_dir_ref dh_file_ref) : Prop :=
  (finset_mem open_flag.O_RDONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true

/-- the state after the internal step of a read that returned the first `k` bytes available -/
def rStep (s1 : dh_os_state) (q : per_process_state dh_dir_ref) (fid : ty_fid)
    (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref) (k : Nat) : dh_os_state :=
  let bs := readAt (fileOf s1.oss_fs_state i).dhf_contents fst.fids_offset k
  { s1 with
    oss_pid_table := ⟨[(pid1, { q with pps_pid_run_state := .PENDING_RETURN (.Value (.RV_bytes bs)) })]⟩
    oss_fid_table := fmap_update s1.oss_fid_table (fid, { fst with fids_offset := fst.fids_offset + bs.length }) }

theorem mem_os_read {env : dh_environment} {s1 : dh_os_state} {q : per_process_state dh_dir_ref}
    {fd : Nat} {fds : fd_state} {fst : fid_state dh_dir_ref dh_file_ref} {i : dh_file_ref}
    {len : Nat} (hops : env.env_ops = dir_heap_ops)
    (ht : s1.oss_pid_table = ⟨[(pid1, q)]⟩)
    (hfd : fmap_lookup q.pps_fd_table (.FD fd) = some fds)
    (hfid : fmap_lookup s1.oss_fid_table fds.fds_fid = some fst)
    (hent : fst.fids_entry = .File_ref_entry i) (hr : Readable fst)
    {x : dh_os_state_or_special} :
    x ∈ os_read env pid1 (.FD fd) len none s1 ↔
      ∃ k ≤ (if fst.fids_offset + len ≤ (fileOf s1.oss_fs_state i).dhf_contents.length then len
             else (fileOf s1.oss_fs_state i).dhf_contents.length - fst.fids_offset),
        x = .OS_normal (rStep s1 q fds.fds_fid fst i k) := by
  have hl : lookup_fid_of_fd s1 pid1 (.FD fd) = some (fds.fds_fid, fst) := by
    simp [lookup_fid_of_fd, lookup_per_process_state, ht, hfd, hfid]
  unfold os_read
  simp only [hl, show (finset_mem open_flag.O_RDONLY fst.fids_oflags || finset_mem open_flag.O_RDWR fst.fids_oflags) = true from hr,
    Bool.true_or, Bool.not_true, Bool.false_eq_true, if_false]
  rw [hent]
  simp only [mem_finset_image, mem_run_pread hops]
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k, hk, ?_⟩
    simp [rStep, update_pending_return_and_fs_state, lookup_per_process_state, ht, hent, T_list_array.dim]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
    simp [rStep, update_pending_return_and_fs_state, lookup_per_process_state, ht, hent, T_list_array.dim]

/-- the most a read of `len` at `o` can return from `c` -/
def readMax (c : ty_bytes) (o len : Nat) : Nat := if o + len ≤ c.length then len else c.length - o

theorem readAt_length (c : ty_bytes) (o len : Nat) {k : Nat} (hk : k ≤ readMax c o len) :
    (readAt c o k).length = k := by
  unfold readMax at hk; simp only [readAt, List.length_take, List.length_drop]; split at hk <;> omega

theorem readAt_max (c : ty_bytes) (o len : Nat) : readAt c o (readMax c o len) = readAt c o len := by
  unfold readMax readAt; split
  · rfl
  · rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]

/-- the state after a read of `len` through the open file `fid` (state `fst`, file `i`) -/
def osRead (os : dh_os_state) (fid : ty_fid) (fst : fid_state dh_dir_ref dh_file_ref)
    (i : dh_file_ref) (len : Nat) : dh_os_state :=
  { os with oss_fid_table := fmap_update os.oss_fid_table (fid, { fst with fids_offset :=
      fst.fids_offset + (readAt (fileOf os.oss_fs_state i).dhf_contents fst.fids_offset len).length }) }

/-- A read of `len` from a regular file open for reading has one outcome: all that is available,
up to `len`, from the offset. -/
theorem sibylOutcomes_read {os pps fd fid fst i} (h : OpenFile os pps fd fid fst i) (hr : Readable fst)
    (len : Nat) :
    sibylOutcomes os (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd) len)) =
      [some (.Value (.RV_bytes (readAt (fileOf os.oss_fs_state i).dhf_contents fst.fids_offset len)),
        osRead os fid fst i len)] := by
  obtain ⟨fds, hfd, rfl⟩ : ∃ fds, fmap_lookup pps.pps_fd_table (.FD fd) = some fds ∧ fds.fds_fid = fid := by
    have := h.fd
    cases e : fmap_lookup pps.pps_fd_table (.FD fd) with
    | none => rw [e] at this; cases this
    | some fds => rw [e] at this; exact ⟨fds, rfl, Option.some.inj this⟩
  have hs := h.solo
  unfold sibylOutcomes
  rw [trans_call hs]
  simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [trans_tau rfl rfl]
  simp only [os_trans_pid_core, paths_of_ty_os_command, paths_of_ty_os_ext_command, List.any_nil,
    Bool.false_and, Bool.false_eq_true, if_false, os_run_os_command]
  generalize hq : ({ pps with pps_pid_run_state := .BLOCKED_CALL (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd) len)) } :
    per_process_state dh_dir_ref) = q
  generalize hs1 : ({ os with oss_pid_table := ⟨[(pid1, q)]⟩ } : dh_os_state) = s1
  have ht : s1.oss_pid_table = ⟨[(pid1, q)]⟩ := by rw [← hs1]
  have hfd' : fmap_lookup q.pps_fd_table (.FD fd) = some fds := by rw [← hq]; exact hfd
  have hfid' : fmap_lookup s1.oss_fid_table fds.fds_fid = some fst := by rw [← hs1]; exact h.fid
  have hmem := fun x => mem_os_read (env := update_env_permissions_for_pid s1 pid1 s1.oss_env)
    (len := len) (by rw [← hs1]; exact h.ops) ht hfd' hfid' h.entry hr (x := x)
  have hfs : s1.oss_fs_state = os.oss_fs_state := by rw [← hs1]
  rw [hfs] at hmem
  let c := (fileOf os.oss_fs_state i).dhf_contents
  have hrv : ∀ k, rvOf pid1 (.OS_normal (rStep s1 q fds.fds_fid fst i k) : dh_os_state_or_special) =
      some (.RV_bytes (readAt (fileOf s1.oss_fs_state i).dhf_contents fst.fids_offset k)) := by
    intro k; simp [rvOf, rStep, get_run_state, lookup_per_process_state]
  rw [hfs] at hrv
  let val : dh_os_state_or_special → Nat := fun x =>
    match rvOf pid1 x with | some (.RV_bytes b) => b.length | _ => 0
  have hval : ∀ k ≤ readMax c fst.fids_offset len,
      val (.OS_normal (rStep s1 q fds.fds_fid fst i k)) = k := by
    intro k hk; simp only [val, hrv]; exact readAt_length _ _ _ hk
  obtain ⟨p, hp, hdet, hmax⟩ := os_determinise_max os_determinise_less_read_write pid1
    (os_read (update_env_permissions_for_pid s1 pid1 s1.oss_env) pid1 (.FD fd) len none s1) val
    (by
      intro e
      have := (hmem _).mpr ⟨0, Nat.zero_le _, rfl⟩
      rw [e] at this; cases this)
    (by
      intro x hx; obtain ⟨k, -, rfl⟩ := (hmem x).mp hx; exact ⟨_, hrv k⟩)
    (by
      intro x hx y hy a b ha hb
      obtain ⟨k, -, rfl⟩ := (hmem x).mp hx
      obtain ⟨l, -, rfl⟩ := (hmem y).mp hy
      rw [hrv] at ha hb; cases ha; cases hb
      simp [val, hrv, os_determinise_less_read_write, T_list_array.dim])
  obtain ⟨k, hk, rfl⟩ := (hmem p).mp hp
  have hk' : k = readMax c fst.fids_offset len := by
    have := hmax _ ((hmem _).mpr ⟨readMax c fst.fids_offset len, Nat.le_refl _, rfl⟩)
    rw [hval _ hk, hval _ (Nat.le_refl _)] at this
    exact Nat.le_antisymm hk this
  subst hk'
  rw [show os.oss_env = s1.oss_env by rw [← hs1], hdet]
  have ht2 : (rStep s1 q fds.fds_fid fst i (readMax c fst.fids_offset len)).oss_pid_table =
      ⟨[(pid1, { q with pps_pid_run_state := .PENDING_RETURN (.Value (.RV_bytes
        (readAt (fileOf s1.oss_fs_state i).dhf_contents fst.fids_offset (readMax c fst.fids_offset len)))) })]⟩ := rfl
  obtain ⟨hal, hret⟩ := trans_return ht2 rfl
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hal, hret, List.filterMap_cons, List.filterMap_nil]
  rw [hfs, readAt_max]
  subst hs1; subst hq
  have hpps : ({ pps with pps_pid_run_state := ty_pps_pid_run_state.RUNNING } : per_process_state dh_dir_ref) = pps := by
    cases pps; simp only at hs ⊢; rw [← hs.running]
  simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
  obtain ⟨htab, -⟩ := hs
  cases os
  simp only at htab
  subst htab
  simp only [osRead, rStep, hpps]
  simp only [c, readAt_max]

/-! ## Two reads are one -/

theorem readAt_append (c : ty_bytes) (o n1 n2 : Nat) :
    readAt c o n1 ++ readAt c (o + (readAt c o n1).length) n2 = readAt c o (n1 + n2) := by
  unfold readAt
  by_cases h : n1 ≤ (c.drop o).length
  · rw [List.length_take, Nat.min_eq_left h, ← List.drop_drop, List.take_add]
  · have e1 : (c.drop o).take n1 = c.drop o := List.take_of_length_le (by omega)
    have e2 : (c.drop o).take (n1 + n2) = c.drop o := List.take_of_length_le (by omega)
    rw [e1, e2, List.drop_eq_nil_of_le (show c.length ≤ o + (c.drop o).length by simp; omega)]
    simp

/-- a short first read leaves nothing for the second -/
theorem readAt_short (c : ty_bytes) (o n1 n2 : Nat) (h : (readAt c o n1).length < n1) :
    readAt c (o + (readAt c o n1).length) n2 = [] := by
  unfold readAt at *
  simp only [List.length_take, List.length_drop] at *
  rw [List.drop_eq_nil_of_le (by omega)]; simp

theorem fileOf_osRead (os : dh_os_state) (fid fst i len) :
    (osRead os fid fst i len).oss_fs_state = os.oss_fs_state := rfl

theorem osRead_append (os : dh_os_state) (fid : ty_fid) (fst : fid_state dh_dir_ref dh_file_ref)
    (i : dh_file_ref) (n1 n2 : Nat) :
    osRead (osRead os fid fst i n1) fid
        { fst with fids_offset := fst.fids_offset +
          (readAt (fileOf os.oss_fs_state i).dhf_contents fst.fids_offset n1).length } i n2 =
      osRead os fid fst i (n1 + n2) := by
  simp only [osRead, fmap_update_update, Nat.add_assoc]
  rw [← List.length_append, readAt_append]

theorem OpenFile.read {os pps fd fid fst i} (h : OpenFile os pps fd fid fst i) (len : Nat) :
    OpenFile (osRead os fid fst i len) pps fd fid
      { fst with fids_offset := fst.fids_offset +
        (readAt (fileOf os.oss_fs_state i).dhf_contents fst.fids_offset len).length } i where
  solo := ⟨h.solo.table, h.solo.running⟩
  ops := h.ops
  fd := h.fd
  fid := by simp [osRead]
  entry := h.entry

theorem Mem.writeList_append (bs1 : ByteSeq) : ∀ (M : Mem) (a : Nat) (bs2 : ByteSeq),
    M.writeList a (bs1 ++ bs2) = (M.writeList a bs1).writeList (a + bs1.length) bs2 := by
  induction bs1 with
  | nil => intro M a bs2; rfl
  | cons b bs1 ih =>
    intro M a bs2
    simp only [List.cons_append, Mem.writeList, ih, List.length_cons]
    congr 1; omega

/-! ## The `read` call on a regular file -/

/-- the bytes a read of `len` through `fst` returns -/
def readBytesOf (os : dh_os_state) (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref) (len : Nat) :
    ByteSeq :=
  readAt (fileOf os.oss_fs_state i).dhf_contents fst.fids_offset len

theorem read_run {σ : Sys} {c : Choices} {nr fd buf len : Nat} {pps fid fst i}
    (hs : σ.w.isStream fd = false) (h : OpenFile σ.w.os pps fd fid fst i) (hr : Readable fst)
    (hw : SysM.inRegions σ.w.regions (·.w) buf (readBytesOf σ.w.os fst i len).length = true) :
    Sys.read nr fd buf len c σ =
      (.ok (), let M := σ.mem.writeAll buf (readBytesOf σ.w.os fst i len)
        { σ with w := { σ.w with os := osRead σ.w.os fid fst i len }, pos := σ.pos + 1, mem := M,
                 m := { ({ σ.m with mem := M.read } : State).setX 10
                          (BitVec.ofInt 64 (readBytesOf σ.w.os fst i len).length) with
                        pc := σ.m.pc + 4 } }) := by
  unfold Sys.read
  rw [bind_run, isStream_run]
  simp only [Int.toNat_natCast, hs, Bool.and_false, Bool.false_eq_true, if_false]
  rw [bind_run, sibyl_single (nr := nr) (c := c) (sibylOutcomes_read h hr len)]
  simp only
  rw [bind_run, writeBytes_run _ _ (by exact hw)]
  rfl

/-- **Reads rechunk.** On a regular file, reading `n1` bytes into `buf` and then `n2` into
`buf + n1` leaves the world and memory as one read of `n1 + n2` into `buf`. -/
theorem read_rechunk {σ : Sys} {c : Choices} {nr fd buf n1 n2 : Nat} {pps fid fst i}
    (hs : σ.w.isStream fd = false) (h : OpenFile σ.w.os pps fd fid fst i) (hr : Readable fst)
    (hw1 : ∀ m ≤ n1, SysM.inRegions σ.w.regions (·.w) buf m = true)
    (hw2 : ∀ m ≤ n2, SysM.inRegions σ.w.regions (·.w) (buf + n1) m = true)
    (hw : ∀ m ≤ n1 + n2, SysM.inRegions σ.w.regions (·.w) buf m = true) :
    ∃ σ1 σ2 σ', Sys.read nr fd buf n1 c σ = (.ok (), σ1) ∧ Sys.read nr fd (buf + n1) n2 c σ1 = (.ok (), σ2) ∧
      Sys.read nr fd buf (n1 + n2) c σ = (.ok (), σ') ∧ σ2.w = σ'.w ∧ σ2.mem = σ'.mem := by
  have hlen : ∀ n, (readBytesOf σ.w.os fst i n).length ≤ n := by
    intro n; simp only [readBytesOf, readAt, List.length_take]; exact Nat.min_le_left _ _
  have run' : ∀ {σ : Sys} {buf len fst}, σ.w.isStream fd = false → OpenFile σ.w.os pps fd fid fst i →
      Readable fst → SysM.inRegions σ.w.regions (·.w) buf (readBytesOf σ.w.os fst i len).length = true →
      ∃ σ', Sys.read nr fd buf len c σ = (.ok (), σ') ∧
        σ'.w = { σ.w with os := osRead σ.w.os fid fst i len } ∧
        σ'.mem = σ.mem.writeAll buf (readBytesOf σ.w.os fst i len) :=
    fun hs h hr hw => ⟨_, read_run hs h hr hw, rfl, rfl⟩
  obtain ⟨σ1, e1, w1, m1⟩ := run' (buf := buf) (len := n1) hs h hr (hw1 _ (hlen n1))
  obtain ⟨σ', e', w', m'⟩ := run' (buf := buf) (len := n1 + n2) hs h hr (hw _ (hlen _))
  have hs1 : σ1.w.isStream fd = false := by rw [w1]; exact hs
  have h1 : OpenFile σ1.w.os pps fd fid
      { fst with fids_offset := fst.fids_offset + (readBytesOf σ.w.os fst i n1).length } i := by
    rw [w1]; exact h.read n1
  have hl2 : ∀ os (fst : fid_state dh_dir_ref dh_file_ref) n, (readBytesOf os fst i n).length ≤ n := by
    intro os fst n; simp only [readBytesOf, readAt, List.length_take]; exact Nat.min_le_left _ _
  obtain ⟨σ2, e2, w2, m2⟩ := run' (buf := buf + n1) (len := n2) hs1 h1 hr (by rw [w1]; exact hw2 _ (hl2 _ _ _))
  refine ⟨σ1, σ2, σ', e1, e2, e', ?_, ?_⟩
  · rw [w2, w', w1]
    simp only [readBytesOf]
    rw [osRead_append]
  · rw [m2, m', m1, w1]
    simp only [readBytesOf, fileOf_osRead, writeAll_eq]
    rw [← readAt_append, Mem.writeList_append]
    by_cases hs1 : (readAt (fileOf σ.w.os.oss_fs_state i).dhf_contents fst.fids_offset n1).length = n1
    · rw [hs1]
    · rw [readAt_short _ _ _ _ (by have := hlen n1; simp only [readBytesOf] at this; omega)]
      rfl

end RV64.User.Env
