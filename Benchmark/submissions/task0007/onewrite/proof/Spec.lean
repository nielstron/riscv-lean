import T7SymCalls

/-!
# What both programs do, and the obligation

`G wi k` is the observation of a run on input `wi` whose `openat` resolves its choice with `k`
(`openRes`): the model may not support the call (`unsupported`), refuse it (exit 1, the file system
as `openat` left it: an error leaves it unchanged in the model), or open "out" as a new empty file
(possibly replacing an old one); then `n` stars are written to it, `n` the first byte of standard
input (0 if there is none), and the program exits with 0. `RunsAs img`: every run of `img` ends with
`G wi k` for the choice `k` its `openat` saw. Two such programs may replace each other
(`obligation_of_runsAs`): a run of the baseline whose environment answers every choice with `k`
sees `k` at its `openat`.
-/

namespace Benchmark.Task0007
open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SymExec SysM

/-- the initial file system -/
def T0 (wi : WorldInput) : dir_heap_state :=
  buildTree wi.initTree (dh_init_state .ARCH_LINUX true).oss_fs_state

theorem initWorld_os (img : Image) (wi : WorldInput) : (initWorld img wi).os = os0 (T0 wi) := rfl

/-- the first byte of standard input, 0 if there is none -/
def nb (wi : WorldInput) : Nat := (wi.stdin.head?.getD 0).toNat

/-- the file system after `m` stars are written to the file open at fd 3 -/
def fin (os : dh_os_state) (m : Nat) : dir_heap_state :=
  match lookup_fid_of_fd os pid1 (.FD 3) with
  | some (fid, fst) =>
    match fst.fids_entry with
    | .File_ref_entry i => (osWrite os fid fst i (stars m)).oss_fs_state
    | .Dir_ref_entry _ => os.oss_fs_state
  | none => os.oss_fs_state

def G (wi : WorldInput) (k : Nat) : Observation :=
  match openRes (os0 (T0 wi)) k with
  | .unsup os' => ⟨view os', [], [], .unsupported LinuxAbi.SYS_openat⟩
  | .err _ os1 => ⟨view os1, [], [], .exit 1⟩
  | .ok os1 => ⟨view { os1 with oss_fs_state := fin os1 (nb wi) }, [], [], .exit 0⟩

def RunsAs (img : Image) : Prop :=
  ∀ wi, wi.Valid → ∀ c, ∃ p n, Observe (runImage img wi c n) = some (G wi (c.next p))

theorem obligation_of_runsAs {B B' : Image} (hB : RunsAs B) (hB' : RunsAs B') :
    RV64.User.Env.Obligation B B' := by
  intro wi hv _
  refine ⟨fun c => ?_, fun o ⟨c, n, h⟩ => ?_⟩
  · obtain ⟨p, n, h⟩ := hB' wi hv c
    exact ⟨n, _, h⟩
  · obtain ⟨p, n', h'⟩ := hB' wi hv c
    rw [observe_unique h h']
    obtain ⟨p2, n2, h2⟩ := hB wi hv ⟨fun _ => c.next p⟩
    exact ⟨_, n2, h2⟩

theorem view_fs {os os' : dh_os_state} (h : os.oss_fs_state = os'.oss_fs_state) : view os = view os' := by
  unfold view; rw [h]

/-- a run that reaches states from which it ends with `o` ends with `o` -/
theorem ends_of_reaches {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem} {o : Observation}
    {Q : State → World → Nat → Mem → Prop} (h : Reaches c s w pos M Q)
    (hq : ∀ s' w' pos' M', Q s' w' pos' M' → ∃ n, Observe (runIO n s' w' c pos' M') = some o) :
    ∃ n, Observe (runIO n s w c pos M) = some o := by
  obtain ⟨n0, s', w', pos', M', e, hQ⟩ := h
  obtain ⟨n, hn⟩ := hq _ _ _ _ hQ
  exact ⟨n + n0, by rw [e n]; exact hn⟩

/-! ## The file -/

/-- the world after `k` stars written to fd 3 -/
def wk (w : World) (k : Nat) : World := if k = 0 then w else wWrite w 3 (stars k)

theorem isStream3 (w : World) : w.isStream 3 = false := rfl

theorem stars_succ (k : Nat) : stars k ++ stars 1 = stars (k + 1) := by
  simp [stars, List.replicate_succ']

theorem wk_succ {w : World} (hT : WriteTarget w 3) (k : Nat) : wWrite (wk w k) 3 (stars 1) = wk w (k + 1) := by
  unfold wk
  by_cases h : k = 0
  · subst h; simp
  · rw [if_neg h, if_neg (by omega), wWrite_append hT, stars_succ]

theorem wk_target {w : World} (hT : WriteTarget w 3) (k : Nat) : WriteTarget (wk w k) 3 := by
  unfold wk; split
  · exact hT
  · exact hT.wWrite _

/-- the world just after `openat` -/
structure Opened1 (w : World) (os1 : dh_os_state) (i : dh_file_ref) : Prop where
  os : w.os = os1
  out : w.out = []
  err : w.err = []
  dirs : w.dirs = []
  opn : OpenFile os1 { ppsC with pps_pid_run_state := .RUNNING } 3 (.FID 1) (fstN i) i

theorem Opened1.target {w : World} {os1 : dh_os_state} {i : dh_file_ref} (h : Opened1 w os1 i) :
    WriteTarget w 3 :=
  Or.inr (Or.inr ⟨rfl, _, _, _, i, by rw [h.os]; exact h.opn, fstN_writable i⟩)

theorem Opened1.write {w : World} {os1 : dh_os_state} {i : dh_file_ref} (h : Opened1 w os1 i) (bs : ByteSeq) :
    wWrite w 3 bs = { w with os := osWrite os1 (.FID 1) (fstN i) i bs } := by
  rw [wWrite_file rfl (by rw [h.os]; exact h.opn), h.os]

theorem Opened1.finEq {w : World} {os1 : dh_os_state} {i : dh_file_ref} (h : Opened1 w os1 i) (m : Nat) :
    fin os1 m = (osWrite os1 (.FID 1) (fstN i) i (stars m)).oss_fs_state := by
  simp only [fin, h.opn.lookup, h.opn.entry]

/-- after `k` stars the file system is `fin os1 k`, and the file is open -/
theorem Opened1.wkEq {w : World} {os1 : dh_os_state} {i : dh_file_ref} (h : Opened1 w os1 i) (k : Nat) :
    (wk w k).os.oss_fs_state = fin os1 k ∧ (wk w k).out = [] ∧ (wk w k).err = [] ∧ (wk w k).dirs = [] ∧
      ∃ pps fid fst i, OpenFile (wk w k).os pps 3 fid fst i := by
  unfold wk
  split
  · rename_i hk
    subst hk
    refine ⟨?_, h.out, h.err, h.dirs, _, _, _, _, by rw [h.os]; exact h.opn⟩
    rw [h.finEq, h.os]
    simp [osWrite, fsWrite, stars]
  · rw [h.write]
    exact ⟨by rw [h.finEq], h.out, h.err, h.dirs, _, _, _, _, h.opn.write _⟩

end Benchmark.Task0007
