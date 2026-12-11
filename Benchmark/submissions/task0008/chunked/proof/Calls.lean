import T8Start

/-!
# `read` and `close` of fd 3, for a symbolic state

* `Sym.readFile`: `read(3, a1, cnt)` of the regular file open as fd 3 returns the bytes from its
  offset: none (the state `ss.retK 0`), or some, which become the input block of
  `ss.afterRead 0 hi`;
* `Sym.readDir`: `read(3, …)` of a directory fails with `EISDIR` (`ss.retK (-21)`);
* `Sym.close`: `close(3)` returns 0 (`ss.retK 0`).
-/

namespace RV64.User.Env.SymExec

open RV64.User Sibyl

theorem writeAll_nil (M : Mem) (a : Nat) : M.writeAll a [] = M := rfl

theorem readBytesOf_length (os : dh_os_state) (fst : fid_state dh_dir_ref dh_file_ref) (i : dh_file_ref)
    (len : Nat) : (readBytesOf os fst i len).length ≤ len := by
  simp only [readBytesOf, readAt, List.length_take]; exact Nat.min_le_left _ _

/-- **`read(3, a1, cnt)` of the regular file open as fd 3** -/
theorem Sym.readFile {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} {hi cnt : Nat} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (hok : fileReadOk P ss hi = true) (h12 : ss.reg 12 = Term.const (BitVec.ofNat 64 cnt))
    (hcnt : cnt < 2 ^ 64) (hr0 : retOk ss 0 = true)
    {pps fid fst i} (hof : OpenFile w.os pps 3 fid fst i) (hr : Readable fst) :
    Reaches c s w pos M (fun s' w' _ M' => w' = { w with os := osRead w.os fid fst i cnt } ∧
      M' = M.writeAll (s.getX 11).toNat (readBytesOf w.os fst i cnt) ∧
      (readBytesOf w.os fst i cnt = [] → ∃ ρ', Sym P ρ' (ss.retK 0) s' w' M' ∧ Agree ρ ρ' ss.vi.length) ∧
      (readBytesOf w.os fst i cnt ≠ [] → ∃ ρ', Sym P ρ' (ss.afterRead (Term.const 0) hi) s' w' M' ∧
        (ρ'.var ss.vi.length).toNat = (readBytesOf w.os fst i cnt).length ∧
        (∀ j (hj : j < (readBytesOf w.os fst i cnt).length),
          inByte8 (gam ρ' []) j = ((readBytesOf w.os fst i cnt)[j]).toBitVec) ∧
        Agree ρ ρ' ss.vi.length)) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  obtain ⟨e17, hfd, _, hc2, hreg⟩ := fileRead_regs hrel hok
  have e12 : (s.getX 12).toNat = cnt := by
    rw [hrel.regs, h12, Term.eval_const, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt]
  have hfd' : ((s.getX 10).setWidth 32).toInt = 3 := hfd
  have hwr : SysM.inRegions w.regions (·.w) (s.getX 11).toNat
      (readBytesOf w.os fst i (s.getX 12).toNat).length = true := by
    rw [hrs]; exact inRegions_mono hreg (by have := readBytesOf_length w.os fst i (s.getX 12).toNat; omega)
  have hsys := doSyscall_read_file (c := c) (pos := pos) (M := M) e17 hfd' hof hr hwr
  simp only [e12] at hsys
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, rfl, fun he => ?_, fun hne => ?_⟩
  · simp only [he, writeAll_nil, List.length_nil]
    have := Sym.retK (w' := { w with os := osRead w.os fid fst i cnt }) ⟨hrs, hrel, hM⟩ hr0 rfl
    obtain ⟨ρ', h', hag⟩ := this
    refine ⟨ρ', ?_, hag⟩
    have e0 : BitVec.ofInt 64 ((0 : Nat) : Int) = (0 : BitVec 64) := rfl
    rw [e0]
    have : ({ s with mem := M.read } : State) = s := by rw [← hM]
    rw [this]
    exact h'
  · have h1 : 1 ≤ (readBytesOf w.os fst i cnt).length := by
      rcases hl : readBytesOf w.os fst i cnt with _ | ⟨_, _⟩
      · exact absurd hl hne
      · simp
    have h2 : (readBytesOf w.os fst i cnt).length ≤ (s.getX 12).toNat := by
      rw [e12]; exact readBytesOf_length _ _ _ _
    exact Sym.afterReadFile (w' := { w with os := osRead w.os fid fst i cnt }) ⟨hrs, hrel, hM⟩ hok h1 h2 rfl

/-- **`read(3, …)` of a directory** -/
theorem Sym.readDir {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_read)) (h10 : ss.reg 10 = Term.const 3)
    (hr0 : retOk ss (BitVec.ofInt 64 (-21)) = true)
    {pps : per_process_state dh_dir_ref} {fds : fd_state} {fst : fid_state dh_dir_ref dh_file_ref}
    {d : dh_dir_ref} (hsolo : Solo w.os pps) (harch : w.os.oss_env.env_arch = .ARCH_LINUX)
    (hl : fmap_lookup pps.pps_fd_table (.FD 3) = some fds)
    (hfid : fmap_lookup w.os.oss_fid_table fds.fds_fid = some fst)
    (hent : fst.fids_entry = .Dir_ref_entry d) (hr : Readable fst) :
    Reaches c s w pos M (fun s' w' _ M' => w' = w ∧
      ∃ ρ', Sym P ρ' (ss.retK (BitVec.ofInt 64 (-21))) s' w' M' ∧ Agree ρ ρ' ss.vi.length) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_read := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : ((s.getX 10).setWidth 32).toInt = 3 := by rw [hrel.regs, h10, Term.eval_const]; rfl
  have hsys := doSyscall_read_dir (c := c) (pos := pos) (M := M) e17 e10 hsolo harch hl hfid hent hr
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, ?_⟩
  exact Sym.retK (w' := w) ⟨hrs, hrel, hM⟩ hr0 rfl

/-- **`close(3)`** -/
theorem Sym.close {c : Choices} {P : Prog} {ρ : Env} {ss : SState} {s : State} {w : World}
    {pos : Nat} {M : Mem} (h : Sym P ρ ss s w M) (hs : symStep P ss = .ecall)
    (h17 : ss.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_close)) (h10 : ss.reg 10 = Term.const 3)
    (hr0 : retOk ss 0 = true)
    {pps : per_process_state dh_dir_ref} {fds : fd_state} (hsolo : Solo w.os pps)
    (hl : fmap_lookup pps.pps_fd_table (.FD 3) = some fds) (hdirs : w.dirs = []) :
    Reaches c s w pos M (fun s' w' _ M' =>
      w' = { w with os := { w.os with oss_pid_table :=
        ⟨[(pid1, { pps with pps_fd_table := fmap_remove pps.pps_fd_table (.FD 3) })]⟩ } } ∧
      ∃ ρ', Sym P ρ' (ss.retK 0) s' w' M' ∧ Agree ρ ρ' ss.vi.length) := by
  obtain ⟨hrs, hrel, hM⟩ := h
  have ⟨hw, hst⟩ := symStep_ecall hrel hrs hs
  have e17 : (s.getX 17).toNat = LinuxAbi.SYS_close := by rw [hrel.regs, h17, Term.eval_const]; rfl
  have e10 : ((s.getX 10).setWidth 32).toInt = 3 := by rw [hrel.regs, h10, Term.eval_const]; rfl
  have hsys := doSyscall_close (c := c) (pos := pos) (M := M) e17 e10 hsolo hl hdirs
  refine ⟨1, _, _, _, _, fun fuel => runIO_ecall hw hst hsys, rfl, ?_⟩
  exact Sym.retK ⟨hrs, hrel, hM⟩ hr0 rfl

end RV64.User.Env.SymExec
