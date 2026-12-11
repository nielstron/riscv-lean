import RISCV.User.Env.Abi
import RISCV.User.Env.Confine
import RISCV.User.Env.Signals

/-!
# `doSyscall`: one `ecall`

At an `ecall` the system-call number is in `a7` and the arguments in `a0`–`a5`; the kernel's
answer goes to `a0` (a value, or `-errno`), and execution continues after the `ecall`. Everything
is read from the machine state at that moment.

* **File-system calls** become SibylFS commands (`sibyl`). RISC-V Linux has only the `*at` forms;
  `dirfd = AT_FDCWD` is supported, any other `dirfd` is unsupported. Paths are checked by
  `Confine.escape`, and `rmdir`/`rename` by the E1 exclusion, before the model runs.
* **Regular-file `read`/`write`/`pread64`/`pwrite64`** use SibylFS's deterministic variants
  (`OS_DET_*`: the result transferring the most bytes), as Linux does on regular files. The plain
  variants also allow every shorter count, including 0; then no program that retries a write would
  terminate on all choice streams.
* **stdin/stdout/stderr.** SibylFS gives fds 0–2 a dummy open file description (`FID 0`). While an
  fd below 3 still points there, it is the corresponding stream, handled here: stdin is a pipe
  (`read` returns between 1 byte and what is asked and available, a choice), stdout and stderr
  accumulate everything written. Other operations on the streams are unsupported.
* **Memory:** `brk`, anonymous private `mmap`/`munmap` (`MAP_STACK` is accepted: it only
  disables transparent huge pages), `mprotect` of memory the model knows to be mapped;
  `exit`/`exit_group`.
* **Signals** (`Signals.lean`): `rt_sigaction`, `rt_sigprocmask`, `sigaltstack` keep and return the
  signal state; no signal is ever delivered.
* **`ppoll`** on descriptors whose state the model knows without waiting: a zero or no timeout,
  the standard streams polled for errors and hang-ups only (stdin may have hung up, a choice),
  files and directories (always ready).
* **`sched_getaffinity`** of the process itself: the size of the kernel's CPU mask and the mask are
  choices (they depend on the machine).

Every other call, flag or argument ends the run as `unsupported`.
-/

namespace RV64.User.Env

open Sibyl SysM
open LinuxAbi (AT_FDCWD)

namespace SysM

def os : SysM dh_os_state := return (← world).os

def setOs (os : dh_os_state) : SysM Unit := modifyWorld fun w => { w with os }

def cs (p : ByteSeq) : cstring := .CS_Some p

/-- fd `n` is still the standard stream `n` -/
def _root_.RV64.User.Env.World.isStream (w : World) (fd : Nat) : Bool :=
  fd < 3 &&
    match fmap_lookup (lookup_per_process_state w.os pid1).pps_fd_table (.FD fd) with
    | some fds => fds.fds_fid == .FID 0
    | none => false

def isStream (fd : Nat) : SysM Bool := return (← world).isStream fd

def argInt (i : Nat) : SysM Int := return (← arg i).toInt
def argNat (i : Nat) : SysM Nat := return (← arg i).toNat

/-- an fd argument: the low 32 bits as a signed `int`; negative fds are `EBADF` in SibylFS too. -/
def argFd (i : Nat) : SysM Int := return ((← arg i).setWidth 32).toInt

/-- A path argument of an `*at` call: `dirfd` must be `AT_FDCWD`. -/
def atPath (nr dirfdIdx pathIdx : Nat) : SysM (Option ByteSeq) := do
  unless (← argFd dirfdIdx) = AT_FDCWD do unsupported nr "dirfd other than AT_FDCWD"
  readCString (← argNat pathIdx)

/-- Run a path command after exclusion E7 and the confinement check of `paths` (and exclusions E1
and E3 for `rmdir`/`rename`). -/
def fsCmd (nr : Nat) (cmd : ty_os_command) (paths : List ByteSeq) (rmdirOrRename : Bool := false) :
    SysM (error_or_value ret_value) := do
  let os ← os
  if paths.any longName then unsupported nr "E7: a name longer than NAME_MAX"
  for p in paths do
    if let some why := escape os cmd p then unsupported nr why
  if rmdirOrRename && paths.any finalDot then unsupported nr "E3: rmdir/rename of a path ending in . or .."
  if rmdirOrRename then
    let cwd := (lookup_per_process_state os pid1).pps_cwd
    for p in paths do
      let rn : res_name dh_dir_ref dh_file_ref := process_path os.oss_env os.oss_fs_state cwd cmd (cs p)
      if resNameTainted os.oss_fs_state rn then unsupported nr "E1: rmdir/rename below a renamed directory"
  sibyl nr cmd

/-- Return a SibylFS result: `RV_none` is 0, `RV_num n` is `n`, errors are `-errno`. -/
def retEv (nr : Nat) : error_or_value ret_value → SysM Unit
  | .Value .RV_none => ret 0
  | .Value (.RV_num n) => ret n
  | .Value (.RV_file_perm p) => ret (dest_file_perm p).toNat
  | .Value v => unsupported nr s!"unexpected result {repr v}"
  | .Error e => retErr nr e

/-- Map `[lo, hi)` afresh: replace whatever was mapped there by zeroed memory with `r`'s
permissions. -/
def mapFresh (lo hi : Nat) (perm : Region) : SysM Unit := do
  modifyWorld fun w => { w with regions := carve w.regions lo hi ++ [{ perm with lo, hi }] }
  setMem ((← get).mem.zero lo hi)

end SysM

/-! ## Individual calls -/

namespace Sys

def read (nr : Nat) (fd : Int) (buf count : Nat) : SysM Unit := do
  if fd ≥ 0 && (← isStream fd.toNat) then
    if fd ≠ 0 then unsupported nr "read from stdout/stderr"
    let w ← world
    let avail := w.stdin.length
    if count = 0 || avail = 0 then ret 0 else
    let k ← choice
    let n : Nat := Nat.succ (Nat.mod k (Nat.min count avail))
    writeBytes buf (w.stdin.take n)
    modifyWorld fun w => { w with stdin := w.stdin.drop n }
    ret n
  else
    match ← sibyl nr (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd.toNat) count)) with
    | .Value (.RV_bytes bs) => writeBytes buf bs; ret bs.length
    | ev => retEv nr ev

def write (nr : Nat) (fd : Int) (bs : ByteSeq) : SysM Unit := do
  if fd ≥ 0 && (← isStream fd.toNat) then
    match fd with
    | 1 => modifyWorld fun w => { w with out := w.out ++ bs }; ret bs.length
    | 2 => modifyWorld fun w => { w with err := w.err ++ bs }; ret bs.length
    | _ => unsupported nr "write to stdin"
  else
    retEv nr (← sibyl nr (.OS_EXTENDED_CMD (.OS_DET_WRITE (.FD fd.toNat) bs bs.length)))

def iovecs (nr iov cnt : Nat) : SysM (List (Nat × Nat)) := do
  if cnt > LinuxAbi.UIO_MAXIOV then unsupported nr "iovcnt > UIO_MAXIOV"
  let mut l := []
  for i in [0:cnt] do
    l := l ++ [(← readU64 (iov + 16 * i), ← readU64 (iov + 16 * i + 8))]
  return l

def getdents64 (nr : Nat) (fd : Int) (dirp count : Nat) : SysM Unit := do
  if fd ≥ 0 && (← isStream fd.toNat) then unsupported nr "getdents64 on a standard stream"
  let os ← os
  match lookup_fid_of_fd os pid1 (.FD fd.toNat) with
  | none => retErr nr .EBADF
  | some (_, fid_st) =>
  match fid_st.fids_entry with
  | .File_ref_entry _ => retErr nr .ENOTDIR
  | .Dir_ref_entry d =>
  -- the directory handle behind this fd, created by the port's `create_dh` on first use
  let dh ← match (← world).dirs.lookup fd.toNat with
    | some dh => pure dh
    | none =>
      let (os', dh) := create_dh dir_heap_ops pid1 d os
      modifyWorld fun w => { w with os := os', dirs := (fd.toNat, dh) :: w.dirs }
      pure dh
  let count := count % 2 ^ 32  -- `unsigned int count`
  let mut recs : List ByteSeq := []  -- the written bytes of each record
  let mut used := 0
  let mut remaining := count
  -- each record takes at least 24 bytes, so this bounds the number of records
  for _ in [0:count / 24 + 1] do
    let before ← world
    match ← sibyl nr (.OS_READDIR dh) with
    | .Value (.RV_bytes nm) =>
      let len := direntLen nm
      if len > remaining then
        setWorld before  -- the entry stays for the next call
        if recs.isEmpty then retErr nr .EINVAL; return
        break
      let fs := (← world).os.oss_fs_state
      let dtype :=
        if nm = dot || nm = dotdot then LinuxAbi.DT_DIR
        else match dh_resolve fs d nm with
          | some (.Dir_ref_entry _) => LinuxAbi.DT_DIR
          | some (.File_ref_entry f) => dtypeOfKind (dhops_stat_file fs f).st_kind
          | none => LinuxAbi.DT_UNKNOWN  -- removed during the scan
      let ino ← choice
      let off ← choice
      recs := recs ++ [encodeDirent (ino + 1) (off % 2 ^ 63) dtype nm]
      used := used + len
      remaining := remaining - len
    | .Value _ => break  -- RV_none: end of directory
    | .Error e =>
      if recs.isEmpty then retErr nr e; return
      setWorld before
      break
  -- each record at its offset; the padding between records is not written
  let mut addr := dirp
  for r in recs do
    writeBytes addr r
    addr := addr + direntLen (r.drop LinuxAbi.linux_dirent64_d_name_off |>.dropLast)
  ret used

def fstat (nr : Nat) (fd : Int) (buf : Nat) : SysM Unit := do
  if fd ≥ 0 && (← isStream fd.toNat) then unsupported nr "fstat on a standard stream"
  let os ← os
  match lookup_fid_of_fd os pid1 (.FD fd.toNat) with
  | none => retErr nr .EBADF
  | some (_, fid_st) =>
    let fs := os.oss_fs_state
    let st := match fid_st.fids_entry with
      | .File_ref_entry f => dhops_stat_file fs f
      | .Dir_ref_entry d => dhops_stat_dir fs d
    if dirLinkCountOff fs st then unsupported nr "E5: link count of the root or a removed directory"
    writeBytes buf (← encodeStat nr st)
    ret 0

def pageUp (n : Nat) : Nat := (n + pageSize - 1) / pageSize * pageSize

/-- `brk`: the heap is mapped page by page from `brkBase` up to the page end of the break
(`mm/mmap.c`, `brk`). Growing fails (the old break is returned) when it would exceed the limit or
overlap another mapping. -/
def brk (nr : Nat) (addr : Nat) : SysM Unit := do
  let w ← world
  if addr < w.brkCur then
    if addr < w.brkBase then ret w.brkCur  -- query (brk(0)) or invalid: the current break
    else unsupported nr "shrinking brk"
  else if addr > w.brkBase + w.cfg.brkLimit then ret w.brkCur
  else
    let oldEnd := pageUp w.brkCur
    let newEnd := pageUp addr
    if newEnd > oldEnd && overlaps w.regions oldEnd newEnd then ret w.brkCur else
    if newEnd > oldEnd then mapFresh oldEnd newEnd ⟨0, 0, true, true, false⟩
    modifyWorld fun w => { w with brkCur := addr }
    ret addr

open LinuxAbi in
/-- Anonymous private `mmap`. Without `MAP_FIXED` the address is the first free range at or above
`mmapNext` (the hint is ignored, as Linux may; the address is not observed). With `MAP_FIXED` the
range replaces whatever was mapped there. -/
def mmap (nr : Nat) (addr len prot flags : Nat) (fd : Int) : SysM Unit := do
  let fixed := flags &&& MAP_FIXED != 0
  unless flags ^^^ (flags &&& MAP_FIXED) = MAP_PRIVATE ||| MAP_ANONYMOUS && fd = -1 do
    unsupported nr s!"mmap other than anonymous private: flags {flags} fd {fd}"
  unless prot ||| (PROT_READ ||| PROT_WRITE ||| PROT_EXEC) = PROT_READ ||| PROT_WRITE ||| PROT_EXEC do
    unsupported nr "mmap prot"
  if len = 0 then retErr nr .EINVAL else
  let n := pageUp len
  let perm : Region := ⟨0, 0, prot &&& PROT_READ != 0, prot &&& PROT_WRITE != 0, prot &&& PROT_EXEC != 0⟩
  if fixed then
    if addr % pageSize != 0 then retErr nr .EINVAL else
    if addr + n > stackTop - stackSize then unsupported nr "MAP_FIXED near the stack or beyond" else
    mapFresh addr (addr + n) perm
    ret addr
  else
    let w ← world
    let rec free (fuel a : Nat) : Nat :=
      match fuel, w.regions.find? (fun r => r.lo < a + n && a < r.hi) with
      | fuel + 1, some r => free fuel (pageUp r.hi)
      | _, _ => a
    let a := free (w.regions.length + 1) w.mmapNext
    if a + n > stackTop - stackSize then unsupported nr "mmap: address space exhausted" else
    mapFresh a (a + n) perm
    modifyWorld fun w => { w with mmapNext := a + n }
    ret a

/-- `munmap` of a page-aligned range: whatever is mapped there is unmapped. -/
def munmap (nr : Nat) (addr len : Nat) : SysM Unit := do
  if addr % pageSize != 0 || len = 0 then retErr nr .EINVAL else
  modifyWorld fun w => { w with regions := carve w.regions addr (addr + pageUp len) }
  ret 0

open LinuxAbi in
/-- `mprotect(addr, len, prot)` (`mm/mprotect.c`, `do_mprotect_pkey`): the pages get exactly the
permissions of `prot`. Only memory the model knows to be mapped as Linux maps it is changed: the
range must lie in the regions and not in the stack region, whose lower part Linux maps only as the
stack grows (elsewhere Linux may fail with `ENOMEM`: unsupported). Adding `PROT_EXEC` is
unsupported, since an inherited memory-deny-write-execute policy or a security module may refuse it
(`EACCES`). `PROT_GROWSDOWN`/`PROT_GROWSUP` are unsupported. As for `mmap`, a write-only page is
write-only in the model (riscv Linux maps it readable too, so the model is the stricter one). -/
def mprotect (nr : Nat) (addr len prot : Nat) : SysM Unit := do
  let grows := prot &&& (PROT_GROWSDOWN ||| PROT_GROWSUP)
  if grows = PROT_GROWSDOWN ||| PROT_GROWSUP then retErr nr .EINVAL else
  if grows != 0 then unsupported nr "mprotect with PROT_GROWSDOWN or PROT_GROWSUP"
  if addr % pageSize != 0 then retErr nr .EINVAL else
  if len = 0 then ret 0 else
  let hi := addr + pageUp len
  if hi ≥ 2 ^ 64 then retErr nr .ENOMEM else
  let rwx := PROT_READ ||| PROT_WRITE ||| PROT_EXEC
  if prot ||| (rwx ||| PROT_SEM) != rwx ||| PROT_SEM then retErr nr .EINVAL else
  let w ← world
  if addr < stackTop && stackTop - stackSize < hi then unsupported nr "mprotect in the stack region"
  unless SysM.inRegions w.regions (fun _ => true) addr (hi - addr) do
    unsupported nr "mprotect of memory the model does not know to be mapped"
  if prot &&& PROT_EXEC != 0 && !SysM.inRegions w.regions (·.x) addr (hi - addr) then
    unsupported nr "mprotect adding PROT_EXEC"
  let perm : Region := ⟨addr, hi, prot &&& PROT_READ != 0, prot &&& PROT_WRITE != 0, prot &&& PROT_EXEC != 0⟩
  modifyWorld fun w => { w with regions := carve w.regions addr hi ++ [perm] }
  ret 0

open LinuxAbi in
/-- `ppoll(fds, nfds, tsp, sigmask, sigsetsize)` (`fs/select.c`). Each entry's `revents` is what
`do_pollfd` computes: 0 for a negative fd, `POLLNVAL` for one that is not open; for a regular file
or a directory (no `poll` operation) the requested events among `DEFAULT_POLLMASK`. The standard
streams are pipes whose state the model does not know, so only `POLLERR`/`POLLHUP` may be asked of
them (other events are unsupported): stdout and stderr have a reader that reads to the end (never
`POLLERR`), stdin may have lost its writer (`POLLHUP`, a menu choice, as the writer may close it at
any time). Supported timeouts: none and zero; a call that would wait (no entry ready and no zero
timeout) is unsupported, and so is a nonzero timeout, whose remaining time Linux writes back. The
signal mask is installed only for the call and no signal is delivered, so it has no effect.
`nfds` up to `INR_OPEN_CUR` (the default `RLIMIT_NOFILE`, below which the limit is assumed not to
be set) is modeled, larger is unsupported. -/
def ppoll (nr : Nat) (fds nfds tsp sigmask size : Nat) : SysM Unit := do
  let mut zero := false
  if tsp ≠ 0 then
    checkAccess (·.r) tsp __kernel_timespec_size
    let sec ← readLE (tsp + __kernel_timespec_tv_sec_off) __kernel_timespec_tv_sec_size
    let nsec ← readLE (tsp + __kernel_timespec_tv_nsec_off) __kernel_timespec_tv_nsec_size
    -- `timespec64_valid`: a negative `tv_sec`, or `tv_nsec` (as unsigned) of a second or more
    if sec ≥ 2 ^ 63 ∨ nsec ≥ 1000000000 then retErr nr .EINVAL; return
    zero := sec = 0 ∧ nsec = 0
  if sigmask ≠ 0 then
    if size ≠ sigset_t_size then retErr nr .EINVAL; return
    checkAccess (·.r) sigmask sigset_t_size
  if tsp ≠ 0 ∧ !zero then unsupported nr "ppoll with a nonzero timeout"
  let nfds := nfds % 2 ^ 32
  if nfds > INR_OPEN_CUR then unsupported nr "ppoll of more than INR_OPEN_CUR descriptors"
  checkAccess (·.r) fds (nfds * pollfd_size)
  let pps := lookup_per_process_state (← os) pid1
  let mut revents : List Nat := []
  for i in [0:nfds] do
    let e := fds + i * pollfd_size
    let fd : Int := (BitVec.ofNat 32 (← readLE (e + pollfd_fd_off) pollfd_fd_size)).toInt
    let events ← readLE (e + pollfd_events_off) pollfd_events_size
    let r ← if fd < 0 then pure 0
      else if (fmap_lookup pps.pps_fd_table (.FD fd.toNat)).isNone then pure POLLNVAL
      else if ← isStream fd.toNat then do
        unless clearBits events (POLLERR ||| POLLHUP ||| POLLNVAL) = 0 do
          unsupported nr "ppoll of a standard stream for data"
        if fd = 0 then pick [0, POLLHUP] nr "stdin hang-up" else pure 0
      else pure (events &&& (POLLIN ||| POLLOUT ||| POLLRDNORM ||| POLLWRNORM))
    revents := revents ++ [r]
  let count := (revents.filter (· ≠ 0)).length
  if count = 0 ∧ !zero then unsupported nr "ppoll would wait"
  for (r, i) in revents.zipIdx do
    writeBytes (fds + i * pollfd_size + pollfd_revents_off) (le pollfd_revents_size r)
  ret count

open LinuxAbi in
/-- `sched_getaffinity(pid, len, mask)` (`kernel/sched/syscalls.c`) of the process itself. Linux
fails with `EINVAL` when `len` is not a multiple of 8 or `8 * len` is below the number of CPU ids,
and otherwise copies `min(len, cpumask_size())` bytes of the mask of active CPUs the thread may run
on. The number of CPU ids, the size of the kernel's mask (a multiple of 8) and the mask depend on
the machine: one choice gives the size `s` (8, 16, … or more than `len`, which is `EINVAL`), one
choice per byte the mask. Every result Linux can give is among them. -/
def schedGetaffinity (nr : Nat) (pid : Int) (len mask : Nat) : SysM Unit := do
  let len := len % 2 ^ 32
  if len % 8 ≠ 0 then retErr nr .EINVAL else
  let s := 8 * ((← choice) / 8 % (len / 8 + 1) + 1)
  if s > len then retErr nr .EINVAL else
  if pid < 0 then retErr nr .ESRCH else
  if pid ≠ 0 && (← world).pid != some pid.toNat then unsupported nr "sched_getaffinity of another process"
  let mut bytes : ByteSeq := []
  for _ in [0:s] do
    bytes := bytes ++ [((← choice) % 256).toUInt8]
  writeBytes mask bytes
  ret s

/-- Every size `sched_getaffinity` may report, and `EINVAL` (a size above `len`), is the size the
model takes for some value of its choice. -/
theorem affinitySize_complete {len r : Nat} (h8 : r % 8 = 0) (hpos : 0 < r) (hle : r ≤ len + 8) :
    8 * ((r - 1) / 8 % (len / 8 + 1) + 1) = r := by
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Sys

/-- The process id, which is also the id of its only thread: chosen once (at the first query) among
the positive `pid_t` values, since Linux allocates it at run time. -/
def tid : SysM Nat := do
  match (← world).pid with
  | some p => return p
  | none =>
    let p := 1 + (← choice) % (2 ^ 31 - 1)
    modifyWorld fun w => { w with pid := some p }
    return p

open Sys LinuxAbi in
/-- The handler of each modeled system call, by number. -/
def handlers (nr : Nat) : List (Nat × SysM Unit) := [
  (SYS_openat, do -- openat(dirfd, path, flags, mode)
    let some path ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    let flags0 := (← argNat 2) % 2 ^ 32
    let flags := flags0 ^^^ (flags0 &&& O_LARGEFILE)
    unless flags ||| openFlagsModeled = openFlagsModeled do unsupported nr s!"open flags {flags}"
    if flags &&& O_ACCMODE = O_ACCMODE then unsupported nr "access mode 3"
    if flags &&& O_CREAT != 0 && flags &&& O_DIRECTORY != 0 then unsupported nr "E2: O_CREAT with O_DIRECTORY"
    let modeArg ← argNat 3
    let mode := if flags &&& O_CREAT ≠ 0 then some (file_perm.File_perm (modeArg % 0o10000).toUInt32) else none
    retEv nr (← fsCmd nr (.OS_OPEN (cs path) flags.toUInt32 mode) [path])
),
  (SYS_close, do -- close(fd)
    let fd ← argFd 0
    if fd ≥ 0 then
      if let some dh := (← world).dirs.lookup fd.toNat then
        let _ ← sibyl nr (.OS_CLOSEDIR dh)
        modifyWorld fun w => { w with dirs := w.dirs.filter (·.1 != fd.toNat) }
    retEv nr (← sibyl nr (.OS_CLOSE (.FD fd.toNat)))
),
  (SYS_read, do
    read nr (← argFd 0) (← argNat 1) (← argNat 2)
),
  (SYS_write, do
    write nr (← argFd 0) (← readBytes (← argNat 1) (← argNat 2))
),
  (SYS_readv, do -- readv(fd, iov, iovcnt): one read of the total, scattered
    let fd ← argFd 0
    let iov ← iovecs nr (← argNat 1) (← argNat 2)
    if fd ≥ 0 && (← isStream fd.toNat) then unsupported nr "readv on a standard stream"
    for (b, l) in iov do checkAccess (·.w) b l
    match ← sibyl nr (.OS_EXTENDED_CMD (.OS_DET_READ (.FD fd.toNat) (iov.foldl (· + ·.2) 0))) with
    | .Value (.RV_bytes bs) =>
      let mut rest := bs
      for (b, l) in iov do
        writeBytes b (rest.take l)
        rest := rest.drop l
      ret bs.length
    | ev => retEv nr ev
),
  (SYS_writev, do -- writev(fd, iov, iovcnt): one write of the concatenation
    let fd ← argFd 0
    let iov ← iovecs nr (← argNat 1) (← argNat 2)
    let mut bs := []
    for (b, l) in iov do bs := bs ++ (← readBytes b l)
    write nr fd bs
),
  (SYS_pread64, do -- pread64(fd, buf, count, offset)
    let fd ← argFd 0
    if fd ≥ 0 && (← isStream fd.toNat) then unsupported nr "pread64 on a standard stream"
    match ← sibyl nr (.OS_EXTENDED_CMD (.OS_DET_PREAD (.FD fd.toNat) (← argNat 2) (← argInt 3))) with
    | .Value (.RV_bytes bs) => writeBytes (← argNat 1) bs; ret bs.length
    | ev => retEv nr ev
),
  (SYS_pwrite64, do -- pwrite64(fd, buf, count, offset)
    let fd ← argFd 0
    if fd ≥ 0 && (← isStream fd.toNat) then unsupported nr "pwrite64 on a standard stream"
    let bs ← readBytes (← argNat 1) (← argNat 2)
    retEv nr (← sibyl nr (.OS_EXTENDED_CMD (.OS_DET_PWRITE (.FD fd.toNat) bs bs.length (← argInt 3))))
),
  (SYS_lseek, do -- lseek(fd, offset, whence)
    let fd ← argFd 0
    if fd ≥ 0 && (← isStream fd.toNat) then unsupported nr "lseek on a standard stream"
    if fd ≥ 0 && ((← world).dirs.lookup fd.toNat).isSome then unsupported nr "lseek on a directory being read"
    if fd ≥ 0 && (← argNat 2) % 2 ^ 32 = SEEK_END then
      if let some (_, fid_st) := lookup_fid_of_fd (← os) pid1 (.FD fd.toNat) then
        if let .Dir_ref_entry _ := fid_st.fids_entry then unsupported nr "E4: SEEK_END on a directory"
    retEv nr (← sibyl nr (.OS_LSEEK (.FD fd.toNat) (← argInt 1) ((← arg 2).setWidth 32).toInt))
),
  (SYS_getdents64, do
    getdents64 nr (← argFd 0) (← argNat 1) (← argNat 2)
),
  (SYS_mkdirat, do -- mkdirat(dirfd, path, mode)
    let some path ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    retEv nr (← fsCmd nr (.OS_MKDIR (cs path) (.File_perm ((← argNat 2) % 0o10000).toUInt32)) [path])
),
  (SYS_unlinkat, do -- unlinkat(dirfd, path, flags)
    let some path ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    let flags ← argNat 2
    if flags = 0 then retEv nr (← fsCmd nr (.OS_UNLINK (cs path)) [path])
    else if flags = AT_REMOVEDIR then retEv nr (← fsCmd nr (.OS_RMDIR (cs path)) [path] (rmdirOrRename := true))
    else unsupported nr "unlinkat flags"
),
  (SYS_renameat2, do -- renameat2(olddirfd, oldpath, newdirfd, newpath, flags)
    let some src ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    let some dst ← atPath nr 2 3 | retErr nr .ENAMETOOLONG
    unless (← argNat 4) = 0 do unsupported nr "renameat2 flags"
    retEv nr (← fsCmd nr (.OS_RENAME (cs src) (cs dst)) [src, dst] (rmdirOrRename := true))
),
  (SYS_linkat, do -- linkat(olddirfd, oldpath, newdirfd, newpath, flags)
    let some src ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    let some dst ← atPath nr 2 3 | retErr nr .ENAMETOOLONG
    unless (← argNat 4) = 0 do unsupported nr "linkat flags"
    retEv nr (← fsCmd nr (.OS_LINK (cs src) (cs dst)) [src, dst])
),
  (SYS_symlinkat, do -- symlinkat(target, newdirfd, linkpath)
    let some tgt ← readCString (← argNat 0) | retErr nr .ENAMETOOLONG
    let some path ← atPath nr 1 2 | retErr nr .ENAMETOOLONG
    if longName tgt then unsupported nr "E7: a name longer than NAME_MAX"
    retEv nr (← fsCmd nr (.OS_SYMLINK (cs tgt) (cs path)) [path])
),
  (SYS_readlinkat, do -- readlinkat(dirfd, path, buf, bufsiz)
    let some path ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    let bufsiz := ((← arg 3).setWidth 32).toInt
    if bufsiz ≤ 0 then retErr nr .EINVAL else
    match ← fsCmd nr (.OS_READLINK (cs path)) [path] with
    | .Value (.RV_bytes bs) =>
      let bs := bs.take bufsiz.toNat
      writeBytes (← argNat 2) bs; ret bs.length
    | ev => retEv nr ev
),
  (SYS_newfstatat, do -- newfstatat(dirfd, path, statbuf, flags)
    let some path ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    let flags ← argNat 3
    let cmd ← if flags = 0 then pure (ty_os_command.OS_STAT (cs path))
      else if flags = AT_SYMLINK_NOFOLLOW then pure (.OS_LSTAT (cs path))
      else unsupported nr "newfstatat flags"
    match ← fsCmd nr cmd [path] with
    | .Value (.RV_stats st) =>
      if dirLinkCountOff (← os).oss_fs_state st then
        unsupported nr "E5: link count of the root or a removed directory"
      if flags = AT_SYMLINK_NOFOLLOW && st.st_kind == .S_IFLNK then unsupported nr "E6: owner of a symbolic link"
      writeBytes (← argNat 2) (← encodeStat nr st); ret 0
    | ev => retEv nr ev
),
  (SYS_fstat, do
    fstat nr (← argFd 0) (← argNat 1)
),
  (SYS_truncate, do -- truncate(path, length)
    let some path ← readCString (← argNat 0) | retErr nr .ENAMETOOLONG
    retEv nr (← fsCmd nr (.OS_TRUNCATE (cs path) (← argInt 1)) [path])
),
  (SYS_chdir, do -- chdir(path)
    let some path ← readCString (← argNat 0) | retErr nr .ENAMETOOLONG
    retEv nr (← fsCmd nr (.OS_CHDIR (cs path)) [path])
),
  (SYS_fchmodat, do -- fchmodat(dirfd, path, mode)
    let some path ← atPath nr 0 1 | retErr nr .ENAMETOOLONG
    retEv nr (← fsCmd nr (.OS_CHMOD (cs path) (.File_perm ((← argNat 2) % 0o10000).toUInt32)) [path])
),
  (SYS_umask, do -- umask(mask)
    retEv nr (← sibyl nr (.OS_UMASK (.File_perm ((← argNat 0) % 0o1000).toUInt32)))
),
  (SYS_ioctl, do -- ioctl(fd, request, ...): only TIOCGWINSZ, the terminal query (as in isatty)
    -- nothing is a terminal: the standard streams are pipes, the rest files and directories
    let fd ← argFd 0
    let req := (← argNat 1) % 2 ^ 32
    unless req = TIOCGWINSZ do unsupported nr s!"ioctl request {req}"
    let pps := lookup_per_process_state (← os) pid1
    if fd ≥ 0 && (fmap_lookup pps.pps_fd_table (.FD fd.toNat)).isSome then retErr nr .ENOTTY
    else retErr nr .EBADF
),
  (SYS_brk, do
    brk nr (← argNat 0)
),
  (SYS_mmap, do -- MAP_STACK only marks the mapping as not to be backed by huge pages
    let flags := (← argNat 3) % 2 ^ 32
    mmap nr (← argNat 0) (← argNat 1) ((← argNat 2) % 2 ^ 32) (flags ^^^ (flags &&& MAP_STACK)) (← argFd 4)
),
  (SYS_munmap, do
    munmap nr (← argNat 0) (← argNat 1)
),
  (SYS_fcntl, do -- fcntl(fd, cmd, arg) (fs/fcntl.c): F_GETFD, F_SETFD, F_GETFL, F_SETFL
    let fd ← argFd 0
    let cmd := (← argNat 1) % 2 ^ 32
    let arg := (← argNat 2) % 2 ^ 32
    let o ← os
    let pps := lookup_per_process_state o pid1
    let some fds := (if fd ≥ 0 then fmap_lookup pps.pps_fd_table (.FD fd.toNat) else none)
      | retErr nr .EBADF
    let setFd (fds' : fd_state) : SysM Unit := do
      let pps' := { pps with pps_fd_table := fmap_update pps.pps_fd_table (.FD fd.toNat, fds') }
      setOs { o with oss_pid_table := fmap_update o.oss_pid_table (pid1, pps') }
    if cmd = F_GETFD then ret (if fds.fds_FD_CLOEXEC then FD_CLOEXEC else 0)
    else if cmd = F_SETFD then setFd { fds with fds_FD_CLOEXEC := arg &&& FD_CLOEXEC != 0 }; ret 0
    else if cmd = F_GETFL || cmd = F_SETFL then
      if ← isStream fd.toNat then unsupported nr "file status flags of a standard stream"
      let some fid := fmap_lookup o.oss_fid_table fds.fds_fid | unsupported nr "fd without open file"
      if cmd = F_GETFL then
        -- f_flags: the open flags with O_LARGEFILE (forced on 64-bit by openat), without O_CLOEXEC
        -- (build_open_flags) and O_CREAT | O_EXCL | O_NOCTTY | O_TRUNC (do_dentry_open)
        let fl := (linux_arch_int_of_open_flags fid.fids_oflags).toNat ||| O_LARGEFILE
        let dropped := O_CLOEXEC ||| O_CREAT ||| O_EXCL ||| O_NOCTTY ||| O_TRUNC
        ret (fl ^^^ (fl &&& dropped))
      else
        -- setfl: only SETFL_MASK = O_APPEND | O_NONBLOCK | O_NDELAY | O_DIRECT | O_NOATIME changes
        -- (O_NDELAY = O_NONBLOCK here); O_DIRECT and O_NOATIME are not modeled, nor is FASYNC
        if arg &&& (O_DIRECT ||| O_NOATIME ||| FASYNC) != 0 then unsupported nr "F_SETFL with O_DIRECT, O_NOATIME or FASYNC"
        let set (f : open_flag) (on : Bool) (fl : Finset open_flag) :=
          let fl := finset_filter (· != f) fl
          if on then finset_insert f fl else fl
        let fl := fid.fids_oflags |> set .O_APPEND (arg &&& O_APPEND != 0)
          |> set .O_NONBLOCK (arg &&& (O_NONBLOCK ||| O_NDELAY) != 0)
        let fid' := { fid with fids_oflags := fl }
        setOs { o with oss_fid_table := fmap_update o.oss_fid_table (fds.fds_fid, fid') }
        ret 0
    else unsupported nr s!"fcntl command {cmd}"),
  (SYS_set_tid_address, do -- set_tid_address(tidptr): the thread id
    -- (the pointer is used when the thread exits, after which nothing more is observed)
    ret (← tid)),
  (SYS_gettid, do ret (← tid)),
  (SYS_getpid, do ret (← tid)),
  (SYS_exit, do finish (.exit ((← argNat 0) % 256).toUInt8) "exit"),
  (SYS_exit_group, do finish (.exit ((← argNat 0) % 256).toUInt8) "exit_group"),
  (SYS_mprotect, do
    mprotect nr (← argNat 0) (← argNat 1) (← argNat 2)),
  (SYS_ppoll, do
    ppoll nr (← argNat 0) (← argNat 1) (← argNat 2) (← argNat 3) (← argNat 4)),
  (SYS_rt_sigaction, do
    rtSigaction nr (← argI32 0) (← argNat 1) (← argNat 2) (← argNat 3)),
  (SYS_rt_sigprocmask, do
    rtSigprocmask nr (← argI32 0) (← argNat 1) (← argNat 2) (← argNat 3)),
  (SYS_sigaltstack, do
    sigaltstack nr (← argNat 0) (← argNat 1)),
  (SYS_sched_getaffinity, do
    schedGetaffinity nr (← argI32 0) (← argNat 1) (← argNat 2))]

/-- Execute the `ecall` at `pc`. -/
def doSyscall : SysM Unit := do
  let nr := (← get).m.getX 17 |>.toNat
  match (handlers nr).lookup nr with
  | some h => h
  | none => unsupported nr "system call not modeled"

end RV64.User.Env
