import RISCV.User.Env.Basic
import RISCV.User.Env.LinuxAbi
import Std.Data.TreeMap

/-!
# The Linux RISC-V system-call ABI

Everything between the machine state at an `ecall` and a SibylFS command: reading arguments from
registers and guest memory (checked against the mapped regions), errno numbers, the binary layouts
of `struct stat` and `linux_dirent64`, and running one SibylFS command with the choice stream.

**Sources.** Every number (system-call numbers, flags, errno values, sizes and field offsets) is a
name from `LinuxAbi.lean`, which is generated from the pinned Linux 6.12.117 headers by compiling a
probe (`scripts/abi/`). What the headers do not contain is taken from the pinned man pages
(man-pages 6.9.1) and kernel source (v6.12.117):

* the calling convention: number in `a7`, arguments in `a0`–`a5`, `ecall`, result in `a0`
  (`syscall(2)`, the riscv rows of its two tables);
* errors are returned as the negated errno value (`intro(2)`, RETURN VALUE);
* `getdents64` records: `reclen = ALIGN(offsetof(struct linux_dirent64, d_name) + namlen + 1,
  sizeof(u64))`; `EINVAL` if the first record does not fit; the bytes written per record are its
  fields and the NUL-terminated name, the padding is left untouched (`fs/readdir.c`, `filldir64`
  and `getdents64`).

This layer is not part of the SibylFS translation.
-/

namespace RV64.User.Env

open Sibyl
open LinuxAbi (PATH_MAX)

/-- Guest memory: the initial contents `base` (nonzero only within `baseRanges`), under the bytes
written since (`ov`). The machine state's memory is always `Mem.read` of it: writes are recorded
here instead of being stacked as closures on the state's memory function, so that reading stays
fast however long the program runs. -/
structure Mem where
  base : BitVec 64 → BitVec 8
  baseRanges : List (Nat × Nat)
  ov : Std.TreeMap Nat UInt8 := {}

namespace Mem

def read (M : Mem) (a : BitVec 64) : BitVec 8 :=
  match M.ov.get? a.toNat with
  | some b => b.toBitVec
  | none => M.base a

def write (M : Mem) (a : Nat) (b : UInt8) : Mem := { M with ov := M.ov.insert (a % 2 ^ 64) b }

/-- `[lo, hi)` reads as zero (memory that is newly mapped). -/
def zero (M : Mem) (lo hi : Nat) : Mem :=
  let ov := M.ov.filter fun a _ => !(lo ≤ a && a < hi)
  M.baseRanges.foldl (fun (M : Mem) (l, h) =>
    (List.range (Nat.min h hi - Nat.max l lo)).foldl (fun M i => M.write (Nat.max l lo + i) 0) M)
    { M with ov }

end Mem

/-- State of a system call in progress: machine state, world, position in the choice stream, and
the memory (`m.mem = mem.read`). -/
structure Sys where
  m : State
  w : World
  pos : Nat
  mem : Mem

/-- A run that ends inside a system call carries its `Finish` and a reason (for debugging only;
the reason is not observed). -/
abbrev SysM := ReaderT Choices (ExceptT (Finish × String) (StateM Sys))

namespace SysM

def finish (f : Finish) (why : String) : SysM α := throw (f, why)
def unsupported (nr : Nat) (why : String) : SysM α := finish (.unsupported nr) why

/-- the next value of the choice stream -/
def choice : SysM Nat := do
  let c ← read
  let s ← get
  set { s with pos := s.pos + 1 }
  return c.next s.pos

/-- pick one element of a nonempty menu with the choice stream -/
def pick (l : List α) (nr : Nat) (what : String) : SysM α := do
  match l with
  | [] => unsupported nr s!"{what}: empty menu"
  | x :: xs =>
    let pos := (← get).pos
    let i ← choice
    if xs ≠ [] then
      modify fun s => { s with w := { s.w with picks := (pos, xs.length + 1, s.w.out.length, s.w.err.length) :: s.w.picks } }
    return ((x :: xs)[i % (xs.length + 1)]?).getD x

def world : SysM World := return (← get).w
def setWorld (w : World) : SysM Unit := modify fun s => { s with w }
def modifyWorld (f : World → World) : SysM Unit := modify fun s => { s with w := f s.w }

/-! ## Registers and memory -/

def arg (i : Nat) : SysM (BitVec 64) := return (← get).m.getX (BitVec.ofNat 5 (10 + i))

/-- Every byte of `[a, a + n)` lies in a region allowing the access (the bytes may span adjacent
regions). -/
def inRegions (rs : List Region) (perm : Region → Bool) (a n : Nat) : Bool :=
  n = 0 || (a + n ≤ 2 ^ 64 && go (rs.length + 1) a)
where
  /-- `[p, a + n)` is covered; each region is used at most once -/
  go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, p =>
      p ≥ a + n ||
        match rs.find? (fun r => perm r && r.lo ≤ p && p < r.hi) with
        | some r => go fuel r.hi
        | none => false

/-- `rs` without `[lo, hi)`: regions are cut where they overlap it. -/
def carve (rs : List Region) (lo hi : Nat) : List Region :=
  rs.flatMap fun r =>
    if r.hi ≤ lo || hi ≤ r.lo then [r]
    else (if r.lo < lo then [{ r with hi := lo }] else []) ++
         (if hi < r.hi then [{ r with lo := hi }] else [])

def overlaps (rs : List Region) (lo hi : Nat) : Bool := rs.any fun r => r.lo < hi && lo < r.hi

def checkAccess (perm : Region → Bool) (a n : Nat) : SysM Unit := do
  unless inRegions (← world).regions perm a n do
    finish .wildAccess s!"buffer [{a}, {a + n}) not mapped with the needed permission"

def readBytes (a n : Nat) : SysM ByteSeq := do
  checkAccess (·.r) a n
  let M := (← get).mem
  return (List.range n).map fun i => (M.read (BitVec.ofNat 64 (a + i))).toNat.toUInt8

def setMem (M : Mem) : SysM Unit := modify fun s => { s with mem := M, m := { s.m with mem := M.read } }

def writeBytes (a : Nat) (bs : ByteSeq) : SysM Unit := do
  checkAccess (·.w) a bs.length
  setMem ((bs.zipIdx).foldl (fun M (b, i) => M.write (a + i) b) (← get).mem)

def readU64 (a : Nat) : SysM Nat := do
  let bs ← readBytes a 8
  return bs.foldr (fun b acc => acc * 256 + b.toNat) 0

/-- little-endian encoding of `v` in `n` bytes (two's complement for negative values) -/
def le (n : Nat) (v : Int) : ByteSeq :=
  let u := (v % (2 ^ (8 * n) : Int)).toNat
  (List.range n).map fun i => ((u >>> (8 * i)) % 256).toUInt8

/-- A NUL-terminated string argument (a path), or `none` if its first `PATH_MAX` bytes contain no
NUL: Linux then fails with `ENAMETOOLONG` (`fs/namei.c`, `getname_flags`), before any other check
of the call. -/
def readCString (a : Nat) : SysM (Option ByteSeq) := do
  let rec go (fuel i : Nat) (acc : ByteSeq) : SysM (Option ByteSeq) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let b ← readBytes (a + i) 1
      if b = [0] then return some acc.reverse else go fuel (i + 1) (b ++ acc)
  go PATH_MAX 0 []

/-- Finish the call: `a0 := v`, continue after the `ecall`. -/
def ret (v : Int) : SysM Unit :=
  modify fun s => { s with m := { s.m.setX 10 (BitVec.ofInt 64 v) with pc := s.m.pc + 4 } }

end SysM

/-! ## errno -/

/-- Linux errno values of SibylFS's errors. -/
def errnoOf : error → Option Nat
  | .EPERM => some LinuxAbi.EPERM
  | .ENOENT => some LinuxAbi.ENOENT
  | .ESRCH => some LinuxAbi.ESRCH
  | .EINTR => some LinuxAbi.EINTR
  | .EIO => some LinuxAbi.EIO
  | .ENXIO => some LinuxAbi.ENXIO
  | .E2BIG => some LinuxAbi.E2BIG
  | .ENOEXEC => some LinuxAbi.ENOEXEC
  | .EBADF => some LinuxAbi.EBADF
  | .ECHILD => some LinuxAbi.ECHILD
  | .EAGAIN => some LinuxAbi.EAGAIN
  | .EWOULDBLOCK => some LinuxAbi.EWOULDBLOCK
  | .ENOMEM => some LinuxAbi.ENOMEM
  | .EACCES => some LinuxAbi.EACCES
  | .EFAULT => some LinuxAbi.EFAULT
  | .EBUSY => some LinuxAbi.EBUSY
  | .EEXIST => some LinuxAbi.EEXIST
  | .EXDEV => some LinuxAbi.EXDEV
  | .ENODEV => some LinuxAbi.ENODEV
  | .ENOTDIR => some LinuxAbi.ENOTDIR
  | .EISDIR => some LinuxAbi.EISDIR
  | .EINVAL => some LinuxAbi.EINVAL
  | .ENFILE => some LinuxAbi.ENFILE
  | .EMFILE => some LinuxAbi.EMFILE
  | .ENOTTY => some LinuxAbi.ENOTTY
  | .EFBIG => some LinuxAbi.EFBIG
  | .ENOSPC => some LinuxAbi.ENOSPC
  | .ESPIPE => some LinuxAbi.ESPIPE
  | .EROFS => some LinuxAbi.EROFS
  | .EMLINK => some LinuxAbi.EMLINK
  | .EPIPE => some LinuxAbi.EPIPE
  | .EDOM => some LinuxAbi.EDOM
  | .ERANGE => some LinuxAbi.ERANGE
  | .EDEADLK => some LinuxAbi.EDEADLK
  | .ENAMETOOLONG => some LinuxAbi.ENAMETOOLONG
  | .ENOLCK => some LinuxAbi.ENOLCK
  | .ENOSYS => some LinuxAbi.ENOSYS
  | .ENOTEMPTY => some LinuxAbi.ENOTEMPTY
  | .ELOOP => some LinuxAbi.ELOOP
  | .EOVERFLOW => some LinuxAbi.EOVERFLOW
  | .ENOTSOCK => some LinuxAbi.ENOTSOCK
  | .EDESTADDRREQ => some LinuxAbi.EDESTADDRREQ
  | .EMSGSIZE => some LinuxAbi.EMSGSIZE
  | .EPROTOTYPE => some LinuxAbi.EPROTOTYPE
  | .ENOPROTOOPT => some LinuxAbi.ENOPROTOOPT
  | .EPROTONOSUPPORT => some LinuxAbi.EPROTONOSUPPORT
  | .ESOCKTNOSUPPORT => some LinuxAbi.ESOCKTNOSUPPORT
  | .EOPNOTSUPP => some LinuxAbi.EOPNOTSUPP
  | .EPFNOSUPPORT => some LinuxAbi.EPFNOSUPPORT
  | .EAFNOSUPPORT => some LinuxAbi.EAFNOSUPPORT
  | .EADDRINUSE => some LinuxAbi.EADDRINUSE
  | .EADDRNOTAVAIL => some LinuxAbi.EADDRNOTAVAIL
  | .ENETDOWN => some LinuxAbi.ENETDOWN
  | .ENETUNREACH => some LinuxAbi.ENETUNREACH
  | .ENETRESET => some LinuxAbi.ENETRESET
  | .ECONNABORTED => some LinuxAbi.ECONNABORTED
  | .ECONNRESET => some LinuxAbi.ECONNRESET
  | .ENOBUFS => some LinuxAbi.ENOBUFS
  | .EISCONN => some LinuxAbi.EISCONN
  | .ENOTCONN => some LinuxAbi.ENOTCONN
  | .ESHUTDOWN => some LinuxAbi.ESHUTDOWN
  | .ETOOMANYREFS => some LinuxAbi.ETOOMANYREFS
  | .ETIMEDOUT => some LinuxAbi.ETIMEDOUT
  | .ECONNREFUSED => some LinuxAbi.ECONNREFUSED
  | .EHOSTDOWN => some LinuxAbi.EHOSTDOWN
  | .EHOSTUNREACH => some LinuxAbi.EHOSTUNREACH
  | .EALREADY => some LinuxAbi.EALREADY
  | .EINPROGRESS => some LinuxAbi.EINPROGRESS
  | .EUNKNOWNERR _ => none

/-! ## Constants -/

/-- `open` flags the model handles: the access mode, `O_CREAT`, `O_EXCL`, `O_NOCTTY`, `O_TRUNC`,
`O_APPEND`, `O_NONBLOCK`, `O_DIRECTORY`, `O_NOFOLLOW`, `O_CLOEXEC`. SibylFS's Linux flag table
gives each of them its header value (`LinuxAbiCheck.lean`). `O_LARGEFILE` is implied on 64-bit Linux and
dropped. Any other bit (`O_SYNC`, `O_PATH`, `O_TMPFILE`, `O_NOATIME`, …) is unsupported, because
SibylFS would silently ignore it. -/
def openFlagsModeled : Nat :=
  open LinuxAbi in
  O_ACCMODE ||| O_CREAT ||| O_EXCL ||| O_NOCTTY ||| O_TRUNC ||| O_APPEND ||| O_NONBLOCK |||
    O_DIRECTORY ||| O_NOFOLLOW ||| O_CLOEXEC

def pid1 : ty_pid := .Pid 1

/-! ## Running one SibylFS command -/

/-- All outcomes SibylFS allows for `cmd` issued by process 1: the call, the internal step, and
the return with each allowed result. `none` marks a special outcome (the specification gives up:
implementation-defined, unspecified, …). -/
def sibylOutcomes (s : dh_os_state) (cmd : ty_os_command) :
    List (Option (error_or_value ret_value × dh_os_state)) :=
  let blocked := (dh_trans s (.OS_CALL pid1 cmd)).filterMap fun
    | .OS_normal s => some s | _ => none
  blocked.flatMap fun s1 =>
    (dh_trans s1 .OS_TAU).flatMap fun
      | .OS_special .. => [none]
      | .OS_normal s2 =>
        (dh_allowed_results_for_pid pid1 s2).flatMap fun ev =>
          (dh_trans s2 (.OS_RETURN pid1 ev)).filterMap fun
            | .OS_normal s3 => some (some (ev, s3))
            | _ => none

namespace SysM

/-- Run `cmd` on the model, picking one allowed outcome with the choice stream. A special outcome
ends the run as unsupported. The world's file-system state is updated. -/
def sibyl (nr : Nat) (cmd : ty_os_command) : SysM (error_or_value ret_value) := do
  match ← pick (sibylOutcomes (← world).os cmd) nr "SibylFS" with
  | none => unsupported nr "SibylFS special outcome"
  | some (ev, os) => modifyWorld fun w => { w with os }; return ev

/-- Return an error as `-errno`. -/
def retErr (nr : Nat) (e : error) : SysM Unit := do
  match errnoOf e with
  | some n => ret (-(n : Int))
  | none => unsupported nr s!"unknown error {repr e}"

end SysM

/-! ## `struct stat` and `linux_dirent64` -/

open LinuxAbi in
def modeOfKind : file_kind → Nat
  | .S_IFREG => S_IFREG | .S_IFDIR => S_IFDIR | .S_IFLNK => S_IFLNK | .S_IFIFO => S_IFIFO
  | .S_IFCHR => S_IFCHR | .S_IFBLK => S_IFBLK | .S_IFSOCK => S_IFSOCK

open LinuxAbi in
/-- `d_type` of `linux_dirent64` -/
def dtypeOfKind : file_kind → Nat
  | .S_IFREG => DT_REG | .S_IFDIR => DT_DIR | .S_IFLNK => DT_LNK | .S_IFIFO => DT_FIFO
  | .S_IFCHR => DT_CHR | .S_IFBLK => DT_BLK | .S_IFSOCK => DT_SOCK

/-- `buf` with the `size`-byte little-endian encoding of `v` at offset `off` -/
def SysM.put (buf : ByteSeq) (off size : Nat) (v : Int) : ByteSeq :=
  buf.take off ++ SysM.le size v ++ buf.drop (off + size)

namespace SysM

def mapUid (nr : Nat) : uid → SysM Nat
  | .User_id 0 => return 0
  | .User_id 1 => return (← world).cfg.uid
  | .User_id n => unsupported nr s!"uid {n}"

def mapGid (nr : Nat) : gid → SysM Nat
  | .Group_id 0 => return 0
  | .Group_id 1 => return (← world).cfg.gid
  | .Group_id n => unsupported nr s!"gid {n}"

open LinuxAbi in
/-- Encode SibylFS stats as `struct stat` (padding zero, as the kernel's `cp_new_stat`). Fields
SibylFS does not determine are value choices: `st_dev`, `st_ino`, `st_blksize`, `st_blocks`, the
timestamps, and the size of a directory. -/
def encodeStat (nr : Nat) (st : ty_stats) : SysM ByteSeq := do
  let dev ← choice
  let ino ← choice
  let size : Int ← if st.st_kind = .S_IFDIR then (Int.ofNat <$> choice) else pure st.st_size
  let blksize ← choice
  let blocks ← choice
  let mut times : List Nat := []
  for _ in [0:3] do
    let sec ← choice
    let nsec ← choice
    times := times ++ [sec, nsec % 1000000000]
  let mode := modeOfKind st.st_kind ||| ((dest_file_perm st.st_perm).toNat &&& 0o7777)
  let fixed : List (Nat × Nat × Int) := [
    (stat_st_dev_off, stat_st_dev_size, dev),
    (stat_st_ino_off, stat_st_ino_size, ino),
    (stat_st_mode_off, stat_st_mode_size, mode),
    (stat_st_nlink_off, stat_st_nlink_size, st.st_nlink),
    (stat_st_uid_off, stat_st_uid_size, ← mapUid nr st.st_uid),
    (stat_st_gid_off, stat_st_gid_size, ← mapGid nr st.st_gid),
    (stat_st_rdev_off, stat_st_rdev_size, 0),
    (stat_st_size_off, stat_st_size_size, size),
    (stat_st_blksize_off, stat_st_blksize_size, blksize % 2 ^ 31),
    (stat_st_blocks_off, stat_st_blocks_size, blocks % 2 ^ 63)]
  let timeFields : List (Nat × Nat × Int) :=
    (List.zip [stat_st_atime_off, stat_st_atime_nsec_off, stat_st_mtime_off, stat_st_mtime_nsec_off,
               stat_st_ctime_off, stat_st_ctime_nsec_off]
              [stat_st_atime_size, stat_st_atime_nsec_size, stat_st_mtime_size,
               stat_st_mtime_nsec_size, stat_st_ctime_size, stat_st_ctime_nsec_size]
      |>.zip times |>.map fun ((o, n), t) => (o, n, ((t % 2 ^ 63 : Nat) : Int)))
  return (fixed ++ timeFields).foldl (fun buf (o, n, v) => put buf o n v) (List.replicate stat_size 0)

end SysM

open LinuxAbi in
/-- `d_reclen` of the record for name `nm` (`fs/readdir.c`, `filldir64`) -/
def direntLen (nm : ByteSeq) : Nat :=
  (linux_dirent64_d_name_off + nm.length + 1 + dirent_align - 1) / dirent_align * dirent_align

open LinuxAbi in
/-- The bytes `filldir64` writes for one record: the fields, the name and its NUL. The padding up
to `d_reclen` is not written. -/
def encodeDirent (ino off : Nat) (dtype : Nat) (nm : ByteSeq) : ByteSeq :=
  let hdr := [(linux_dirent64_d_ino_off, linux_dirent64_d_ino_size, (ino : Int)),
              (linux_dirent64_d_off_off, linux_dirent64_d_off_size, off),
              (linux_dirent64_d_reclen_off, linux_dirent64_d_reclen_size, direntLen nm),
              (linux_dirent64_d_type_off, linux_dirent64_d_type_size, dtype)]
  hdr.foldl (fun buf (o, n, v) => SysM.put buf o n v) (List.replicate linux_dirent64_d_name_off 0)
    ++ nm ++ [0]

end RV64.User.Env
