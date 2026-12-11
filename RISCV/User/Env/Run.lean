import RISCV.User.Env.Syscall

/-!
# Running a program in its environment

`runIO` executes machine code, answering every `ecall` with `doSyscall`, until the program exits,
is killed by a signal, leaves the modeled scope, or the fuel runs out. `Observe` projects a
finished run onto what an observer can see (`Observation`), and `Obligation B B'` states that `B'`
is a correct replacement for `B`: on every input where `B` always terminates, `B'` always
terminates too, and everything `B'` can be seen to do, `B` can be seen to do.

Memory is checked against the mapped regions (`World.regions`) everywhere: system-call buffers in
the ABI layer, and instruction fetch and every load, store and atomic here, before the instruction
executes (`wild`). An access outside every region, or without the needed permission, ends the run
with `wildAccess`: Linux would fault or not depending on an address-space layout that is not
modeled, so the outcome is observed but not interpreted.

Programs come as `Image`s: from an ELF executable (`Elf.lean`) or placed by hand (tests).
-/

namespace RV64.User.Env

open Sibyl

inductive RunResult
  /-- finished; `why` explains an `unsupported` or `wildAccess` ending (not observed) -/
  | done (w : World) (f : Finish) (why : String)
  | timeout

/-- CSRs whose value comes from outside the program (`cycle`, `time`, `instret`). -/
def externalCsr (csr : BitVec 12) : Bool := csr.toNat ∈ [0xC00, 0xC01, 0xC02]

/-- `unsupported` code for reading CSR `csr` (system-call numbers stay below `0x10000`). -/
def csrCode (csr : BitVec 12) : Nat := 0x10000 + csr.toNat

/-! ## The region guard -/

/-- A memory access: address, size in bytes, the permission it needs, and whether it may write. -/
structure Access where
  addr : Nat
  size : Nat
  perm : Region → Bool
  write : Bool := false

def ldSize : LdOp → Nat
  | .lb | .lbu => 1 | .lh | .lhu => 2 | .lw | .lwu => 4 | .ld => 8

def stSize : StOp → Nat
  | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8

def widthSize : Width → Nat
  | .w => 4 | .d => 8

/-- The data accesses `i` makes in state `s` (the address computations of `exec`). A store
conditional and an AMO need write permission whether or not they write, as hardware may fault on
either. -/
def dataAccesses (s : State) : Instr → List Access
  | .load op _ rs1 imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, ldSize op, (·.r), false⟩]
  | .store op rs1 _ imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, stSize op, (·.w), true⟩]
  | .fload wd _ rs1 imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, widthSize wd, (·.r), false⟩]
  | .fstore wd rs1 _ imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, widthSize wd, (·.w), true⟩]
  | .lr wd _ rs1 => [⟨(s.getX rs1).toNat, widthSize wd, (·.r), false⟩]
  | .sc wd _ rs1 _ => [⟨(s.getX rs1).toNat, widthSize wd, (·.w), true⟩]
  | .amo _ wd _ rs1 _ => [⟨(s.getX rs1).toNat, widthSize wd, fun r => r.r && r.w, true⟩]
  | _ => []

/-- Why the next instruction would access memory outside the regions, if it would: its fetch (the
first parcel, then the whole instruction) and its data accesses. -/
def wild (rs : List Region) (s : State) : Option String :=
  let pc := s.pc.toNat
  if !SysM.inRegions rs (·.x) pc 2 then some s!"fetch at {pc} not executable"
  else
    let len := if (s.read16 s.pc).extractLsb' 0 2 = 3#2 then 4 else 2
    if !SysM.inRegions rs (·.x) pc len then some s!"fetch at {pc} not executable"
    else match fetch s with
      | none => none  -- illegal instruction: no data access
      | some (i, _) =>
        (dataAccesses s i).findSome? fun a =>
          if SysM.inRegions rs a.perm a.addr a.size then none
          else some s!"access [{a.addr}, {a.addr + a.size}) at pc {pc} not mapped with the needed permission"

/-! ## Running -/

/-- Record in `M` the bytes the instruction executed in `s` (giving `s'`) may have written: its
write accesses. `exec` changes memory nowhere else, so `s'.mem` and `(record s s' M).read` agree
everywhere (`record_read` in `Frame.lean`). -/
def record (s s' : State) (M : Mem) : Mem :=
  match fetch s with
  | none => M
  | some (i, _) =>
    (dataAccesses s i).foldl (fun M a =>
      if a.write then
        (List.range a.size).foldl (fun M k =>
          M.write (a.addr + k) (s'.mem (BitVec.ofNat 64 (a.addr + k))).toNat.toUInt8) M
      else M) M

/-- Run with fuel; `M` is the memory (`s.mem = M.read`), `pos` the position in the choice stream.
A fault (`ebreak`, an illegal instruction, a misaligned atomic) kills the process with its signal,
unless the program installed a handler for that signal (`World.fault`, `Signals.lean`). -/
def runIO : Nat → State → World → Choices → Nat → Mem → RunResult
  | 0, _, _, _, _, _ => .timeout
  | fuel + 1, s, w, c, pos, M =>
    if let some why := wild w.regions s then .done w .wildAccess why else
    match step s with
    | .ok s' =>
      let M' := record s s' M
      runIO fuel { s' with mem := M'.read } w c pos M'
    | .error .ecall =>
      match ((doSyscall.run c).run).run ⟨s, w, pos, M⟩ with
      | (.ok (), sys) => runIO fuel sys.m sys.w c sys.pos sys.mem
      | (.error (f, why), sys) => .done sys.w f why
    | .error .ebreak => .done w (w.fault .SIGTRAP) "ebreak"
    | .error .misalignedAtomic => .done w (w.fault .SIGBUS) "misaligned atomic"
    | .error .illegal =>
      match fetch s with
      | some (.csr _ _ _ _ csr, _) =>
        if externalCsr csr then .done w (.unsupported (csrCode csr)) "external CSR"
        else .done w (w.fault .SIGILL) "illegal instruction"
      | _ => .done w (w.fault .SIGILL) "illegal instruction"

/-! ## Programs and the initial state -/

/-- A loadable program: segments `(address, bytes, region)`, where the region gives the segment's
extent (at least the bytes; memory of the region beyond them is zero) and permissions; the entry
point; and where the program headers are in memory (for the auxiliary vector; `phnum = 0` if they
are not loaded). `Elf.lean` makes one from an executable. -/
structure Image where
  segments : List (Nat × ByteArray × Region)
  entry : Nat
  phdr : Nat := 0
  phent : Nat := 0
  phnum : Nat := 0

def Image.mem (img : Image) : BitVec 64 → BitVec 8 := fun a =>
  let a := a.toNat
  match img.segments.find? (fun (lo, bs, _) => lo ≤ a && a < lo + bs.size) with
  | some (lo, bs, _) => (bs.get! (a - lo)).toBitVec
  | none => 0

def Image.brkBase (img : Image) : Nat :=
  Sys.pageUp (img.segments.foldl (fun m (_, _, r) => Nat.max m r.hi) 0)

/-- `AT_HWCAP`: the single-letter extensions of RV64GC (`asm/hwcap.h`) -/
def hwcap : Nat :=
  open LinuxAbi in
  COMPAT_HWCAP_ISA_I ||| COMPAT_HWCAP_ISA_M ||| COMPAT_HWCAP_ISA_A ||| COMPAT_HWCAP_ISA_F |||
    COMPAT_HWCAP_ISA_D ||| COMPAT_HWCAP_ISA_C

/-- the number of choices the initial stack consumes (the `AT_RANDOM` bytes) -/
def entryChoices : Nat := 16

def le64 (v : Nat) : ByteSeq := (List.range 8).map fun i => (v / 2 ^ (8 * i) % 256).toUInt8

open LinuxAbi in
/-- The initial stack as Linux builds it (`fs/binfmt_elf.c`, `create_elf_tables`): from `sp`
upwards `argc`, the `argv` pointers (of `effectiveArgv`) and a null pointer, an empty `envp` (a null pointer), and the
auxiliary vector ending with `AT_NULL`; above that, the 16 `AT_RANDOM` bytes (choices
`0..15`) and the argument strings. Returns `sp` and the bytes from `sp` to `stackTop`. Only the
contents are fixed, not the exact addresses, which programs cannot rely on. -/
def initialStack (img : Image) (wi : WorldInput) (c : Choices) : Nat × ByteSeq :=
  let argv := wi.effectiveArgv
  let strs := argv.map (· ++ [0])
  let strBase := stackTop - 16 - (strs.foldl (· + ·.length) 0)
  let argvPtrs := (strs.foldl (fun (acc, a) s => (acc ++ [a], a + s.length)) ([], strBase)).1
  let rnd := (List.range entryChoices).map fun i => (c.next i % 256).toUInt8
  let rndAddr := (strBase - 16) / 16 * 16
  let phdrAux := if img.phnum = 0 then [] else
    [(AT_PHDR, img.phdr), (AT_PHENT, img.phent), (AT_PHNUM, img.phnum)]
  let auxv := phdrAux ++ [(AT_PAGESZ, pageSize), (AT_ENTRY, img.entry),
    (AT_UID, wi.cfg.uid), (AT_EUID, wi.cfg.uid), (AT_GID, wi.cfg.gid), (AT_EGID, wi.cfg.gid),
    (AT_SECURE, 0), (AT_RANDOM, rndAddr), (AT_HWCAP, hwcap), (AT_NULL, 0)]
  let words := [argv.length] ++ argvPtrs ++ [0] ++ [0] ++ auxv.flatMap fun (k, v) => [k, v]
  let sp := (rndAddr - 8 * words.length) / 16 * 16
  let vec := words.flatMap le64
  let bytes := vec ++ List.replicate (rndAddr - sp - vec.length) 0 ++ rnd ++
    List.replicate (strBase - rndAddr - 16) 0 ++ strs.flatten ++
    List.replicate (stackTop - strBase - (strs.foldl (· + ·.length) 0)) 0
  (sp, bytes)

/-- Entry state: `pc` at the entry point, the image and the initial stack in memory, `sp` at
`argc`. -/
def entryState (img : Image) (wi : WorldInput) (c : Choices) : State :=
  let (sp, stack) := initialStack img wi c
  let stackArr := stack.toArray
  let mem : BitVec 64 → BitVec 8 := fun a =>
    if sp ≤ a.toNat && a.toNat < stackTop then (stackArr[a.toNat - sp]!).toBitVec else img.mem a
  (State.init (BitVec.ofNat 64 img.entry) mem).setX 2 (BitVec.ofNat 64 sp)

/-! ### The initial file system -/

/-- the directory at `p` (relative to the root) -/
def dirAt (s : dir_heap_state) : dh_dir_ref → Path → Option dh_dir_ref
  | d, [] => some d
  | d, n :: ns => match dh_resolve s d n with
    | some (.Dir_ref_entry d') => dirAt s d' ns
    | _ => none

def owner : uid × gid := (.User_id 1, .Group_id 1)

/-- Create the entries of `tree` in an empty directory heap, owned by the process user, using the
port's heap operations. Entries are created parents first; an entry whose parent is not a
directory is skipped. A file that is not the first member of its link group becomes a hard link
to the first member. -/
def buildTree (tree : FsView) (s : dir_heap_state) : dir_heap_state := Id.run do
  let mut s := dhops_chown_dir s owner dhRoot
  let entries := tree.entries.mergeSort (fun a b => a.1.length ≤ b.1.length)
  let mut created : List (Path × dh_file_ref) := []
  for (p, e) in entries do
    match p.reverse with
    | [] =>
      if let .dir perm := e then s := dhops_set_perm_dir s (.File_perm perm.toUInt32) dhRoot
    | n :: rparent =>
      let some parent := dirAt s dhRoot rparent.reverse | continue
      match e with
      | .dir perm =>
        let (s', d) := dhops_mkdir s parent n
        s := dhops_chown_dir (dhops_set_perm_dir s' (.File_perm perm.toUInt32) d) owner d
      | .symlink tgt =>
        let s' := dhops_symlink s parent n tgt (.File_perm 0o777)
        if let some (.File_ref_entry f) := dh_resolve s' parent n then s := dhops_chown_file s' owner f
      | .file bytes perm =>
        let first := (tree.links.find? (·.contains p)).bind (·.head?)
        match first.bind (fun q => if q = p then none else created.lookup q) with
        | some f => s := dhops_link_file s f parent n
        | none =>
          let (s', f) := dhops_mkfile s parent n
          let s' := dhops_write s' f bytes
          s := dhops_chown_file (dhops_set_perm_file s' (.File_perm perm.toUInt32) f) owner f
          created := (p, f) :: created
  return s

def initWorld (img : Image) (wi : WorldInput) : World :=
  let os0 := dh_init_state .ARCH_LINUX true  -- process 1 runs as uid/gid 1, umask 022
  let os := { os0 with oss_fs_state := buildTree wi.initTree os0.oss_fs_state }
  let brkBase := img.brkBase
  { os, stdin := wi.stdin, out := [], err := [], brkBase, brkCur := brkBase,
    mmapNext := brkBase + wi.cfg.brkLimit,
    regions := img.segments.map (·.2.2) ++ [⟨stackTop - stackSize, stackTop, true, true, false⟩],
    cfg := wi.cfg }

/-! ## Observation -/

def permOf (p : file_perm) : Nat := (dest_file_perm p).toNat % 0o10000

/-- All entries below directory `d` (whose path is `pre`), and the file refs of the files. -/
def viewDir (s : dir_heap_state) : Nat → dh_dir_ref → Path →
    List (Path × Entry) × List (Path × dh_file_ref)
  | 0, _, _ => ([], [])
  | fuel + 1, d, pre =>
    (dhops_readdir s d).2.foldl (fun (es, fs) n =>
      let p := pre ++ [n]
      match dh_resolve s d n with
      | some (.Dir_ref_entry d') =>
        let (es', fs') := viewDir s fuel d' p
        (es ++ [(p, .dir (permOf (dhops_stat_dir s d').st_perm))] ++ es', fs ++ fs')
      | some (.File_ref_entry f) =>
        let st := dhops_stat_file s f
        let e := if st.st_kind = .S_IFLNK then Entry.symlink (dhops_readlink s f)
          else .file (dest_RV_bytes (dhops_read s f).2) (permOf st.st_perm)
        (es ++ [(p, e)], fs ++ [(p, f)])
      | none => (es, fs)) ([], [])

def view (os : dh_os_state) : FsView :=
  let s := os.oss_fs_state
  let fuel := fmap_size s.dhs_state_fs.dhs_dirs + 1
  let (es, fs) := viewDir s fuel dhRoot []
  let root := ([], Entry.dir (permOf (dhops_stat_dir s dhRoot).st_perm))
  let sortPaths (l : List Path) := l.mergeSort (fun a b => compare a b != .gt)
  let groups := (fs.map (·.2)).eraseDups.filterMap fun f =>
    let ps := fs.filterMap fun (p, g) => if g = f then some p else none
    if ps.length ≥ 2 then some (sortPaths ps) else none
  { entries := (root :: es).mergeSort (fun a b => compare a.1 b.1 != .gt),
    links := groups.mergeSort (fun a b => compare a b != .gt) }

def Observe : RunResult → Option Observation
  | .done w f _ => some ⟨view w.os, w.out, w.err, f⟩
  | .timeout => none

/-! ## The obligation -/

def runImage (P : Image) (wi : WorldInput) (c : Choices) (n : Nat) : RunResult :=
  let s := entryState P wi c
  let M : Mem := { base := s.mem,
                   baseRanges := P.segments.map (fun (lo, bs, _) => (lo, lo + bs.size)) ++
                     [((s.getX 2).toNat, stackTop)] }
  runIO n s (initWorld P wi) c entryChoices M

/-- `o` is a possible observation of `P` on input `wi`. -/
def Outcome (P : Image) (wi : WorldInput) (o : Observation) : Prop :=
  ∃ c n, Observe (runImage P wi c n) = some o

/-- `P` terminates on `wi` however the environment resolves its choices. -/
def AlwaysTerminates (P : Image) (wi : WorldInput) : Prop :=
  ∀ c, ∃ n o, Observe (runImage P wi c n) = some o

/-- `B'` may replace `B`: on every input Linux accepts (`WorldInput.Valid`) where `B` always
terminates, `B'` always terminates, and every observation of `B'` is an observation of `B`. -/
def Obligation (B B' : Image) : Prop :=
  ∀ wi, wi.Valid → AlwaysTerminates B wi →
    AlwaysTerminates B' wi ∧ ∀ o, Outcome B' wi o → Outcome B wi o

end RV64.User.Env
