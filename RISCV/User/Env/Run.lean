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

Not yet here: the ELF loader (`Image` is a list of segments placed by hand).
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

/-- A memory access: address, size in bytes, and the permission it needs. -/
structure Access where
  addr : Nat
  size : Nat
  perm : Region → Bool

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
  | .load op _ rs1 imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, ldSize op, (·.r)⟩]
  | .store op rs1 _ imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, stSize op, (·.w)⟩]
  | .fload wd _ rs1 imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, widthSize wd, (·.r)⟩]
  | .fstore wd rs1 _ imm => [⟨(s.getX rs1 + imm.signExtend 64).toNat, widthSize wd, (·.w)⟩]
  | .lr wd _ rs1 => [⟨(s.getX rs1).toNat, widthSize wd, (·.r)⟩]
  | .sc wd _ rs1 _ => [⟨(s.getX rs1).toNat, widthSize wd, (·.w)⟩]
  | .amo _ wd _ rs1 _ => [⟨(s.getX rs1).toNat, widthSize wd, fun r => r.r && r.w⟩]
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

def runIO : Nat → State → World → Choices → Nat → RunResult
  | 0, _, _, _, _ => .timeout
  | fuel + 1, s, w, c, pos =>
    if let some why := wild w.regions s then .done w .wildAccess why else
    match step s with
    | .ok s' => runIO fuel s' w c pos
    | .error .ecall =>
      match ((doSyscall.run c).run).run ⟨s, w, pos⟩ with
      | (.ok (), sys) => runIO fuel sys.m sys.w c sys.pos
      | (.error (f, why), sys) => .done sys.w f why
    | .error .ebreak => .done w (.signal .SIGTRAP) "ebreak"
    | .error .misalignedAtomic => .done w (.signal .SIGBUS) "misaligned atomic"
    | .error .illegal =>
      match fetch s with
      | some (.csr _ _ _ _ csr, _) =>
        if externalCsr csr then .done w (.unsupported (csrCode csr)) "external CSR"
        else .done w (.signal .SIGILL) "illegal instruction"
      | _ => .done w (.signal .SIGILL) "illegal instruction"

/-! ## Programs and the initial state -/

/-- A loadable program: segments `(address, bytes, region)`; the region gives the segment's extent
(at least the bytes) and permissions. -/
structure Image where
  segments : List (Nat × ByteSeq × Region)
  entry : Nat

/-- top of the stack (exclusive) and its size (8 MiB, the default `RLIMIT_STACK`) -/
def stackTop : Nat := 2 ^ 38
def stackSize : Nat := 8 * 2 ^ 20

def Image.mem (img : Image) : BitVec 64 → BitVec 8 := fun a =>
  let a := a.toNat
  match img.segments.find? (fun (lo, bs, _) => lo ≤ a && a < lo + bs.length) with
  | some (lo, bs, _) => ((bs[a - lo]?).getD 0).toBitVec
  | none => 0

def Image.brkBase (img : Image) : Nat :=
  Sys.pageUp (img.segments.foldl (fun m (_, _, r) => Nat.max m r.hi) 0)

/-- Entry state: `pc` at the entry point, `sp` 16-byte aligned below the top of the stack, where
`argc = 0` and empty `argv`/`envp`/auxv (all zero) are found. -/
def entryState (img : Image) (_wi : WorldInput) : State :=
  (State.init (BitVec.ofNat 64 img.entry) img.mem).setX 2 (BitVec.ofNat 64 (stackTop - 64))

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
  runIO n (entryState P wi) (initWorld P wi) c 0

/-- `o` is a possible observation of `P` on input `wi`. -/
def Outcome (P : Image) (wi : WorldInput) (o : Observation) : Prop :=
  ∃ c n, Observe (runImage P wi c n) = some o

/-- `P` terminates on `wi` however the environment resolves its choices. -/
def AlwaysTerminates (P : Image) (wi : WorldInput) : Prop :=
  ∀ c, ∃ n o, Observe (runImage P wi c n) = some o

/-- `B'` may replace `B`: wherever `B` always terminates, `B'` always terminates, and every
observation of `B'` is an observation of `B`. -/
def Obligation (B B' : Image) : Prop :=
  ∀ wi, AlwaysTerminates B wi →
    AlwaysTerminates B' wi ∧ ∀ o, Outcome B' wi o → Outcome B wi o

end RV64.User.Env
