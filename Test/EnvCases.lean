import RISCV.User.Env.Elf
import RISCV.User.Env.ExampleMem
import Test.EnvPrograms

/-!
The end-to-end test cases of the environment model: the freestanding programs of `Test/env/*.s`,
their initial world, and (for some) the expected observation. Used by `envtest` (model only) and
`envdiff` (model against Linux).
-/

open RV64.User.Env Sibyl

def codeBase : Nat := 0x10000

def image (code : List UInt8) : Image :=
  { segments := [(codeBase, ⟨code.toArray⟩, ⟨codeBase, codeBase + code.length, true, false, true⟩)],
    entry := codeBase }

def str (s : String) : ByteSeq := s.toUTF8.toList
def path (s : String) : Path := (str s).splitOn 47

/-- Choice streams: all zeros, counting up, and a few pseudo-random ones. -/
def streams : List Choices :=
  [⟨fun _ => 0⟩, ⟨fun i => i⟩] ++
    (List.range 4).map fun seed => ⟨fun i => (i * 2654435761 + seed * 40503 + 12345) % 1000003⟩

def runAll (img : Image) (wi : WorldInput) (fuel : Nat := 100000) : List (Option Observation × String) :=
  streams.map fun c =>
    match runImage img wi c fuel with
    | r@(.done _ _ why) => (Observe r, why)
    | .timeout => (none, "timeout")

def emptyTree : FsView := { entries := [([], .dir 0o755)], links := [] }

structure Case where
  name : String
  /-- machine code placed at `codeBase`, or ... -/
  code : List UInt8 := []
  /-- ... an executable, relative to the repository root, ... -/
  elf : Option String := none
  /-- ... or the bytes of an executable -/
  elfData : Option ByteArray := none
  fuel : Nat := 100000
  wi : WorldInput := {}
  /-- the observation the model must produce under every choice stream, if fixed by hand -/
  expect : Option Observation := none
  /-- qemu-user deviates from Linux on this case: compare it only with a kernel (`scripts/linuxvm`) -/
  qemuDeviates : Bool := false
  /-- the case's configuration can be set up on Linux; when not (a small brk limit, say), the case
  is only run in the model -/
  onLinux : Bool := true

/-- 10000 bytes of a file the Rust test copies -/
def bigData : ByteSeq := (List.range 10000).map fun i => (i * 7 % 256).toUInt8

def Case.image (t : Case) : IO Image :=
  match t.elfData, t.elf with
  | some b, _ => IO.ofExcept (Image.ofElf b)
  | none, some p => Image.loadElf p
  | none, none => pure (_root_.image t.code)

def Case.run (t : Case) : IO (List (Option Observation × String)) := do
  return runAll (← t.image) t.wi t.fuel

def cases : List Case := [
  { name := "files", code := EnvPrograms.files,
    expect := some {
      fs := { entries := [([], .dir 0o755), (path "d", .dir 0o755), (path "g", .file (str "hi\n") 0o644),
                          (path "s", .symlink (str "g"))],
              links := [] },
      out := str "hi\n", err := [], fin := .exit 120 } },
  -- stdin is a pipe: reads return between 1 and 7 bytes, chosen; the output is the same
  { name := "cat", code := EnvPrograms.cat, wi := { stdin := str "hello, world\n" },
    expect := some { fs := emptyTree, out := str "hello, world\n", err := [], fin := .exit 0 } },
  { name := "escape", code := EnvPrograms.escape,
    expect := some { fs := emptyTree, out := [], err := [], fin := .unsupported 56 } },
  { name := "stale", code := EnvPrograms.stale,
    expect := some {
      fs := { entries := [([], .dir 0o755), (path "a", .dir 0o755), (path "b", .dir 0o755),
                          (path "b/d", .dir 0o755)], links := [] },
      out := [], err := [], fin := .unsupported 34 } },
  { name := "errors", code := EnvPrograms.errors,
    expect := some { fs := emptyTree, out := [], err := [], fin := .exit 2 } },
  { name := "hardlink", code := EnvPrograms.hardlink,
    wi := { initTree := { entries := [([], .dir 0o755), (path "in.txt", .file (str "data\n") 0o644)],
                          links := [] } },
    expect := some {
      fs := { entries := [([], .dir 0o755), (path "copy", .file (str "data\n") 0o644),
                          (path "in.txt", .file (str "data\n") 0o644)],
              links := [[path "copy", path "in.txt"]] },
      out := str "data\n", err := [], fin := .exit 0 } },
  { name := "wild", code := EnvPrograms.wild,
    expect := some { fs := emptyTree, out := [], err := [], fin := .wildAccess } },
  -- traced programs: every system-call result goes to stdout; checked against Linux by `envdiff`
  { name := "errnos", code := EnvPrograms.errnos },
  { name := "fileio", code := EnvPrograms.fileio },
  { name := "dirs", code := EnvPrograms.dirs },
  { name := "perm", code := EnvPrograms.perm },
  -- the region guard on instruction fetch, loads and stores
  { name := "wildload", code := EnvPrograms.wildload,
    expect := some { fs := emptyTree, out := [], err := [], fin := .wildAccess } },
  { name := "wildexec", code := EnvPrograms.wildexec,
    expect := some { fs := emptyTree, out := [], err := [], fin := .wildAccess } },
  { name := "wildcode", code := EnvPrograms.wildcode,
    expect := some { fs := emptyTree, out := [], err := [], fin := .wildAccess } },
  { name := "unmapped", code := EnvPrograms.unmapped,
    expect := some { fs := emptyTree, out := [], err := [], fin := .wildAccess } },
  { name := "heap", code := EnvPrograms.heap,
    expect := some { fs := emptyTree, out := [0, 0, 0, 0, 0, 0, 0, 0], err := [], fin := .exit 0 } },
  -- C programs, statically linked with musl (Test/c)
  -- the programs of `RISCV/User/Env/Example.lean`
  { name := "hello1", code := EnvPrograms.hello1,
    expect := some { fs := emptyTree, out := str "hi\n", err := [], fin := .exit 0 } },
  { name := "hello2", code := EnvPrograms.hello2,
    expect := some { fs := emptyTree, out := str "hi\n", err := [], fin := .exit 0 } },
  -- the program of `RISCV/User/Env/ExampleMem.lean`
  { name := "hello3", code := EnvPrograms.hello3,
    expect := some { fs := emptyTree, out := str "hi\n", err := [], fin := .exit 0 } },
  -- the programs of `RISCV/User/Env/ExampleCat.lean`
  { name := "cat1", code := EnvPrograms.cat1, wi := { stdin := str "copy me\nand me\n" },
    expect := some { fs := emptyTree, out := str "copy me\nand me\n", err := [], fin := .exit 0 } },
  { name := "cat64", code := EnvPrograms.cat64,
    wi := { stdin := (List.range 200).map (fun i => (i % 251).toUInt8) },
    expect := some { fs := emptyTree, out := (List.range 200).map (fun i => (i % 251).toUInt8), err := [],
                     fin := .exit 0 } },
  { name := "c-hello", elf := some "Test/c/bin/hello.elf", fuel := 10000000,
    wi := { argv := [str "hello"] },
    expect := some { fs := emptyTree, out := str "hello from hello, argc 1\n", err := [], fin := .exit 3 } },
  { name := "c-fp", elf := some "Test/c/bin/fp.elf", fuel := 10000000, wi := { argv := [str "fp"] } },
  { name := "c-sort", elf := some "Test/c/bin/sort.elf", fuel := 10000000,
    wi := { argv := [str "sort"], stdin := str "42 -7 1000000007 3 3 0 -123456789012 17\n" } },
  { name := "c-files", elf := some "Test/c/bin/files.elf", fuel := 10000000,
    wi := { argv := [str "files"] } },
  { name := "c-edge", elf := some "Test/c/bin/edge.elf", fuel := 10000000, wi := { argv := [str "edge"] } },
  -- calls the model excludes (Exclusions.lean)
  { name := "c-excl-creatdir", elf := some "Test/c/bin/excl_creatdir.elf", fuel := 10000000,
    wi := { argv := [str "excl_creatdir"] },
    expect := some { fs := emptyTree, out := [], err := [], fin := .unsupported LinuxAbi.SYS_openat } },
  { name := "c-excl-dot", elf := some "Test/c/bin/excl_dot.elf", fuel := 10000000,
    wi := { argv := [str "excl_dot"] },
    expect := some { fs := { entries := [([], .dir 0o755), (path "d", .dir 0o755)], links := [] },
                     out := [], err := [], fin := .unsupported LinuxAbi.SYS_unlinkat } },
  { name := "c-longpath", elf := some "Test/c/bin/longpath.elf", fuel := 10000000,
    wi := { argv := [str "longpath"] } },
  { name := "c-excl-longname", elf := some "Test/c/bin/excl_longname.elf", fuel := 10000000,
    wi := { argv := [str "excl_longname"] },
    expect := some { fs := emptyTree, out := [], err := [], fin := .unsupported LinuxAbi.SYS_openat } },
  { name := "c-excl-lseekdir", elf := some "Test/c/bin/excl_lseekdir.elf", fuel := 10000000,
    wi := { argv := [str "excl_lseekdir"] },
    expect := some { fs := emptyTree, out := [], err := [], fin := .unsupported LinuxAbi.SYS_lseek } },
  { name := "c-excl-rootstat", elf := some "Test/c/bin/excl_rootstat.elf", fuel := 10000000,
    wi := { argv := [str "excl_rootstat"] },
    expect := some { fs := emptyTree, out := [], err := [], fin := .unsupported LinuxAbi.SYS_newfstatat } },
  { name := "c-excl-symowner", elf := some "Test/c/bin/excl_symowner.elf", fuel := 10000000,
    wi := { argv := [str "excl_symowner"] },
    expect := some { fs := { entries := [([], .dir 0o755), (path "link", .symlink (str "target"))], links := [] },
                     out := [], err := [], fin := .unsupported LinuxAbi.SYS_newfstatat } },
  -- signals, ppoll, mprotect, sched_getaffinity (the system calls of a Rust std start-up)
  { name := "c-signals", elf := some "Test/c/bin/signals.elf", fuel := 10000000,
    wi := { argv := [str "signals"] } },
  { name := "c-sigflags", elf := some "Test/c/bin/sigflags.elf", fuel := 10000000,
    wi := { argv := [str "sigflags"] }, qemuDeviates := true,
    expect := some { fs := emptyTree, out := str "0 0 flags 10000004 mask 2\n", err := [], fin := .exit 0 } },
  { name := "c-mallocs", elf := some "Test/c/bin/mallocs.elf", fuel := 100000000,
    wi := { argv := [str "mallocs"] } },
  -- brk refused: mallocng reserves memory with mmap(PROT_NONE) and opens it with mprotect
  { name := "c-mallocs-nobrk", elf := some "Test/c/bin/mallocs.elf", fuel := 100000000,
    wi := { argv := [str "mallocs"], cfg := { brkLimit := 0 } }, onLinux := false },
  { name := "c-mallocs-smallbrk", elf := some "Test/c/bin/mallocs.elf", fuel := 100000000,
    wi := { argv := [str "mallocs"], cfg := { brkLimit := 20000 } }, onLinux := false },
  { name := "c-procmisc", elf := some "Test/c/bin/procmisc.elf", fuel := 10000000,
    wi := { argv := [str "procmisc"] } },
  { name := "c-procmisc-stdin", elf := some "Test/c/bin/procmisc.elf", fuel := 10000000,
    wi := { argv := [str "procmisc"], stdin := str "some input that is never read\n" } },
  { name := "c-faults-dfl", elf := some "Test/c/bin/faults.elf", fuel := 10000000,
    wi := { argv := [str "faults", str "dfl"] },
    expect := some { fs := emptyTree, out := str "before\n", err := [], fin := .signal .SIGTRAP } },
  { name := "c-faults-ign", elf := some "Test/c/bin/faults.elf", fuel := 10000000,
    wi := { argv := [str "faults", str "ign"] },
    expect := some { fs := emptyTree, out := str "before\n", err := [], fin := .signal .SIGTRAP } },
  { name := "c-faults-block", elf := some "Test/c/bin/faults.elf", fuel := 10000000,
    wi := { argv := [str "faults", str "block"] },
    expect := some { fs := emptyTree, out := str "before\n", err := [], fin := .signal .SIGTRAP } },
  -- the handler would run on Linux, which the model does not follow
  { name := "c-faults-handler", elf := some "Test/c/bin/faults.elf", fuel := 10000000,
    wi := { argv := [str "faults", str "handler"] },
    expect := some { fs := emptyTree, out := str "before\n", err := [],
                     fin := .unsupported (signalCode LinuxAbi.SIGTRAP) } },
  -- a Rust std program (Benchmark/tasks/task0012): its start-up, and std's file and stream I/O
  { name := "rust-rcat-files", elf := some "Benchmark/tasks/task0012/baseline.elf", fuel := 20000000,
    wi := { argv := [str "rcat", str "in", str "missing", str "d", str "in"],
            initTree := { entries := [([], .dir 0o755), (path "d", .dir 0o755),
                                      (path "in", .file (str "hello, world\n") 0o644)], links := [] } } },
  { name := "rust-rcat-stdin", elf := some "Benchmark/tasks/task0012/baseline.elf", fuel := 20000000,
    wi := { argv := [str "rcat"], stdin := str "from stdin\nand more\n" } },
  { name := "rust-rcat-big", elf := some "Benchmark/tasks/task0012/baseline.elf", fuel := 50000000,
    wi := { argv := [str "rcat", str "-", str "big"], stdin := str "x",
            initTree := { entries := [([], .dir 0o755), (path "big", .file bigData 0o644)], links := [] } } }
]

/-- The proved programs are the assembled ones. -/
example : Example.codeB = EnvPrograms.hello1.map (·.toBitVec) := by decide
example : Example.codeB' = EnvPrograms.hello2.map (·.toBitVec) := by decide
example : ExampleCat.code1 = EnvPrograms.cat1.map (·.toBitVec) := by decide
example : ExampleCat.code64 = EnvPrograms.cat64.map (·.toBitVec) := by decide
example : ExampleMem.codeB'' = EnvPrograms.hello3.map (·.toBitVec) := by decide
