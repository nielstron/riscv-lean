import RISCV.User.Env.Run
import Test.EnvPrograms

/-!
The end-to-end test cases of the environment model: the freestanding programs of `Test/env/*.s`,
their initial world, and (for some) the expected observation. Used by `envtest` (model only) and
`envdiff` (model against Linux).
-/

open RV64.User.Env Sibyl

def codeBase : Nat := 0x10000

def image (code : List UInt8) : Image :=
  { segments := [(codeBase, code, ⟨codeBase, codeBase + code.length, true, false, true⟩)],
    entry := codeBase }

def str (s : String) : ByteSeq := s.toUTF8.toList
def path (s : String) : Path := (str s).splitOn 47

/-- Choice streams: all zeros, counting up, and a few pseudo-random ones. -/
def streams : List Choices :=
  [⟨fun _ => 0⟩, ⟨fun i => i⟩] ++
    (List.range 4).map fun seed => ⟨fun i => (i * 2654435761 + seed * 40503 + 12345) % 1000003⟩

def runAll (code : List UInt8) (wi : WorldInput) : List (Option Observation × String) :=
  streams.map fun c =>
    match runImage (image code) wi c 100000 with
    | r@(.done _ _ why) => (Observe r, why)
    | .timeout => (none, "timeout")

def emptyTree : FsView := { entries := [([], .dir 0o755)], links := [] }

structure Case where
  name : String
  code : List UInt8
  wi : WorldInput := {}
  /-- the observation the model must produce under every choice stream, if fixed by hand -/
  expect : Option Observation := none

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
    expect := some { fs := emptyTree, out := [0, 0, 0, 0, 0, 0, 0, 0], err := [], fin := .exit 0 } }
]
