import Test.EnvCases

/-!
Randomly generated worlds for the comparison with Linux: a small initial tree (directories, files,
symbolic links, hard links, with various permissions) and a few operations on it, given as
arguments to `Test/c/walk.c`, which prints the tree, performs the operations and prints the tree
again. Generation is deterministic in the seed, so `envdiff` produces the same cases when it
writes them and when it checks Linux's results.
-/

open RV64.User.Env

namespace EnvRandom

/-- A 64-bit linear congruential generator (Knuth's MMIX constants); the high bits are used. -/
structure St where
  s : Nat
  entries : Array (Path × Entry) := #[([], .dir 0o755)]
  links : Array (List Path) := #[]

abbrev GenM := StateM St

def rand (n : Nat) : GenM Nat := modifyGet fun st =>
  let s := (st.s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 2 ^ 33 % n, { st with s })

def pick {α} [Inhabited α] (xs : List α) : GenM α := do return xs[← rand xs.length]!

def names : List String := ["a", "b", "c", "d", "e"]
def dirPerms : List Nat := [0o755, 0o755, 0o755, 0o700, 0o555, 0o311]
def filePerms : List Nat := [0o644, 0o644, 0o600, 0o444, 0o200, 0o000]
def contents : List String := ["", "x", "hello\n", "0123456789", "line one\nline two\n"]

def pathStr (p : Path) : String :=
  "/".intercalate (p.map fun n => String.fromUTF8! ⟨n.toArray⟩)

def paths : GenM (List Path) := do return (← get).entries.toList.map (·.1) |>.filter (· ≠ [])
def dirs : GenM (List Path) := do
  return (← get).entries.toList.filterMap fun (p, e) => if let .dir _ := e then some p else none
def files : GenM (List (Path × Entry)) := do
  return (← get).entries.toList.filter fun (_, e) => e matches .file ..

/-- A name not yet used in directory `d`. -/
def freshIn (d : Path) : GenM (Option Path) := do
  let used ← paths
  let free := names.filter fun n => !used.contains (d ++ [str n])
  if free = [] then return none
  return some (d ++ [str (← pick free)])

def push (p : Path) (e : Entry) : GenM Unit :=
  modify fun st => { st with entries := st.entries.push (p, e) }

/-- A symbolic-link target, relative to directory `d`: an entry below `d`, a missing name, the
link itself, or a name in the parent of `d`. -/
def target (d : Path) (self : Path) : GenM ByteSeq := do
  let below := (← paths).filterMap fun p => if d.isPrefixOf p && p != d then some (p.drop d.length) else none
  match ← rand 6 with
  | 0 => return str "missing"
  | 1 => return str (pathStr (self.drop d.length))
  | 2 => if d = [] then return str "missing/x" else return str ("../" ++ (← pick names))
  | _ => if below = [] then return str "missing" else return str (pathStr (← pick below))

/-- One new entry; the parent is a directory of depth at most 2. -/
def addEntry : GenM Unit := do
  let d ← pick ((← dirs).filter (·.length ≤ 2))
  let some p ← freshIn d | return
  match ← rand 10 with
  | 0 | 1 | 2 | 3 => push p (.file (str (← pick contents)) (← pick filePerms))
  | 4 | 5 | 6 => push p (.dir (← pick dirPerms))
  | 7 | 8 => push p (.symlink (← target d p))
  | _ =>
    let fs ← files
    if fs = [] then return
    let i ← rand fs.length
    let some (q, e) := fs[i]? | return
    push p e
    modify fun st =>
      match st.links.findIdx? (·.contains q) with
      | some i => { st with links := st.links.modify i (· ++ [p]) }
      | none => { st with links := st.links.push [q, p] }

/-- A path for an operation: mostly an existing one, sometimes a new name or a missing parent. -/
def opPath : GenM String := do
  match ← rand 10 with
  | 0 | 1 => match ← freshIn (← pick (← dirs)) with
    | some p => return pathStr p
    | none => return "new"
  | 2 => return "missing/" ++ (← pick names)
  | _ => match ← paths with
    | [] => return "new"
    | ps => return pathStr (← pick ps)

def operation : GenM String := do
  let k ← pick ["unlink", "rmdir", "mkdir", "creat", "trunc", "chmod0", "chmod7", "read",
                "rename", "rename", "link", "symlink"]
  match k with
  | "rename" | "link" => return s!"{k}:{← opPath}:{← opPath}"
  | "symlink" => return s!"symlink:{← pick names}:{← opPath}"
  | _ => return s!"{k}:{← opPath}"

def gen : GenM (FsView × List String) := do
  for _ in [0:3 + (← rand 10)] do addEntry
  let ops ← (List.range (← rand 5)).mapM fun _ => operation
  let st ← get
  return ({ entries := st.entries.toList, links := st.links.toList }, ops)

/-- Case `i` of the random cases for `seed`. -/
def case (seed i : Nat) : Case :=
  let ((tree, ops), _) := gen.run { s := seed * 1000003 + i }
  { name := s!"random-{seed}-{i}", elf := some "Test/c/bin/walk.elf", fuel := 100000000,
    wi := { argv := (str "walk") :: ops.map str, initTree := tree } }

def cases (seed n : Nat) : List Case := (List.range n).map (case seed)

end EnvRandom
