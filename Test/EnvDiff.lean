import Lean.Data.Json
import Std.Data.HashSet
import Test.EnvCases
import Test.EnvRandom

/-!
Differential test of the environment model against Linux.

* `envdiff cases` prints the test cases (machine code, stdin, initial tree) as JSON;
* `scripts/linuxdiff/run.py` runs each of them on Linux and records the observation;
* `envdiff check FILE` checks that every Linux observation is one the model allows.

Membership of the Linux observation in the model's set is decided in two steps: first the choice
streams of `EnvCases`; then, if none of them produces it, a depth-first search over the model's
menu choices (the SibylFS outcome picked at each call, recorded in `World.picks`), cut off as soon
as the output produced before a choice is not a prefix of Linux's output. Value choices (`stat`
fields, the pid, read sizes) are left at 0 in the search, so a program whose output depends on
them can be reported as differing although the model allows it: a false alarm, never a missed
difference. The search is also bounded (`searchBudget` runs). A case whose
model outcome is `unsupported` or `wildAccess` constrains nothing and is reported as not compared.

Usage: `lake exe envdiff cases > cases.json`, `lake exe envdiff check linux.json`
-/

open Lean (Json)
open RV64.User.Env Sibyl

/-! ## Hex and JSON encoding -/

def hexDigits : List Char := "0123456789abcdef".toList

def toHex (bs : ByteSeq) : String :=
  String.join (bs.map fun b => String.mk [hexDigits[b.toNat / 16]!, hexDigits[b.toNat % 16]!])

def fromHex (s : String) : Except String ByteSeq := do
  let digit (c : Char) : Except String Nat :=
    match hexDigits.idxOf? c with
    | some i => pure i
    | none => throw s!"bad hex digit {c}"
  let rec go : List Char → Except String ByteSeq
    | a :: b :: rest => do pure ((((← digit a) * 16 + (← digit b)).toUInt8) :: (← go rest))
    | [] => pure []
    | _ => throw "odd hex length"
  go s.toList

def pathJson (p : Path) : Json := Json.arr (p.map (Json.str ∘ toHex)).toArray

def entryJson : Path × Entry → Json
  | (p, .file bs perm) => Json.mkObj [("path", pathJson p), ("kind", "file"),
      ("perm", perm), ("data", toHex bs)]
  | (p, .dir perm) => Json.mkObj [("path", pathJson p), ("kind", "dir"), ("perm", perm)]
  | (p, .symlink t) => Json.mkObj [("path", pathJson p), ("kind", "symlink"), ("target", toHex t)]

def caseJson (t : Case) : IO Json := do
  let prog : List (String × Json) ← match t.elf with
    | some p => pure [("elf", toHex (← IO.FS.readBinFile p).toList)]
    | none => pure [("code", toHex t.code), ("base", codeBase)]
  pure <| Json.mkObj ([("name", (t.name : Json))] ++ prog ++ [
    ("argv", Json.arr (t.wi.argv.map (Json.str ∘ toHex)).toArray),
    ("stdin", toHex t.wi.stdin),
    ("tree", Json.arr (t.wi.initTree.entries.map entryJson).toArray),
    ("links", Json.arr (t.wi.initTree.links.map fun g => Json.arr (g.map pathJson).toArray).toArray)])

def getHex (j : Json) (k : String) : Except String ByteSeq := do fromHex (← j.getObjValAs? String k)

def parsePath (j : Json) : Except String Path := do
  (← j.getArr?).toList.mapM fun n => do fromHex (← n.getStr?)

def parseEntry (j : Json) : Except String (Path × Entry) := do
  let p ← parsePath (← j.getObjVal? "path")
  match ← j.getObjValAs? String "kind" with
  | "file" => pure (p, .file (← getHex j "data") (← j.getObjValAs? Nat "perm"))
  | "dir" => pure (p, .dir (← j.getObjValAs? Nat "perm"))
  | "symlink" => pure (p, .symlink (← getHex j "target"))
  | k => throw s!"unknown kind {k}"

def parseSignal (n : Nat) : Except String Signal :=
  if n = LinuxAbi.SIGILL then pure .SIGILL
  else if n = LinuxAbi.SIGTRAP then pure .SIGTRAP
  else if n = LinuxAbi.SIGBUS then pure .SIGBUS
  else if n = LinuxAbi.SIGSEGV then pure .SIGSEGV
  else throw s!"signal {n} has no counterpart in the model"

/-- entries and hard-link groups in the order `view` produces them -/
def normalize (v : FsView) : FsView :=
  let sortPaths (l : List Path) := l.mergeSort (fun a b => compare a b != .gt)
  { entries := v.entries.mergeSort (fun a b => compare a.1 b.1 != .gt),
    links := (v.links.map sortPaths).mergeSort (fun a b => compare a b != .gt) }

def parseObservation (j : Json) : Except String Observation := do
  let entries ← (← j.getObjValAs? (Array Json) "tree").toList.mapM parseEntry
  let links ← (← j.getObjValAs? (Array Json) "links").toList.mapM fun g => do
    (← g.getArr?).toList.mapM parsePath
  let finJ ← j.getObjVal? "fin"
  let fin ← match finJ.getObjValAs? Nat "exit", finJ.getObjValAs? Nat "signal" with
    | .ok n, _ => pure (Finish.exit (n % 256).toUInt8)
    | _, .ok n => Finish.signal <$> parseSignal n
    | _, _ => throw "fin: neither exit nor signal"
  pure { fs := normalize { entries, links }, out := ← getHex j "out", err := ← getHex j "err", fin }

/-! ## Reporting differences -/

def showPath (p : Path) : String := "/" ++ "/".intercalate (p.map fun n => String.fromUTF8! ⟨n.toArray⟩)

def showEntry : Path × Entry → String
  | (p, .file bs perm) => s!"{showPath p} file {String.ofList (Nat.toDigits 8 perm)} {repr (String.fromUTF8! ⟨bs.toArray⟩)}"
  | (p, .dir perm) => s!"{showPath p} dir {String.ofList (Nat.toDigits 8 perm)}"
  | (p, .symlink t) => s!"{showPath p} -> {String.fromUTF8! ⟨t.toArray⟩}"

/-- the output as 8-byte little-endian words, signed: the traced system-call results -/
def words (bs : ByteSeq) : List Int :=
  (List.range (bs.length / 8)).map fun i =>
    let v := (List.range 8).foldl (fun acc k => acc + (bs[8 * i + k]!).toNat * 2 ^ (8 * k)) 0
    if v ≥ 2 ^ 63 then (v : Int) - 2 ^ 64 else v

/-- `bs` as lines, if it is text -/
def textLines (bs : ByteSeq) : Option (List String) :=
  if bs.all fun b => b == 10 || b == 9 || (32 ≤ b && b < 127) then
    some ((String.fromUTF8! ⟨bs.toArray⟩).splitOn "\n")
  else none

/-- the differing lines of two texts, by line number -/
def lineDiff (what : String) (m l : List String) : List String :=
  (List.range (Nat.max m.length l.length)).filterMap fun i =>
    let a := m[i]?.getD "<none>"
    let b := l[i]?.getD "<none>"
    if a == b then none else some s!"  {what} line {i + 1}:\n    model {a}\n    linux {b}"

def streamDiff (what : String) (m l : ByteSeq) : List String :=
  if m == l then [] else
  match textLines m, textLines l with
  | some ms, some ls => lineDiff what ms ls
  | _, _ => [s!"  {what}: model {toHex m}", s!"  {pre what} linux {toHex l}",
             s!"  traced words: model {words m}", s!"                linux {words l}"]
where pre (w : String) := String.ofList (List.replicate w.length ' ')

def diff (model linux : Observation) : List String := Id.run do
  let mut d := []
  for e in model.fs.entries do
    unless linux.fs.entries.contains e do d := d ++ [s!"  model only: {showEntry e}"]
  for e in linux.fs.entries do
    unless model.fs.entries.contains e do d := d ++ [s!"  linux only: {showEntry e}"]
  if model.fs.links != linux.fs.links then
    d := d ++ [s!"  links: model {model.fs.links.map (·.map showPath)}, linux {linux.fs.links.map (·.map showPath)}"]
  d := d ++ streamDiff "out" model.out linux.out ++ streamDiff "err" model.err linux.err
  if model.fin != linux.fin then
    d := d ++ [s!"  fin: model {repr model.fin}, linux {repr linux.fin}"]
  return d

/-! ## Searching the menu choices -/

def searchBudget : Nat := 20000

/-- choices `v` at the positions of `assign`, 0 elsewhere -/
def choicesOf (assign : List (Nat × Nat)) : Choices := ⟨fun p => (assign.lookup p).getD 0⟩

def isPrefix (a b : ByteSeq) : Bool := a.length ≤ b.length && b.take a.length == a

/-- the length of the common prefix of `a` and `b` -/
def commonPrefix (a b : ByteSeq) : Nat := ((a.zip b).takeWhile fun (x, y) => x == y).length

/-- Is there an assignment of menu choices, extending `assign`, under which `img` produces
`linux`? Each node costs one run; `budget` counts the runs left. Unassigned menus take their first
entry. The run is changed where it first goes wrong: only menus offered before the first byte where
stdout or stderr differs from Linux's can be the cause, and the latest of them is tried first. A
changed run is followed further only if it goes wrong later than before (`progress`, the length of
the matching prefixes), or matches both streams entirely. `seen` holds the assignments already run. -/
partial def search (img : Image) (wi : WorldInput) (fuel : Nat) (linux : Observation)
    (budget : IO.Ref Nat) (seen : IO.Ref (Std.HashSet (List (Nat × Nat))))
    (assign : List (Nat × Nat)) (progress : Nat := 0) : IO Bool := do
  let key := assign.mergeSort (fun a b => a.1 ≤ b.1)
  if (← seen.get).contains key then return false
  seen.modify (·.insert key)
  if (← budget.get) = 0 then return false
  budget.modify (· - 1)
  match runImage img wi (choicesOf assign) fuel with
  | .timeout => return false
  | r@(.done w _ _) =>
    if Observe r == some linux then return true
    let od := commonPrefix w.out linux.out
    let ed := commonPrefix w.err linux.err
    let full := isPrefix linux.out w.out && isPrefix linux.err w.err && od = linux.out.length && ed = linux.err.length
    if assign ≠ [] && od + ed ≤ progress && !full then return false
    let cands := w.picks.filter fun (pos, len, o, e) =>
      len > 1 && o ≤ od && e ≤ ed && !(assign.any (·.1 == pos))
    -- `w.picks` is latest first
    for (pos, len, _, _) in cands do
      for v in (List.range len).drop 1 do
        if ← search img wi fuel linux budget seen (assign ++ [(pos, v)]) (od + ed) then return true
    return false

/-! ## Main -/

def check (cases : List Case) (file : String) : IO UInt32 := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let results ← IO.ofExcept j.getArr?
  let mut failed := 0
  let mut compared := 0
  for t in cases do
    (← IO.getStdout).flush
    let some r := results.find? (fun r => match r.getObjValAs? String "name" with | .ok n => n == t.name | _ => false)
      | IO.println s!"{t.name}: no Linux result"; failed := failed + 1; continue
    let linux ← IO.ofExcept (parseObservation r)
    let model := (← t.run).map (·.1)
    let allowed := model.filterMap id |>.eraseDups
    if model.any (·.isNone) then
      IO.println s!"{t.name}: FAILED (model timeout)"; failed := failed + 1; continue
    match allowed.find? fun o => o.fin matches .unsupported _ | .wildAccess with
    | some o =>
      IO.println s!"{t.name}: not compared (model: {repr o.fin}; Linux: {repr linux.fin})"
      continue
    | none => pure ()
    compared := compared + 1
    let budget ← IO.mkRef searchBudget
    if allowed.contains linux then
      IO.println s!"{t.name}: ok (produced by a choice stream)"
    else if ← search (← t.image) t.wi t.fuel linux budget (← IO.mkRef {}) [] then
      IO.println s!"{t.name}: ok (found by search, {searchBudget - (← budget.get)} runs)"
    else
      failed := failed + 1
      IO.println s!"{t.name}: DIFFERS{if (← budget.get) = 0 then " (search budget exhausted)" else ""}"
      -- the closest model observation
      let best := allowed.foldl (fun (b : Option (Observation × Nat)) m =>
        let n := (diff m linux).length
        match b with
        | some (_, k) => if n < k then some (m, n) else b
        | none => some (m, n)) none
      if let some (m, _) := best then
        for l in diff m linux do IO.println l
  IO.println s!"{compared} compared, {failed} failed"
  return if failed = 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  -- `--random SEED N` adds N generated cases (Test/EnvRandom.lean)
  let (args, all) := match args.reverse with
    | n :: seed :: "--random" :: rest =>
      (rest.reverse, cases ++ EnvRandom.cases seed.toNat! n.toNat!)
    | _ => (args, cases)
  match args with
  | ["cases"] =>
    IO.println (Json.arr (← all.toArray.mapM caseJson)).pretty
    return 0
  | ["check", file] => check all file
  | _ =>
    IO.eprintln "usage: envdiff cases [--random SEED N] | envdiff check FILE [--random SEED N]"
    return 2
