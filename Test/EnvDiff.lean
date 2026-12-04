import Lean.Data.Json
import Test.EnvCases

/-!
Differential test of the environment model against Linux.

* `envdiff cases` prints the test cases (machine code, stdin, initial tree) as JSON;
* `scripts/linuxdiff/run.py` runs each of them on Linux and records the observation;
* `envdiff check FILE` checks that every Linux observation is one the model allows.

The model's set of observations is sampled with the choice streams of `EnvCases`, so a Linux
observation the model allows but no stream produced is reported as a difference (a false alarm,
never a missed one). A case whose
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

def caseJson (t : Case) : Json :=
  Json.mkObj [("name", t.name), ("code", toHex t.code), ("base", codeBase),
    ("stdin", toHex t.wi.stdin),
    ("tree", Json.arr (t.wi.initTree.entries.map entryJson).toArray),
    ("links", Json.arr (t.wi.initTree.links.map fun g => Json.arr (g.map pathJson).toArray).toArray)]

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
  | (p, .file bs perm) => s!"{showPath p} file {String.mk (Nat.toDigits 8 perm)} {repr (String.fromUTF8! ⟨bs.toArray⟩)}"
  | (p, .dir perm) => s!"{showPath p} dir {String.mk (Nat.toDigits 8 perm)}"
  | (p, .symlink t) => s!"{showPath p} -> {String.fromUTF8! ⟨t.toArray⟩}"

/-- the output as 8-byte little-endian words, signed: the traced system-call results -/
def words (bs : ByteSeq) : List Int :=
  (List.range (bs.length / 8)).map fun i =>
    let v := (List.range 8).foldl (fun acc k => acc + (bs[8 * i + k]!).toNat * 2 ^ (8 * k)) 0
    if v ≥ 2 ^ 63 then (v : Int) - 2 ^ 64 else v

def diff (model linux : Observation) : List String := Id.run do
  let mut d := []
  for e in model.fs.entries do
    unless linux.fs.entries.contains e do d := d ++ [s!"  model only: {showEntry e}"]
  for e in linux.fs.entries do
    unless model.fs.entries.contains e do d := d ++ [s!"  linux only: {showEntry e}"]
  if model.fs.links != linux.fs.links then
    d := d ++ [s!"  links: model {model.fs.links.map (·.map showPath)}, linux {linux.fs.links.map (·.map showPath)}"]
  if model.out != linux.out then
    d := d ++ [s!"  out: model {toHex model.out}", s!"       linux {toHex linux.out}"]
  if model.err != linux.err then
    d := d ++ [s!"  err: model {toHex model.err}", s!"       linux {toHex linux.err}"]
  if model.fin != linux.fin then
    d := d ++ [s!"  fin: model {repr model.fin}, linux {repr linux.fin}"]
  return d

/-! ## Main -/

def check (file : String) : IO UInt32 := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let results ← IO.ofExcept j.getArr?
  let mut failed := 0
  let mut compared := 0
  for t in cases do
    let some r := results.find? (fun r => match r.getObjValAs? String "name" with | .ok n => n == t.name | _ => false)
      | IO.println s!"{t.name}: no Linux result"; failed := failed + 1; continue
    let linux ← IO.ofExcept (parseObservation r)
    let model := (runAll t.code t.wi).map (·.1)
    let allowed := model.filterMap id |>.eraseDups
    if model.any (·.isNone) then
      IO.println s!"{t.name}: FAILED (model timeout)"; failed := failed + 1; continue
    match allowed.find? fun o => o.fin matches .unsupported _ | .wildAccess with
    | some o =>
      IO.println s!"{t.name}: not compared (model: {repr o.fin}; Linux: {repr linux.fin})"
      continue
    | none => pure ()
    compared := compared + 1
    if allowed.contains linux then
      IO.println s!"{t.name}: ok ({allowed.length} model observation(s), {(words linux.out).length} traced results)"
    else
      failed := failed + 1
      IO.println s!"{t.name}: DIFFERS"
      if let some m := allowed.head? then
        for l in diff m linux do IO.println l
        if !(words m.out).isEmpty || !(words linux.out).isEmpty then
          IO.println s!"  traced words: model {words m.out}"
          IO.println s!"                linux {words linux.out}"
  IO.println s!"{compared} compared, {failed} failed"
  return if failed = 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["cases"] =>
    IO.println (Json.arr (cases.map caseJson).toArray).pretty
    return 0
  | ["check", file] => check file
  | _ =>
    IO.eprintln "usage: envdiff cases | envdiff check FILE"
    return 2
