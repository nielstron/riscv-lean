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

Usage: `lake exe envdiff cases > cases.json`, `lake exe envdiff check linux.json`;
`lake exe envdiff check-file cases.json linux.json` takes the cases from `cases.json` instead.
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

/-- A case given as JSON, in the format `caseJson` writes, plus `fuel`. -/
def parseCase (j : Json) : Except String Case := do
  let entries ← (← j.getObjValAs? (Array Json) "tree").toList.mapM parseEntry
  let links ← (← j.getObjValAs? (Array Json) "links").toList.mapM fun g => do
    (← g.getArr?).toList.mapM parsePath
  let argv ← (← j.getObjValAs? (Array Json) "argv").toList.mapM fun a => do fromHex (← a.getStr?)
  let (code, elfData) ← match getHex j "elf" with
    | .ok e => pure ([], some ⟨e.toArray⟩)
    | .error _ => do
      unless (← j.getObjValAs? Nat "base") = codeBase do throw s!"code must be loaded at {codeBase}"
      pure (← getHex j "code", none)
  pure { name := ← j.getObjValAs? String "name", code, elfData,
         fuel := (j.getObjValAs? Nat "fuel").toOption.getD 100000000,
         wi := { initTree := { entries, links }, stdin := ← getHex j "stdin", argv } }

def readCases (file : String) : IO (List Case) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept ((← IO.ofExcept j.getArr?).toList.mapM parseCase)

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

/-! ## Replaying Linux's system calls

Under qemu, `run.py` also records the system calls the program made on Linux and their results.
The model must be able to make the same calls with the same results, in the same order, and end
with the same observation: a stronger check than the observation alone, since a wrong result can
leave no trace in the output. -/

/-- A system call the model made: its number, its result (`a0`, signed; `none` if the call ended
the run), the choice position and the number of menus offered before it. -/
structure Call where
  nr : Nat
  ret : Option Int
  pos : Nat
  picksBefore : Nat

/-- qemu's names of the modeled system calls -/
def callNames : List (String × Nat) := open LinuxAbi in [
  ("openat", SYS_openat), ("close", SYS_close), ("read", SYS_read), ("write", SYS_write),
  ("readv", SYS_readv), ("writev", SYS_writev), ("pread64", SYS_pread64),
  ("pwrite64", SYS_pwrite64), ("lseek", SYS_lseek), ("getdents64", SYS_getdents64),
  ("mkdirat", SYS_mkdirat), ("unlinkat", SYS_unlinkat), ("renameat2", SYS_renameat2),
  ("linkat", SYS_linkat), ("symlinkat", SYS_symlinkat), ("readlinkat", SYS_readlinkat),
  ("newfstatat", SYS_newfstatat), ("fstat", SYS_fstat), ("truncate", SYS_truncate),
  ("chdir", SYS_chdir), ("fchmodat", SYS_fchmodat), ("umask", SYS_umask), ("ioctl", SYS_ioctl),
  ("brk", SYS_brk), ("mmap", SYS_mmap), ("munmap", SYS_munmap),
  ("set_tid_address", SYS_set_tid_address), ("fcntl", SYS_fcntl), ("getpid", SYS_getpid),
  ("gettid", SYS_gettid), ("exit", SYS_exit), ("exit_group", SYS_exit_group),
  ("mprotect", SYS_mprotect), ("ppoll", SYS_ppoll), ("rt_sigaction", SYS_rt_sigaction),
  ("rt_sigprocmask", SYS_rt_sigprocmask), ("sigaltstack", SYS_sigaltstack),
  ("sched_getaffinity", SYS_sched_getaffinity)]

def callName (nr : Nat) : String := ((callNames.find? (·.2 == nr)).map (·.1)).getD s!"#{nr}"

/-- Linux's calls: name and result (`none`: an address, or no return) -/
def parseCalls (j : Json) : Except String (Option (List (String × Option Int))) := do
  match j.getObjVal? "calls" with
  | .error _ | .ok .null => return none
  | .ok a =>
    some <$> (← a.getArr?).toList.mapM fun c => do
      let c ← c.getArr?
      let n ← c[0]!.getStr?
      let r := match c[1]!.getInt? with | .ok v => some v | .error _ => none
      return (n, r)

/-- Does the model's call match Linux's? Results that qemu prints as addresses are not compared. -/
def callMatches (m : Call) (l : String × Option Int) : Bool :=
  callName m.nr == l.1 && (l.2.isNone || m.ret.isNone || m.ret == l.2)

/-- the index of the first call that does not match (the length of the shorter list if all do) -/
def firstMismatch (m : Array Call) (l : List (String × Option Int)) : Nat :=
  ((m.toList.zip l).takeWhile fun (a, b) => callMatches a b).length

/-- Calls whose result `v > 0` is given by a plain choice `k` (not a menu) taken first in the
call, and is `v` when `k = v - 1`: the process id (`tid`), the length of a read from stdin
(`Sys.read`), both `1 + k % m`, and the mask size of `sched_getaffinity` (`8 * (k / 8 % m + 1)`
for a multiple of 8). -/
def plainChoiceCalls : List Nat :=
  [LinuxAbi.SYS_set_tid_address, LinuxAbi.SYS_getpid, LinuxAbi.SYS_gettid, LinuxAbi.SYS_read,
   LinuxAbi.SYS_sched_getaffinity]

/-- `runIO` (`Run.lean`), also logging the system calls. `replay` checks that it ends as `runIO`
does.

Guided by Linux's calls `guide`: when the `k`-th call is one of `plainChoiceCalls` and its result
differs from Linux's `k`-th result `v > 0`, the call is run again with its first choice set to
`v - 1`, and kept if it then gives `v`. Every choice set this way is returned, so the run is the
model's run under those choices (each choice position is taken once). This sets every stdin read
length within one run, where a search would need a run per read. -/
def runLog (guide : Array (String × Option Int)) :
    Nat → RV64.User.State → World → Choices → Nat → Mem → Array Call → List (Nat × Nat) →
      RunResult × Array Call × List (Nat × Nat)
  | 0, _, _, _, _, _, log, set => (.timeout, log, set)
  | fuel + 1, s, w, c, pos, M, log, set =>
    if let some why := wild w.regions s then (.done w .wildAccess why, log, set) else
    match RV64.User.step s with
    | .ok s' =>
      let M' := record s s' M
      runLog guide fuel { s' with mem := M'.read } w c pos M' log set
    | .error .ecall =>
      let nr := (s.getX 17).toNat
      let call (ret) := { nr, ret, pos, picksBefore := w.picks.length : Call }
      let sys0 : Sys := ⟨s, w, pos, M⟩
      let run (c : Choices) := ((doSyscall.run c).run).run sys0
      let ret (r : Except (Finish × String) Unit × Sys) : Option Int :=
        match r with | (.ok (), sys) => some (sys.m.getX 10).toInt | _ => none
      let r0 := run c
      let (r, set) := Id.run do
        if !plainChoiceCalls.contains nr then return (r0, set)
        let some (name, some v) := guide[log.size]? | return (r0, set)
        if name != callName nr || v ≤ 0 || ret r0 == some v then return (r0, set)
        let k := (v - 1).toNat
        let r1 := run ⟨fun p => if p = pos then k else c.next p⟩
        if ret r1 == some v then return (r1, (pos, k) :: set) else return (r0, set)
      match r with
      | (.ok (), sys) =>
        runLog guide fuel sys.m sys.w c sys.pos sys.mem (log.push (call (some (sys.m.getX 10).toInt))) set
      | (.error (f, why), sys) => (.done sys.w f why, log.push (call none), set)
    | .error .ebreak => (.done w (w.fault .SIGTRAP) "ebreak", log, set)
    | .error .misalignedAtomic => (.done w (w.fault .SIGBUS) "misaligned atomic", log, set)
    | .error .illegal =>
      match RV64.User.fetch s with
      | some (.csr _ _ _ _ csr, _) =>
        if externalCsr csr then (.done w (.unsupported (csrCode csr)) "external CSR", log, set)
        else (.done w (w.fault .SIGILL) "illegal instruction", log, set)
      | _ => (.done w (w.fault .SIGILL) "illegal instruction", log, set)

/-- `runImage`, logging the system calls, guided by Linux's calls (`runLog`) -/
def runImageLog (P : Image) (wi : WorldInput) (guide : Array (String × Option Int)) (c : Choices)
    (n : Nat) : RunResult × Array Call × List (Nat × Nat) :=
  let s := entryState P wi c
  let M : Mem := { base := s.mem,
                   baseRanges := P.segments.map (fun (lo, bs, _) => (lo, lo + bs.size)) ++
                     [((s.getX 2).toNat, stackTop)] }
  runLog guide n s (initWorld P wi) c entryChoices M #[] []

/-- Choices under which the model makes Linux's calls and ends with Linux's observation. As
`search`, guided by the first call that differs: a menu offered before it is changed (latest
first), and a change is followed only if more calls then match. The process id and the length of a
stdin read are plain choices, not menus: each run sets them to Linux's values as it goes
(`runLog`); when such a call still differs, its choice is set here (`plainChoiceCalls`). -/
partial def replay (img : Image) (wi : WorldInput) (fuel : Nat) (linux : Observation)
    (calls : List (String × Option Int)) (budget : IO.Ref Nat)
    (seen : IO.Ref (Std.HashSet (List (Nat × Nat)))) (assign : List (Nat × Nat))
    (progress : Nat := 0) : IO (Except (Nat × Array Call) Unit) := do
  let key := assign.mergeSort (fun a b => a.1 ≤ b.1)
  if (← seen.get).contains key then return .error (0, #[])
  seen.modify (·.insert key)
  if (← budget.get) = 0 then return .error (0, #[])
  budget.modify (· - 1)
  let (r, log, set) := runImageLog img wi calls.toArray (choicesOf assign) fuel
  -- the choices the guide set come first: `choicesOf` takes the first entry for a position
  let assign := set ++ assign
  let c := choicesOf assign
  let d := firstMismatch log calls
  let same := d = log.size && d = calls.length
  if same && Observe r == some linux then
    -- the logging copy must agree with the model's own loop
    if Observe (runImage img wi c fuel) != Observe r then
      throw (IO.userError "runLog and runIO disagree")
    return .ok ()
  if assign ≠ [] && d ≤ progress && !same then return .error (d, log)
  let mut best : Nat × Array Call := (d, log)
  -- a result given by a plain choice
  if h : d < log.size then
    if plainChoiceCalls.contains log[d].nr then
      if let some (_, some v) := calls[d]? then
        if v > 0 && !(assign.any (·.1 == log[d].pos)) then
          let one := assign ++ [(log[d].pos, (v - 1).toNat)]
          -- first try also setting every later plain choice that sits at the same index in both
          -- logs (a loop of reads), which saves one run per read; then this one alone
          let later := ((List.range log.size).drop (d + 1)).filterMap fun k =>
            match log[k]?, calls[k]? with
            | some m, some (n, some w) =>
              if plainChoiceCalls.contains m.nr && callName m.nr == n && w > 0 &&
                  !(assign.any (·.1 == m.pos)) then some (m.pos, (w - 1).toNat) else none
            | _, _ => none
          for a in (if later = [] then [one] else [one ++ later, one]) do
            match ← replay img wi fuel linux calls budget seen a d with
            | .ok () => return .ok ()
            | .error e => if e.1 > best.1 then best := e
  -- menus offered before the first differing call returned (or all, if every call matched)
  let limit : Option Nat := (log[d + 1]?).map (·.picksBefore)
  let picks := w_picks r
  let n := picks.length
  let cands := (picks.zipIdx.filter fun ((pos, len, _, _), i) =>
    -- `picks` is latest first: index i is the (n - 1 - i)-th menu offered
    len > 1 && (limit.all fun k => decide (n - 1 - i < k)) && !(assign.any (·.1 == pos))).map (·.1)
  for (pos, len, _, _) in cands do
    for v in (List.range len).drop 1 do
      match ← replay img wi fuel linux calls budget seen (assign ++ [(pos, v)]) d with
      | .ok () => return .ok ()
      | .error e => if e.1 > best.1 then best := e
  return .error best
where
  w_picks : RunResult → List (Nat × Nat × Nat × Nat)
    | .done w _ _ => w.picks
    | .timeout => []

/-! ## Main -/

def check (cases : List Case) (file : String) : IO UInt32 := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let results ← IO.ofExcept j.getArr?
  let mut failed := 0
  let mut compared := 0
  for t in cases do
    (← IO.getStdout).flush
    unless t.onLinux do
      IO.println s!"{t.name}: model only (its configuration is not set up on Linux)"; continue
    let some r := results.find? (fun r => match r.getObjValAs? String "name" with | .ok n => n == t.name | _ => false)
      | IO.println s!"{t.name}: no Linux result"; failed := failed + 1; continue
    let linux ← IO.ofExcept (parseObservation r)
    if t.qemuDeviates && (← IO.ofExcept (parseCalls r)).isSome then
      IO.println s!"{t.name}: not compared under qemu-user (it deviates from Linux here; see scripts/linuxvm)"
      continue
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
      continue
    -- the system calls, when Linux's were recorded
    if let some calls ← IO.ofExcept (parseCalls r) then
      let budget ← IO.mkRef searchBudget
      match ← replay (← t.image) t.wi t.fuel linux calls budget (← IO.mkRef {}) [] with
      | .ok () =>
        IO.println s!"{t.name}: calls replayed ({calls.length} calls, {searchBudget - (← budget.get)} runs)"
      | .error (d, log) =>
        failed := failed + 1
        IO.println s!"{t.name}: CALLS DIFFER at call {d + 1}{if (← budget.get) = 0 then " (search budget exhausted)" else ""}"
        let fmtRet (o : Option Int) := match o with | some v => toString v | none => "-"
        for i in [d - min d 3 : min (d + 2) (max log.size calls.length)] do
          let m := (log[i]?).map fun c => s!"{callName c.nr} = {fmtRet c.ret}"
          let l := (calls[i]?).map fun (n, r) => s!"{n} = {fmtRet r}"
          IO.println s!"  {i + 1}: model {m.getD "<none>"}   linux {l.getD "<none>"}"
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
  -- cases from a file instead of `EnvCases` (the benchmark's program guard writes them)
  | ["check-file", casesFile, file] => check (← readCases casesFile) file
  | _ =>
    IO.eprintln ("usage: envdiff cases [--random SEED N] | envdiff check FILE [--random SEED N]" ++
      " | envdiff check-file CASES FILE")
    return 2
