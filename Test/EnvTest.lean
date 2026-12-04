import Test.EnvCases

/-!
End-to-end test of the environment model: run the freestanding programs of `Test/env/*.s` with
`runIO` under several choice streams; check that every stream finishes and, where the case fixes an
observation, that every stream gives it. (Other cases may legitimately differ between streams,
e.g. `unlink` of a directory, for which SibylFS allows both `EISDIR` and `EPERM`.)

Usage: `lake exe envtest`
-/

def main : IO UInt32 := do
  let mut failed := false
  for t in cases do
    let rs := runAll t.code t.wi
    let mut ok := true
    for (o, why) in rs do
      let want := t.expect.orElse fun _ => o
      if o.isNone || o != want then
        ok := false
        IO.eprintln s!"{t.name}: got {repr o} ({why})\n  expected {repr want}"
        break
    IO.println s!"{t.name}: {if ok then "ok" else "FAILED"} ({rs.length} choice streams)"
    failed := failed || !ok
  return if failed then 1 else 0
