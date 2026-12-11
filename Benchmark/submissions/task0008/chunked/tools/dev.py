#!/usr/bin/env python3
"""Development build of the proof modules of task0008/chunked, one by one.

    python3 dev.py [Module ...]

Compiles the modules of `proof/` (in the order of `make_proof.MODULES`, or just the ones named
and everything after the first named) with `lake env lean -o`, into `.work/olean`, so that each
module can import the ones before it by name (`T8Status`, ...). `make_proof.py` bundles them into
`proof.lean` for `check.py`.
"""
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SUB = HERE.parent
REPO = SUB.parents[3]
sys.path.insert(0, str(HERE))
from make_proof import MODULES  # noqa: E402

LAKE = str(Path.home() / ".elan/bin/lake")
LEAN = str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.32.2/bin/lean")
OUT = SUB / ".work/olean"


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    only = "--only" in sys.argv
    names = [a for a in sys.argv[1:] if not a.startswith("--")]
    start = 0
    if names:
        start = min(i for i, (m, _) in enumerate(MODULES) if m in names)
    env = dict(os.environ)
    base = subprocess.run([LAKE, "env", "printenv", "LEAN_PATH"], cwd=REPO, capture_output=True,
                          text=True).stdout.strip()
    env["LEAN_PATH"] = f"{OUT}:{base}"
    todo = [m for m in MODULES if m[0] in names] if only else MODULES[start:]
    print(f"dev build of {len(todo)} modules into {OUT}", flush=True)
    for k, (mod, f) in enumerate(todo):
        t = time.time()
        print(f"[{k + 1}/{len(todo)}] {mod} ({f}) ...", flush=True)
        r = subprocess.run([LEAN, "-o", str(OUT / f"{mod}.olean"), str(SUB / "proof" / f)],
                           cwd=REPO, env=env, capture_output=True, text=True)
        out = (r.stdout + r.stderr).strip()
        if out:
            print(out[:12000] + ("\n[...]" if len(out) > 12000 else ""), flush=True)
        print(f"    {mod}: {'ok' if r.returncode == 0 else 'FAILED'} in {time.time() - t:.0f}s", flush=True)
        if r.returncode != 0:
            print(f"SUMMARY: FAILED at {mod}")
            sys.exit(1)
    print(f"SUMMARY: {len(todo)} modules ok")


if __name__ == "__main__":
    main()
