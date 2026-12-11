#!/usr/bin/env python3
"""Development build of the proof modules of task0011/patched, one by one.

    python3 -u dev.py [Module ...] [--only]

Compiles the modules of the relational library (`submissions/common/rel/`) and of `proof/` (in the
order of `make_proof.MODULES`, or from the first one named on) with `lean -o` into `.work/olean`,
so that each module can import the ones before it by name. `make_proof.py` bundles them into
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
OUT = SUB / ".work/olean"


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    names = [a for a in sys.argv[1:] if not a.startswith("-")]
    only = "--only" in sys.argv
    start = 0
    if names:
        start = min(i for i, (m, _) in enumerate(MODULES) if m in names)
    env = dict(os.environ)
    base = subprocess.run([LAKE, "env", "printenv", "LEAN_PATH"], cwd=REPO, capture_output=True,
                          text=True).stdout.strip()
    env["LEAN_PATH"] = f"{OUT}:{base}"
    lean = subprocess.run([LAKE, "env", "which", "lean"], cwd=REPO, capture_output=True,
                          text=True).stdout.strip()
    todo = [MODULES[start]] if only else MODULES[start:]
    print(f"dev build of {len(todo)} modules into {OUT}", flush=True)
    for k, (mod, f) in enumerate(todo):
        t = time.time()
        print(f"[{k + 1}/{len(todo)}] {mod} ({f}) ...", flush=True)
        r = subprocess.run([lean, "-DmaxHeartbeats=4000000", "-Dlinter.unusedSimpArgs=false", "-Dlinter.unusedVariables=false", "-o", str(OUT / f"{mod}.olean"), str(f)],
                           cwd=REPO, env=env, capture_output=True, text=True)
        out = (r.stdout + r.stderr).strip()
        if out:
            print(out[:20000] + ("\n[...]" if len(out) > 20000 else ""), flush=True)
        print(f"    {mod}: {'ok' if r.returncode == 0 else 'FAILED'} in {time.time() - t:.0f}s", flush=True)
        if r.returncode != 0:
            print(f"SUMMARY: FAILED at {mod}")
            sys.exit(1)
    print(f"SUMMARY: {len(todo)} modules ok")


if __name__ == "__main__":
    main()
