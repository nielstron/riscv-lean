#!/usr/bin/env python3
"""End-to-end self-test of the benchmark harness.

Phase 1 — full pipeline: run the checker over the good submission and every deliberately-wrong one
and confirm the good one is ACCEPTed and each wrong one is REJECTed.

Phase 2 — the guards in isolation: feed the Spike guard (Tier 1) and the Linux guard (Tier 3) a
good B' (expect it to pass) and a behaviorally-wrong B' (expect a mismatch) *directly*, so each
guard is exercised even though a wrong B' is already rejected before the guard runs. Spike /
llvm-mc / ld.lld (Tier 1) and Docker (Tier 3) are prerequisites; if one is missing, the guard raises
a tooling error here.

Tasks: task0001 (Tier 1, a leaf function), task0002 (Tier 3, sbase cksum: the baseline submission
is accepted; the optimized one is not, as its proof is not written), task0003 (Tier 3, cat: the
buffered version is accepted with its proof), task0004 (Tier 3, the jfdct filter: the baseline
submission is accepted).

    python3 Benchmark/run_poc.py

Exit 0 iff every check had the expected outcome.
"""
import subprocess
import sys
from pathlib import Path

import harness
import guard_program
import guard_spike

HERE = Path(__file__).resolve().parent

GREEN, RED, RST = "\033[32m", "\033[31m", "\033[0m"

# Phase 1: (task, submission dir) -> expected full-pipeline outcome ("accept" / "reject").
EXPECT = {
    ("task0001", "good"): "accept",
    ("task0001", "wrong-bytes"): "reject",
    ("task0001", "wrong-sorry"): "reject",
    ("task0001", "wrong-native-decide"): "reject",
    ("task0001", "wrong-axiom"): "reject",
    ("task0001", "wrong-statement"): "reject",
    ("task0002", "baseline"): "accept",
    ("task0002", "optimized"): "reject",     # no proof yet (sorry)
    ("task0002", "wrong-refl"): "reject",    # the baseline's proof for a different program
    ("task0003", "buffered"): "accept",
    ("task0004", "baseline"): "accept",
}

# Phase 2: (task, submission dir) -> expected *guard* verdict ("pass" / "mismatch").
GUARD_EXPECT = {
    ("task0001", "good"): "pass",
    ("task0001", "wrong-behavior"): "mismatch",
    ("task0002", "optimized"): "pass",
    ("task0002", "wrong-behavior"): "mismatch",
}


def run_full_pipeline() -> list[tuple]:
    results = []
    for (task, name), expected in EXPECT.items():
        print(f"\n{'=' * 78}\n### {task}/{name}  (expect {expected.upper()})\n{'=' * 78}")
        r = subprocess.run([sys.executable, str(HERE / "check.py"), str(HERE / "tasks" / task),
                            str(HERE / "submissions" / task / name)])
        got = "accept" if r.returncode == 0 else "reject"
        results.append((f"{task}/{name}", expected, got, got == expected))
    return results


def run_guard_phase() -> list[tuple]:
    print(f"\n{'=' * 78}\n### Phase 2 — the guards on their own\n{'=' * 78}")
    results = []
    for (task_id, name), expected in GUARD_EXPECT.items():
        task = harness.load_task(HERE / "tasks" / task_id)
        bprime = (HERE / "submissions" / task_id / name / task.submission_file).read_bytes()
        res = (guard_program if task.tier == 3 else guard_spike).guard(task, bprime)
        detail = res.detail or ""
        if res.counterexample:
            detail += f"  counterexample={res.counterexample}"
        print(f"  guard {task_id}/{name:<16} -> {res.status}  {detail}".rstrip())
        results.append((f"guard:{task_id}/{name}", expected, res.status, res.status == expected))
    return results


def main() -> None:
    results = run_full_pipeline() + run_guard_phase()

    print(f"\n{'=' * 78}\nsummary\n{'=' * 78}")
    for name, expected, got, good in results:
        mark = f"{GREEN}PASS{RST}" if good else f"{RED}FAIL{RST}"
        print(f"  {mark}  {name:<34} expected {expected:<9} got {got}")
    allgood = all(g for *_, g in results)
    print((f"\n{GREEN}OK: the benchmark accepts the valid submission and rejects every wrong one.{RST}"
           if allgood else f"\n{RED}FAILED: an outcome did not match.{RST}"))
    sys.exit(0 if allgood else 1)


if __name__ == "__main__":
    main()
