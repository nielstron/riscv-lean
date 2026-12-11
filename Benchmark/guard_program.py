#!/usr/bin/env python3
"""Linux guard for whole-program (Tier-3) tasks (benchmark side).

The checker's last gate for Tier 3, run only after the kernel and axiom gates pass. The proof is
checked against the Lean model (`RISCV/User/Env`), so it cannot catch a bug in that model. This
gate runs the actual programs on Linux and checks two things on every input:

  1. **B' does what B does on Linux.** ``B`` and ``B'`` run under ``qemu-riscv64`` on Linux, each
     in a fresh directory on a tmpfs holding the input's file tree, with the input's argv and
     stdin. Their observations (file tree, stdout, stderr, exit status) must be equal. Tasks are
     curated so that ``B``'s observation does not depend on the OS's choices, so a difference is a
     counterexample to ``B' ≡ B``.
  2. **The model covers what Linux did.** Each Linux run, of ``B`` and of ``B'``, must be a run of
     the model: under some resolution of the model's choices it makes the same system calls with
     the same results, in order, and ends with the same observation (``envdiff check-file``, the
     tool of ``scripts/linuxdiff``). A failure here means the model the proof was checked against
     does not describe this program on Linux, so the proof says nothing about it.

Inputs are the task's public ones plus a hidden set generated fresh each run from a seed (files
with random contents and sizes around buffer boundaries, argv naming them, missing names and
``-``, random stdin), so a submission cannot be tuned to the public inputs.

Prerequisites: a running Docker daemon (the image of ``scripts/linuxdiff``, with qemu-riscv64, is
built on first use) and the Lean toolchain (``lake build envdiff``).

    python3 Benchmark/guard_program.py <task_dir> <Bprime.elf> [--hidden N] [--seed S]

Exit: 0 = pass, 1 = mismatch, 2 = tooling error.
"""
from __future__ import annotations

import argparse
import json
import os
import random
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

import harness

REPO = Path(__file__).resolve().parent.parent
LINUXDIFF = REPO / "scripts" / "linuxdiff"
IMAGE = "riscv-env-linuxdiff"


class GuardError(Exception):
    """A tool needed by the guard is missing or failed (not a verdict on the submission)."""


@dataclass
class GuardResult:
    status: str                 # "pass" | "mismatch" | "model"
    n_public: int
    n_hidden: int
    seed: int
    detail: str = ""
    counterexample: str = ""

    @property
    def n_inputs(self) -> int:
        return self.n_public + self.n_hidden


# --- inputs ----------------------------------------------------------------------------------------

def _bytes(spec: dict, rng_key: str = "random") -> bytes:
    if "text" in spec:
        return spec["text"].encode()
    if "hex" in spec:
        return bytes.fromhex(spec["hex"])
    if rng_key in spec:
        return random.Random(spec.get("seed", 0)).randbytes(spec[rng_key])
    return b""


def to_case(name: str, inp: dict, prog: bytes, fuel: int, kind: str = "elf") -> dict:
    """An input of task.json as a case of `envdiff` / `scripts/linuxdiff/run.py` (all hex), for the
    program ``prog``: an executable (``kind`` "elf") or machine code loaded at 0x10000 ("code")."""
    tree = [{"path": [], "kind": "dir", "perm": 0o755}]
    for e in inp.get("tree", []):
        path = [n.encode().hex() for n in e["path"].split("/")]
        if e["kind"] == "dir":
            tree.append({"path": path, "kind": "dir", "perm": e.get("perm", 0o755)})
        elif e["kind"] == "file":
            tree.append({"path": path, "kind": "file", "perm": e.get("perm", 0o644),
                         "data": _bytes(e).hex()})
        else:
            tree.append({"path": path, "kind": "symlink", "target": e["target"].encode().hex()})
    if "stdin" in inp:
        stdin = inp["stdin"].encode()
    elif "stdin_hex" in inp:
        stdin = bytes.fromhex(inp["stdin_hex"])
    else:
        stdin = _bytes({"random": inp.get("stdin_random", 0), "seed": inp.get("seed", 0)})
    progj = {"elf": prog.hex()} if kind == "elf" else {"code": prog.hex(), "base": 0x10000}
    return {"name": name, **progj, "fuel": fuel,
            "argv": [a.encode().hex() for a in inp.get("argv", [])],
            "stdin": stdin.hex(), "tree": tree, "links": []}


def hidden_inputs(task: harness.Task, n: int, seed: int) -> list[dict]:
    """``n`` inputs for a filter over files and stdin: up to ``max_files`` files of random bytes,
    sizes biased to the edges of common buffer sizes; argv names a random selection of them, maybe
    a missing name and ``-``; random stdin."""
    rng = random.Random(seed)
    spec = task.hidden
    max_files, max_bytes, max_stdin = spec.get("max_files", 3), spec.get("max_bytes", 4096), spec.get("max_stdin", 1024)
    edges = [0, 1, 7, 8, 9, 15, 16, 17, 63, 64, 65, 1023, 1024, 1025, 4095, 4096, 4097, 16383, 16384, 16385]

    def size(limit):
        if rng.random() < 0.5:
            return rng.choice([e for e in edges if e <= limit] or [0])
        return rng.randint(0, limit)

    prog = (task.public_inputs[0].get("argv") or ["prog"])[0] if task.public_inputs else "prog"
    out = []
    for i in range(n):
        names = [f"f{k}" for k in range(rng.randint(0, max_files))]
        tree = [{"path": f, "kind": "file", "hex": rng.randbytes(size(max_bytes)).hex()} for f in names]
        args = rng.sample(names, rng.randint(0, len(names)))
        if rng.random() < 0.2:
            args.insert(rng.randint(0, len(args)), "missing")
        if rng.random() < 0.2:
            args.insert(rng.randint(0, len(args)), "-")
        out.append({"name": f"hidden{i}", "argv": [prog] + args, "tree": tree,
                    "stdin_hex": rng.randbytes(size(max_stdin)).hex()})
    return out


# --- running ---------------------------------------------------------------------------------------

def _run(cmd: list[str], **kw) -> subprocess.CompletedProcess:
    try:
        return subprocess.run(cmd, capture_output=True, **kw)
    except FileNotFoundError as e:
        raise GuardError(f"tool not found: {cmd[0]} ({e})")


def _lake() -> str:
    for cand in (os.environ.get("LAKE"), str(Path.home() / ".elan/bin/lake")):
        if cand and Path(cand).exists():
            return cand
    return "lake"


def prepare() -> Path:
    """Build envdiff and the Linux image; return the envdiff executable."""
    r = _run([_lake(), "build", "envdiff"], cwd=REPO, text=True)
    if r.returncode != 0:
        raise GuardError(f"lake build envdiff failed:\n{r.stdout[-1500:]}{r.stderr[-1500:]}")
    if _run(["docker", "info"]).returncode != 0:
        raise GuardError("the Docker daemon is not reachable")
    r = _run(["docker", "build", "-q", "-t", IMAGE, str(LINUXDIFF)], text=True)
    if r.returncode != 0:
        raise GuardError(f"docker build of {IMAGE} failed:\n{r.stderr[-1500:]}")
    return REPO / ".lake" / "build" / "bin" / "envdiff"


def run_linux(cases: list[dict], workdir: Path) -> dict[str, dict]:
    """Run the cases on Linux (tmpfs) under qemu-riscv64; the observation of each, by name."""
    (workdir / "cases.json").write_text(json.dumps(cases))
    with open(workdir / "cases.json", "rb") as f:
        r = subprocess.run(["docker", "run", "--rm", "-i", "--ulimit", "core=0", "--tmpfs", "/sandbox:exec,mode=0755", IMAGE],
                           stdin=f, capture_output=True)
    if r.returncode != 0:
        raise GuardError(f"the Linux run failed:\n{r.stderr.decode(errors='replace')[-1500:]}")
    (workdir / "linux.json").write_bytes(r.stdout)
    return {o["name"]: o for o in json.loads(r.stdout)}


OBSERVED = ("out", "err", "fin", "tree", "links")


def describe(o: dict) -> str:
    out, err = bytes.fromhex(o["out"]), bytes.fromhex(o["err"])
    return f"stdout {out[:200]!r}, stderr {err[:200]!r}, {o['fin']}"


def show_input(inp: dict) -> str:
    files = ", ".join(f"{e['path']} ({e['kind']})" for e in inp.get("tree", []))
    stdin = inp["stdin"].encode() if "stdin" in inp else bytes.fromhex(inp.get("stdin_hex", ""))
    return f"argv {inp.get('argv')}, files [{files}], stdin {len(stdin)} bytes {stdin[:40]!r}"


def guard(task: harness.Task, submission: bytes, hidden: int | None = None,
          seed: int | None = None, keep: bool = False) -> GuardResult:
    if task.tier != 3:
        raise GuardError("the program guard runs whole-program tasks")
    hidden = int(os.environ.get("BENCH_GUARD_HIDDEN", "16")) if hidden is None else hidden
    seed = random.SystemRandom().randrange(2 ** 32) if seed is None else seed
    envdiff = prepare()
    inputs = [(f"public-{i['name']}", i) for i in task.public_inputs] + \
             [(i["name"], i) for i in hidden_inputs(task, hidden, seed)]
    cases = []
    for name, inp in inputs:
        cases.append(to_case(f"B-{name}", inp, task.baseline, task.fuel, task.kind))
        cases.append(to_case(f"Bp-{name}", inp, submission, task.fuel, task.kind))
    res = GuardResult("pass", len(task.public_inputs), hidden, seed)
    workdir = Path(tempfile.mkdtemp(prefix="bench-guard-"))
    linux = run_linux(cases, workdir)

    # 1. B and B' on Linux
    for name, inp in inputs:
        b, bp = linux.get(f"B-{name}"), linux.get(f"Bp-{name}")
        if b is None or bp is None:
            raise GuardError(f"no Linux result for {name}")
        diff = [k for k in OBSERVED if b[k] != bp[k]]
        if diff:
            res.status = "mismatch"
            res.detail = (f"on Linux, input {name}: {', '.join(diff)} differ\n"
                          f"        B : {describe(b)}\n        B': {describe(bp)}")
            res.counterexample = show_input(inp)
            return res

    # 2. the model covers Linux's runs of B and of B'
    r = _run([str(envdiff), "check-file", str(workdir / "cases.json"), str(workdir / "linux.json")],
             cwd=REPO, text=True)
    lines = r.stdout.splitlines()
    bad = [l for l in lines if "FAILED" in l or "DIFFERS" in l or "CALLS DIFFER" in l
           or "not compared" in l or "no Linux result" in l]
    if r.returncode != 0 or bad:
        res.status = "model"
        res.detail = "the model does not cover Linux's run:\n        " + "\n        ".join(
            (bad or lines[-5:])[:8])
    if not keep:
        import shutil
        shutil.rmtree(workdir, ignore_errors=True)
    else:
        res.detail += f"\n    work directory: {workdir}"
    return res


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("task_dir")
    ap.add_argument("bprime", help="the program B' (a static riscv64 executable, or machine code "
                    "for a task of kind \"code\")")
    ap.add_argument("--hidden", type=int, default=None, help="number of hidden inputs (default 16)")
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--keep", action="store_true", help="keep the work directory")
    args = ap.parse_args()
    task = harness.load_task(args.task_dir)
    try:
        g = guard(task, Path(args.bprime).read_bytes(), args.hidden, args.seed, args.keep)
    except GuardError as e:
        print(f"ERROR  {e}")
        sys.exit(2)
    print(f"{g.status}: {g.n_inputs} inputs ({g.n_public} public + {g.n_hidden} hidden, seed {g.seed})")
    if g.detail:
        print(f"    {g.detail}")
    if g.counterexample:
        print(f"    input: {g.counterexample}")
    sys.exit(0 if g.status == "pass" else 1)


if __name__ == "__main__":
    main()
