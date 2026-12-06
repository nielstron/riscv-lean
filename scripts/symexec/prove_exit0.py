#!/usr/bin/env python3
"""Generate a Tier-3 proof that a submission may replace a task's baseline, for programs that exit
0 on every input without reading or writing anything (`RISCV/User/Env/SymExec`).

    python3 scripts/symexec/prove_exit0.py TASK_DIR SUBMISSION_ELF OUT_PROOF_LEAN [--segment N]

For each of the two executables it runs the symbolic executor (emit.lean) and writes a proof that
the executable exits 0 (assemble.py): the run is cut into segments of N steps (default 100),
each checked by `decide +kernel`. It then adds the proof that the obligation's hex is the chunked
file (mkhex.py) and concludes with `obligation_of_fixed`. The SymExec library is inlined (the
checker's header imports only `RISCV.User.Env.Task`).

Fails, with the executor's report, if a run does not have the shape the proof handles: musl's
start-up up to the program-name loop, the loop, `set_tid_address`, then straight to
`exit_group(0)`.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
LIB = REPO / "RISCV/User/Env/SymExec"
LAKE = str(Path.home() / ".elan/bin/lake")


def chunks(data: bytes) -> str:
    cs = [int.from_bytes(data[i:i + 256], "little") for i in range(0, len(data), 256)]
    return "def cs : List Nat :=\n  [" + ",\n   ".join(hex(c) for c in cs) + f"]\ndef csSize : Nat := {len(data)}\n"


def bundle() -> str:
    """The SymExec library as one text, in dependency order, without imports."""
    mods = {p.stem: p.read_text() for p in LIB.glob("*.lean")}
    deps = {m: [d.split(".")[-1] for d in re.findall(r"^import (RISCV\.User\.Env\.SymExec\.\w+)", t, re.M)]
            for m, t in mods.items()}
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            visit(d)
        order.append(m)
    for m in ("Exit", "Hex"):
        visit(m)
    return "\n".join(f"-- ===== SymExec/{m}.lean =====\n" + re.sub(r"^import .*\n", "", mods[m], flags=re.M)
                     for m in order)


def run_proof(elf: Path, ns: str, segment: int, work: Path) -> str:
    """The proof, in namespace `ns`, that `elf` exits 0."""
    work.mkdir(parents=True, exist_ok=True)
    (work / f"{ns}_elf.lean").write_text(chunks(elf.read_bytes()))
    gen = work / f"{ns}_gen.lean"
    gen.write_text("import RISCV.User.Env.SymExec.Exit\n" + chunks(elf.read_bytes()) +
                   (HERE / "emit.lean").read_text().replace("SEGMENT", str(segment)))
    r = subprocess.run([LAKE, "env", "lean", str(gen)], cwd=REPO, capture_output=True, text=True)
    out = r.stdout + r.stderr
    (work / f"{ns}_out.txt").write_text(out)
    report = [l for l in out.splitlines() if l.startswith(("first stop", "loop ok", "to the", "call:", "exit:"))]
    ok = (r.returncode == 0 and "loop ok: true" in out and out.count("(some ecall)") == 2
          and "0x0000000000000060#64" in out and "0x000000000000005e#64" in out)
    if not ok:
        sys.exit(f"{elf}: the run does not have the shape this proof handles:\n  " +
                 "\n  ".join(report or out.splitlines()[-20:]))
    return subprocess.run([sys.executable, str(HERE / "assemble.py"), str(work / f"{ns}_elf.lean"),
                           str(work / f"{ns}_out.txt"), ns],
                          capture_output=True, text=True, check=True).stdout


def hex_proof(elf: Path, name: str, ns: str) -> str:
    return subprocess.run([sys.executable, str(HERE / "mkhex.py"), str(elf), name, ns, "8"],
                          capture_output=True, text=True, check=True).stdout


def pieces(elf: Path) -> tuple[str, str]:
    h = elf.read_bytes().hex()
    ps = [h[i:i + 128] for i in range(0, len(h), 128)]
    return ps[0], ",\n    ".join(f'"{p}"' for p in ps[1:])


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("task_dir", type=Path)
    ap.add_argument("submission", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--segment", type=int, default=100,
                    help="steps per kernel-checked segment (the kernel's memory grows with it)")
    a = ap.parse_args()
    meta = json.loads((a.task_dir / "task.json").read_text())
    base_elf = a.task_dir / meta["baseline"]
    tns = meta["namespace"]
    work = REPO / ".lake" / "symexec-gen" / meta["id"]
    base = run_proof(base_elf, "BaseRun", a.segment, work)
    sub = run_proof(a.submission, "SubRun", a.segment, work)
    b0, brest = pieces(base_elf)
    s0, srest = pieces(a.submission)
    tail = f'''namespace {tns}
open RV64.User RV64.User.Env RV64.User.Env.SymExec

-- The obligation's executables are the chunked files the run proofs are about.
{hex_proof(base_elf, "base", "BaseRun")}
{hex_proof(a.submission, "sub", "SubRun")}
def baseRest : List String :=
  [{brest}]

def subRest : List String :=
  [{srest}]

theorem baseEq : baseline = Image.ofElfChunks BaseRun.cs BaseRun.csSize :=
  ofElfHex_chunks (p := "{b0}") (qs := baseRest) rfl baseHc

theorem subEq : submission = Image.ofElfChunks SubRun.cs SubRun.csSize :=
  ofElfHex_chunks (p := "{s0}") (qs := subRest) rfl subHc

theorem initWorld_os' (A B : Image) (wi : WorldInput) : (initWorld A wi).os = (initWorld B wi).os := rfl
theorem initWorld_out' (A : Image) (wi : WorldInput) : (initWorld A wi).out = [] := rfl
theorem initWorld_err' (A : Image) (wi : WorldInput) : (initWorld A wi).err = [] := rfl

/-- Both programs exit 0 on every valid input, writing nothing and leaving the file tree as it was,
whatever the environment chooses: the submission's one observation is the baseline's. -/
theorem solution : Obligation := by
  unfold Obligation
  rw [baseEq, subEq]
  apply obligation_of_fixed
  intro wi hv _
  refine ⟨⟨view (initWorld (Image.ofElfChunks BaseRun.cs BaseRun.csSize) wi).os, [], [], .exit 0⟩,
    ?_, fun c => ?_⟩
  · obtain ⟨k, wd, e, hos, hout, herr⟩ := BaseRun.exits wi hv ⟨fun _ => 0⟩
    refine ⟨⟨fun _ => 0⟩, k, ?_⟩
    rw [e]; simp only [Observe, hos, hout, herr, initWorld_out', initWorld_err']
  · obtain ⟨k, wd, e, hos, hout, herr⟩ := SubRun.exits wi hv c
    refine ⟨k, ?_⟩
    rw [e]; simp only [Observe, hos, hout, herr, initWorld_out', initWorld_err']
    rw [initWorld_os' (Image.ofElfChunks SubRun.cs SubRun.csSize)
      (Image.ofElfChunks BaseRun.cs BaseRun.csSize)]

end {tns}
'''
    head = f'''/-
Generated by scripts/symexec/prove_exit0.py for {meta["id"]}. Part 1 is the symbolic executor for
RV64 machine code with its soundness proof (RISCV/User/Env/SymExec, proved once for every program);
part 2 checks, by running the executor in the kernel, that each executable exits 0 on every valid
input; part 3 relates the obligation's hex to the chunked files and applies `obligation_of_fixed`.
-/

-- ===== part 1: the symbolic executor =====
'''
    a.out.write_text(head + bundle() + "\n-- ===== part 2: the runs =====\n" + base + "\n" + sub +
                     "\n-- ===== part 3 =====\n" + tail)
    print(f"wrote {a.out} ({a.out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
