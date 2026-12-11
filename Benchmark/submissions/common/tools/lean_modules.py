#!/usr/bin/env python3
"""Shared build helpers for the proofs of Benchmark/submissions/*: the module list of the shared
library (`common/lean`), a development build of modules into an olean directory, and the bundler
that writes the single `proof.lean` that `check.py` reads.

    python3 lean_modules.py [Module ...]     # dev build of the shared modules into common/.work/olean

A task's own tools import this file:

    sys.path.insert(0, str(REPO / "Benchmark/submissions/common/tools"))
    import lean_modules as LM
    LM.dev_build([("T10Spec", SUB / "proof/Spec.lean"), ...], SUB / ".work/olean")
    LM.bundle(SUB / "proof.lean", header, [("T10Spec", SUB / "proof/Spec.lean"), ...])

`bundle` inlines, in order: the SymExec library (`RISCV/User/Env/SymExec`, unchanged, which the
checker's header `import RISCV.User.Env.Task` does not bring), the shared modules a task names
(by default all of them), then the task's modules, each without its `import` lines.
"""
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent
REPO = COMMON.parents[2]
LAKE = str(Path.home() / ".elan/bin/lake")

# the shared modules, in dependency order: (import name, file)
COMMON_MODULES = [
    ("CommonBits", COMMON / "lean/Bits.lean"),
    ("CommonFs", COMMON / "lean/Fs.lean"),
    ("CommonSys", COMMON / "lean/Sys.lean"),
    ("CommonSym", COMMON / "lean/Sym.lean"),
    ("CommonStart", COMMON / "lean/Start.lean"),
    ("CommonWrite", COMMON / "lean/Write.lean"),
    ("CommonCall", COMMON / "lean/Call.lean"),
    ("CommonHeads", COMMON / "lean/Heads.lean"),
    ("CommonStrlen", COMMON / "lean/Strlen.lean"),
]

SYMEXEC_ROOTS = ["RISCV.User.Env.SymExec.BlockFilter", "RISCV.User.Env.SymExec.Hex"]


def symexec_files() -> list[Path]:
    """the SymExec library modules, in import order"""
    order: list[Path] = []
    seen: set[str] = set()

    def visit(mod: str) -> None:
        if mod in seen:
            return
        seen.add(mod)
        f = REPO / (mod.replace(".", "/") + ".lean")
        for m in re.findall(r"^import (\S+)", f.read_text(), re.M):
            if m.startswith("RISCV.User.Env.SymExec"):
                visit(m)
        order.append(f)

    for r in SYMEXEC_ROOTS:
        visit(r)
    return order


def strip_imports(text: str) -> str:
    return "\n".join(l for l in text.splitlines() if not l.startswith("import "))


def lean_env(olean: Path) -> tuple[str, dict]:
    env = dict(os.environ)
    base = subprocess.run([LAKE, "env", "printenv", "LEAN_PATH"], cwd=REPO, capture_output=True,
                          text=True).stdout.strip()
    common_olean = COMMON / ".work/olean"
    env["LEAN_PATH"] = f"{olean}:{common_olean}:{base}"
    lean = subprocess.run([LAKE, "env", "which", "lean"], cwd=REPO, capture_output=True,
                          text=True).stdout.strip()
    return lean, env


def errors_only(text: str) -> str:
    """the error messages of a Lean run (warnings dropped), each with its continuation lines"""
    keep, on = [], False
    for l in text.splitlines():
        if re.match(r"^\S+\.lean:\d+:\d+: ", l) or l.startswith("warning:"):
            on = ": error" in l
        if on:
            keep.append(l)
    return "\n".join(keep).strip()


def dev_build(modules: list[tuple[str, Path]], olean: Path, start: str | None = None,
              only: bool = False) -> bool:
    """compile `modules` (from `start` on, or only that one) with `lean -o` into `olean`"""
    olean.mkdir(parents=True, exist_ok=True)
    i0 = 0
    if start:
        i0 = [m for m, _ in modules].index(start)
    todo = [modules[i0]] if only else modules[i0:]
    lean, env = lean_env(olean)
    print(f"dev build of {len(todo)} modules into {olean}", flush=True)
    for k, (mod, f) in enumerate(todo):
        t = time.time()
        print(f"[{k + 1}/{len(todo)}] {mod} ({f}) ...", flush=True)
        r = subprocess.run([lean, "-o", str(olean / f"{mod}.olean"), str(f)], cwd=REPO, env=env,
                           capture_output=True, text=True)
        out = errors_only(r.stdout + r.stderr)
        if out:
            print(out[:20000] + ("\n[...]" if len(out) > 20000 else ""), flush=True)
        print(f"    {mod}: {'ok' if r.returncode == 0 else 'FAILED'} in {time.time() - t:.0f}s", flush=True)
        if r.returncode != 0:
            return False
    return True


def bundle(out: Path, header: str, modules: list[tuple[str, Path]],
           common: list[str] | None = None) -> None:
    """write `out`: `header`, the SymExec library, the shared modules (`common`: their names; all
    by default), then `modules`"""
    parts = [header]
    for f in symexec_files():
        parts.append(f"-- ===== {f.relative_to(REPO)} =====\n" + strip_imports(f.read_text()))
    for mod, f in COMMON_MODULES:
        if common is None or mod in common:
            parts.append(f"-- ===== {f.relative_to(REPO)} =====\n" + strip_imports(f.read_text()))
    for mod, f in modules:
        parts.append(f"-- ===== {f.relative_to(REPO)} =====\n" + strip_imports(f.read_text()))
    out.write_text("\n".join(parts) + "\n")
    print(f"wrote {out} ({out.stat().st_size} bytes)", flush=True)


def chunks(data: bytes) -> str:
    """an executable as a Lean list of 256-byte chunks (the form `Image.ofElfChunks` reads)"""
    cs = [int.from_bytes(data[i:i + 256], "little") for i in range(0, len(data), 256)]
    return "def cs : List Nat :=\n  [" + ",\n   ".join(hex(c) for c in cs) + f"]\ndef csSize : Nat := {len(data)}\n"


if __name__ == "__main__":
    names = [a for a in sys.argv[1:] if not a.startswith("-")]
    print("dev build of the shared modules (common/lean) into common/.work/olean", flush=True)
    mods = [(m, f) for m, f in COMMON_MODULES if f.exists()]
    ok = dev_build(mods, COMMON / ".work/olean", names[0] if names else None, "--only" in sys.argv)
    print(f"SUMMARY: {'ok' if ok else 'FAILED'}")
    sys.exit(0 if ok else 1)


def run_generator(imports: list[str], parts: list[str], olean: Path, timeout: int = 3600) -> str:
    """run a generator: a Lean file with `imports`, then the text `parts`; returns its output
    (the printed Lean text), with the dev oleans of `olean` and of the shared modules on the path"""
    olean.mkdir(parents=True, exist_ok=True)
    gen = olean.parent / "gen_run.lean"
    gen.write_text("".join(f"import {m}\n" for m in imports) + "\n".join(parts))
    lean, env = lean_env(olean)
    r = subprocess.run([lean, str(gen)], cwd=REPO, env=env, capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"generator failed:\n{errors_only(r.stdout + r.stderr)[:5000]}")
    return r.stdout
