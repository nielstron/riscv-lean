#!/usr/bin/env python3
"""Bundle the task0011 proof (placeholder; filled in below)."""
from pathlib import Path
HERE = Path(__file__).resolve().parent
SUB = HERE.parent
REPO = SUB.parents[3]
REL = REPO / "Benchmark/submissions/common/rel"
MODULES = [("RelRegions", REL / "Regions.lean"), ("RelDefs", REL / "Defs.lean"), ("RelBisim", REL / "Bisim.lean"), ("RelExec", REL / "Exec.lean"), ("RelParity", REL / "Parity.lean"), ("RelSysCore", REL / "SysCore.lean"), ("RelSysCalls", REL / "SysCalls.lean"), ("RelSysMap", REL / "SysMap.lean"), ("RelStep", REL / "Step.lean")]
