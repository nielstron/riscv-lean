#!/usr/bin/env python3
"""gem5 SE-mode configuration for timing a whole program; this script runs *inside* gem5.

``timing_gem5.py`` (``measure_program``) runs the baseline and the submission of a whole-program
task on each timing input with this configuration: the same board as ``se_timing.py`` (out-of-order
O3 core by default, 32 KiB L1s, 512 KiB L2, DDR3), the program's arguments, its stdin from a file,
and its stdout and stderr to files. gem5 runs it from its own working directory, which the caller
sets to a directory holding the input's file tree. The whole run is timed, from the first
instruction to the exit system call: start-up and exit are part of the program.

Invoked by gem5, not run directly:

    gem5.opt --outdir=<out> se_program.py <binary.elf> --stdin <file> --stdout <file>
             --stderr <file> [--cpu o3|minor|timing] [--clk 1GHz] [--arg=ARG ...]

Each `--arg=ARG` is one argument of the program, after its name.
"""
import argparse
from pathlib import Path

import m5
from m5.objects import RiscvMinorCPU, RiscvO3CPU, RiscvTimingSimpleCPU

from gem5.components.boards.simple_board import SimpleBoard
from gem5.components.cachehierarchies.classic.private_l1_private_l2_cache_hierarchy import (
    PrivateL1PrivateL2CacheHierarchy,
)
from gem5.components.memory import SingleChannelDDR3_1600
from gem5.components.processors.base_cpu_core import BaseCPUCore
from gem5.components.processors.base_cpu_processor import BaseCPUProcessor
from gem5.isas import ISA
from gem5.resources.resource import BinaryResource, FileResource
from gem5.simulate.simulator import Simulator

CPUS = {"o3": RiscvO3CPU, "minor": RiscvMinorCPU, "timing": RiscvTimingSimpleCPU}


def main() -> None:
    ap = argparse.ArgumentParser(description="gem5 SE whole-program timing")
    ap.add_argument("binary")
    ap.add_argument("--stdin", required=True)
    ap.add_argument("--stdout", required=True)
    ap.add_argument("--stderr", required=True)
    ap.add_argument("--cpu", default="o3", choices=list(CPUS))
    ap.add_argument("--clk", default="1GHz")
    ap.add_argument("--max-ticks", type=int, default=10**13)
    ap.add_argument("--arg", action="append", default=[], dest="args")
    args = ap.parse_args()

    cpu_cls = CPUS[args.cpu]

    class Core(BaseCPUCore):
        def __init__(self, cid: int):
            super().__init__(core=cpu_cls(cpu_id=cid), isa=ISA.RISCV)

    processor = BaseCPUProcessor(cores=[Core(0)], clk_freq=args.clk)
    cache = PrivateL1PrivateL2CacheHierarchy(
        l1d_size="32KiB", l1i_size="32KiB", l2_size="512KiB"
    )
    board = SimpleBoard(
        clk_freq=args.clk,
        processor=processor,
        memory=SingleChannelDDR3_1600("512MiB"),
        cache_hierarchy=cache,
    )
    board.set_se_binary_workload(
        BinaryResource(local_path=args.binary),
        stdin_file=FileResource(local_path=args.stdin),
        stdout_file=Path(args.stdout),
        stderr_file=Path(args.stderr),
        env_list=[],
        arguments=args.args,
    )

    sim = Simulator(board=board)
    sim.run(max_ticks=args.max_ticks)
    m5.stats.dump()
    print(f"GEM5_EXIT_CAUSE={sim.get_last_exit_event_cause()}")


if __name__ == "__m5_main__" or __name__ == "__main__":
    main()
