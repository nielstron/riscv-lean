#!/usr/bin/env bash
# pueue job: run lean on check.py's generated Check.lean for task0006, keeping all of its output.
cd /local/home/nmuendler/riscv-lean
F=.lake/bench-scratch/task0006/Check.lean
OUT=Benchmark/submissions/task0006/onewrite/.work/kernel.out
echo "task0006/onewrite: lake env lean $F, full output also in $OUT"
start=$(date +%s)
~/.elan/bin/lake env lean "$F" 2>&1 | grep --line-buffered -v "linter\|^Hint\|^Note" | tee "$OUT"; rc=${PIPESTATUS[0]}
echo "SUMMARY: lean exit $rc after $(( $(date +%s) - start ))s, $(grep -c error "$OUT") error lines"
