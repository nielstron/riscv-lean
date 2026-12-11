#!/usr/bin/env bash
# pueue job: bundle proof.lean (make_proof --bundle-only), then run the benchmark checker on it.
cd /local/home/nmuendler/riscv-lean
echo "task0006/onewrite: bundling proof.lean, then python3 Benchmark/check.py (verdict at the end of this log)"
python3 -u Benchmark/submissions/task0006/onewrite/tools/make_proof.py --bundle-only || { echo "SUMMARY: make_proof failed"; exit 1; }
start=$(date +%s)
python3 -u Benchmark/check.py Benchmark/tasks/task0006 Benchmark/submissions/task0006/onewrite; rc=$?
echo "SUMMARY: check.py exit $rc after $(( $(date +%s) - start ))s"
exit $rc
