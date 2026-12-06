#!/usr/bin/env bash
# Build the baseline of this task (gcc -O0) and the O2 submission (gcc -O2) from src/jfdctint.c
# (TACLeBench commit c6a0d73, unmodified), as static riscv64 executables with musl, in the pinned
# Alpine riscv64 container of Test/c/build.sh. Then the O2 submission's proof:
#   python3 scripts/symexec/prove_exit0.py Benchmark/tasks/task0004 \
#     Benchmark/submissions/task0004/O2/submission.elf Benchmark/submissions/task0004/O2/proof.lean
set -euo pipefail
cd "$(dirname "$0")/../.."
docker run --rm --platform linux/riscv64 -v "$PWD:/b" -w /b \
  alpine@sha256:bc21487101ae47172509130ee1092cc273a831968d64b617776d1f69c81e42ab sh -c '
    apk add -q gcc=14.2.0-r4 musl-dev=1.2.5-r12 binutils=2.43.1-r3 >/dev/null
    T=tasks/task0004
    gcc -static -no-pie -O0 -o $T/baseline.elf $T/src/jfdctint.c && strip $T/baseline.elf
    gcc -static -no-pie -O2 -o submissions/task0004/O2/submission.elf $T/src/jfdctint.c &&
      strip submissions/task0004/O2/submission.elf'
ls -l tasks/task0004/baseline.elf submissions/task0004/O2/submission.elf
