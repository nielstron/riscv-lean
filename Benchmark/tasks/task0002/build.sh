#!/usr/bin/env bash
# Build the baseline of this task, and the submissions' binaries from their sources, as static
# riscv64 executables with musl and gcc -O3, in a pinned Alpine riscv64 container under Docker's
# emulation (the toolchain of Test/c/build.sh).
#   baseline.elf                          from src/ (sbase cksum, unmodified)
#   ../../submissions/task0002/*/submission.elf   from that submission's src/cksum.c, with this
#                                         task's headers and libutil; the baseline submission is a
#                                         copy of baseline.elf and wrong-refl one of optimized
set -euo pipefail
cd "$(dirname "$0")/../.."
docker run --rm --platform linux/riscv64 -v "$PWD:/b" -w /b \
  alpine@sha256:bc21487101ae47172509130ee1092cc273a831968d64b617776d1f69c81e42ab sh -c '
    apk add -q gcc=14.2.0-r4 musl-dev=1.2.5-r12 binutils=2.43.1-r3 >/dev/null
    T=tasks/task0002
    cc() { gcc -static -no-pie -O3 -I$T/src "$@" $T/src/libutil/eprintf.c $T/src/libutil/fshut.c; }
    cc -o $T/baseline.elf $T/src/cksum.c && strip $T/baseline.elf
    for s in submissions/task0002/*/src/cksum.c; do
      d=${s%/src/cksum.c}
      cc -I$d/src -o $d/submission.elf $s && strip $d/submission.elf
    done'
cp tasks/task0002/baseline.elf submissions/task0002/baseline/submission.elf
cp submissions/task0002/optimized/submission.elf submissions/task0002/wrong-refl/submission.elf
ls -l tasks/task0002/baseline.elf submissions/task0002/*/submission.elf
