#!/usr/bin/env bash
# Build the baseline of this task from src/jfdct.c (a stdin-to-stdout filter around
# src/jfdctint.c, TACLeBench commit c6a0d73, unmodified) as a static riscv64 executable with musl
# and gcc -O3, in the pinned Alpine riscv64 container of Test/c/build.sh. The stack protector is
# off: its canary is a random word from the auxiliary vector, which a proof would carry through
# every function return.
set -euo pipefail
cd "$(dirname "$0")/../.."
docker run --rm --platform linux/riscv64 -v "$PWD:/b" -w /b \
  alpine@sha256:bc21487101ae47172509130ee1092cc273a831968d64b617776d1f69c81e42ab sh -c '
    apk add -q gcc=14.2.0-r4 musl-dev=1.2.5-r12 binutils=2.43.1-r3 >/dev/null
    T=tasks/task0004
    gcc -static -no-pie -O3 -fno-stack-protector -o $T/baseline.elf $T/src/jfdct.c && strip $T/baseline.elf'
ls -l tasks/task0004/baseline.elf
