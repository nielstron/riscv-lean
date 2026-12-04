#!/usr/bin/env bash
# Compile the C test programs in this directory into static riscv64 executables (bin/*.elf), with
# musl, in a pinned Alpine riscv64 container under Docker's emulation.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p bin
docker run --rm --platform linux/riscv64 -v "$PWD:/src" -w /src \
  alpine@sha256:bc21487101ae47172509130ee1092cc273a831968d64b617776d1f69c81e42ab sh -c '
    apk add -q gcc=14.2.0-r4 musl-dev=1.2.5-r12 binutils=2.43.1-r3 >/dev/null
    for c in *.c; do
      gcc -static -no-pie -O2 -o bin/${c%.c}.elf $c
      strip bin/${c%.c}.elf
    done'
ls -l bin
