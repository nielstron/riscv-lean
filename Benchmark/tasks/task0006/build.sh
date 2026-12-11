#!/usr/bin/env bash
# Build the baseline (src/stars.c, -O0 so the loop stays a loop) and the onewrite submission
# (submissions/task0006/onewrite/src/stars.c, -O2 -fno-builtin, so that the buffer fill stays a
# loop rather than a call of memset) as static riscv64 executables. main is compiled with
# zig cc (pip package ziglang 0.17.1, run via uvx); it is linked with ld.lld against the C library
# and start files of the pinned Alpine toolchain of Test/c/build.sh (v3.21 riscv64 packages
# musl-dev 1.2.5-r12 and gcc 14.2.0-r4), whose start-up code the proof tools expect. No riscv64
# emulation is needed on the host.
set -euo pipefail
cd "$(dirname "$0")/../.."
Z="uvx --from ziglang==0.17.1 python -m ziglang"
TMP=$PWD/submissions/task0006/onewrite/.work/build; rm -rf "$TMP"; mkdir -p "$TMP"; trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/root"
for p in musl-dev-1.2.5-r12 gcc-14.2.0-r4; do
  curl -sfL "https://dl-cdn.alpinelinux.org/alpine/v3.21/main/riscv64/$p.apk" | tar xz -C "$TMP/root" 2>/dev/null
done
A=$TMP/root/usr/lib G=$TMP/root/usr/lib/gcc/riscv64-alpine-linux-musl/14.2.0
build() {  # flags src out
  $Z cc -target riscv64-linux-musl $1 -fno-stack-protector -fno-unwind-tables \
    -fno-asynchronous-unwind-tables -c -o "$TMP/main.o" "$2"
  $Z ld.lld -s -static -m elf64lriscv -o "$3" "$A/crt1.o" "$A/crti.o" "$G/crtbeginT.o" "$TMP/main.o" \
    --start-group "$G/libgcc.a" "$G/libgcc_eh.a" "$A/libc.a" --end-group "$G/crtend.o" "$A/crtn.o"
}
build -O0 tasks/task0006/src/stars.c tasks/task0006/baseline.elf
build "-O2 -fno-builtin" submissions/task0006/onewrite/src/stars.c submissions/task0006/onewrite/submission.elf
ls -l tasks/task0006/baseline.elf submissions/task0006/onewrite/submission.elf
