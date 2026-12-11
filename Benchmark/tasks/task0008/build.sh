#!/usr/bin/env bash
# Build the baseline (src/checksum.c, -O0) and the chunked submission
# (submissions/task0008/chunked/src/checksum.c, -O2) as static riscv64 executables. Both are compiled
# with -fno-sanitize=all: zig cc enables UBSan checks at -O0 by default, which would add calls to
# runtime handlers that the C library does not provide. main is compiled with
# zig cc (pip package ziglang 0.17.1, run via uvx); it is linked with ld.lld against the C library
# and start files of the pinned Alpine toolchain of Test/c/build.sh (v3.21 riscv64 packages
# musl-dev 1.2.5-r12 and gcc 14.2.0-r4), whose start-up code the proof tools expect. No riscv64
# emulation is needed on the host.
set -euo pipefail
cd "$(dirname "$0")/../.."
Z="uvx --from ziglang==0.17.1 python -m ziglang"
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/root"
for p in musl-dev-1.2.5-r12 gcc-14.2.0-r4; do
  curl -sfL "https://dl-cdn.alpinelinux.org/alpine/v3.21/main/riscv64/$p.apk" | tar xz -C "$TMP/root" 2>/dev/null
done
A=$TMP/root/usr/lib G=$TMP/root/usr/lib/gcc/riscv64-alpine-linux-musl/14.2.0
build() {  # opt src out
  $Z cc -target riscv64-linux-musl "$1" -fno-sanitize=all -fno-stack-protector -fno-unwind-tables \
    -fno-asynchronous-unwind-tables -c -o "$TMP/main.o" "$2"
  $Z ld.lld -s -static -m elf64lriscv -o "$3" "$A/crt1.o" "$A/crti.o" "$G/crtbeginT.o" "$TMP/main.o" \
    --start-group "$G/libgcc.a" "$G/libgcc_eh.a" "$A/libc.a" --end-group "$G/crtend.o" "$A/crtn.o"
}
build -O0 tasks/task0008/src/checksum.c tasks/task0008/baseline.elf
build -O2 submissions/task0008/chunked/src/checksum.c submissions/task0008/chunked/submission.elf
ls -l tasks/task0008/baseline.elf submissions/task0008/chunked/submission.elf
