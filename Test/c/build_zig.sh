#!/usr/bin/env bash
# Compile the named C test programs (default: the ones below) into static riscv64 executables
# (bin/*.elf) without riscv64 emulation: zig cc (pip package ziglang 0.17.1, via uvx) compiles,
# ld.lld links against the C library and start files of the same pinned Alpine packages build.sh
# installs (v3.21 riscv64 musl-dev 1.2.5-r12, gcc 14.2.0-r4), as Benchmark/tasks/task0005/build.sh.
set -euo pipefail
cd "$(dirname "$0")"
Z="uvx --from ziglang==0.17.1 python -m ziglang"
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/root" bin
for p in musl-dev-1.2.5-r12 gcc-14.2.0-r4; do
  curl -sfL "https://dl-cdn.alpinelinux.org/alpine/v3.21/main/riscv64/$p.apk" | tar xz -C "$TMP/root" 2>/dev/null
done
A=$TMP/root/usr/lib G=$TMP/root/usr/lib/gcc/riscv64-alpine-linux-musl/14.2.0
srcs=("$@")
[ ${#srcs[@]} -gt 0 ] || srcs=(signals.c sigflags.c procmisc.c faults.c mallocs.c)
for c in "${srcs[@]}"; do
  $Z cc -target riscv64-linux-musl -O2 -fno-stack-protector -c -o "$TMP/main.o" "$c"
  $Z ld.lld -s -static -m elf64lriscv -o "bin/${c%.c}.elf" "$A/crt1.o" "$A/crti.o" "$G/crtbeginT.o" \
    "$TMP/main.o" --start-group "$G/libgcc.a" "$G/libgcc_eh.a" "$A/libc.a" --end-group \
    "$G/crtend.o" "$A/crtn.o"
done
ls -l bin
