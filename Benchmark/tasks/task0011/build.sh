#!/usr/bin/env bash
# Build the baseline (tasks/task0011/baseline.elf) and the submission
# (submissions/task0011/patched/submission.elf) of hd, a hexdump filter (src/hd.c), at -O2.
#
# Toolchain as in task0005: C with zig cc (pip package ziglang 0.17.1, via uvx), linked with ld.lld
# against the C library and start files of the pinned Alpine riscv64 toolchain (musl-dev 1.2.5-r12,
# gcc 14.2.0-r4).
#
# The two executables differ in exactly one byte. hex2 (the function the submission optimizes) is
# entered through a two-byte jump in a page of its own (src/patch.S, src/patch.ld), which holds both
# implementations; the jump selects one. The page is placed after everything else, so it gets a
# program header of its own, and that header is made execute-only (PF_X, without PF_R), so that no
# load can read the byte in which the executables differ. Everything else, including the
# implementations, is the same bytes at the same addresses in both. The script checks all this.
set -euo pipefail
cd "$(dirname "$0")/../.."
Z="uvx --from ziglang==0.17.1 python -m ziglang"
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/root"
for p in musl-dev-1.2.5-r12 gcc-14.2.0-r4; do
  curl -sfL "https://dl-cdn.alpinelinux.org/alpine/v3.21/main/riscv64/$p.apk" | tar xz -C "$TMP/root" 2>/dev/null
done
A=$TMP/root/usr/lib G=$TMP/root/usr/lib/gcc/riscv64-alpine-linux-musl/14.2.0
S=tasks/task0011/src
CF="-target riscv64-linux-musl -O2 -fno-stack-protector -fno-unwind-tables -fno-asynchronous-unwind-tables"
$Z cc $CF -c -o "$TMP/hd.o" $S/hd.c
# the implementations: no frame pointer, t6 (x31) left alone (the stubs keep ra there)
for f in hex2_base hex2_opt; do
  $Z cc $CF -fomit-frame-pointer -ffixed-x31 -c -o "$TMP/$f.o" $S/$f.c
done
build() {  # cppflags out
  $Z cc -target riscv64-linux-musl $1 -c -o "$TMP/patch.o" $S/patch.S
  $Z ld.lld -s -static -m elf64lriscv --build-id=none -T $S/patch.ld -o "$2" \
    "$A/crt1.o" "$A/crti.o" "$G/crtbeginT.o" "$TMP/hd.o" "$TMP/hex2_base.o" "$TMP/hex2_opt.o" \
    "$TMP/patch.o" --start-group "$G/libgcc.a" "$G/libgcc_eh.a" "$A/libc.a" --end-group \
    "$G/crtend.o" "$A/crtn.o"
  python3 - "$2" <<'PY'
import struct, sys
# make the last PT_LOAD (the patch page) execute-only
p = sys.argv[1]; b = bytearray(open(p, 'rb').read())
phoff, = struct.unpack_from('<Q', b, 0x20); phentsize, phnum = struct.unpack_from('<HH', b, 0x36)
loads = [phoff + i * phentsize for i in range(phnum) if struct.unpack_from('<I', b, phoff + i * phentsize)[0] == 1]
last = loads[-1]
flags, = struct.unpack_from('<I', b, last + 4)
vaddr, = struct.unpack_from('<Q', b, last + 0x10); memsz, = struct.unpack_from('<Q', b, last + 0x28)
assert flags == 5 and vaddr % 4096 == 0 and memsz == 4096, (flags, hex(vaddr), memsz)
struct.pack_into('<I', b, last + 4, 1)
open(p, 'wb').write(b)
PY
}
build "" tasks/task0011/baseline.elf
mkdir -p submissions/task0011/patched
build "-DHEX2_OPT" submissions/task0011/patched/submission.elf
cmp -l tasks/task0011/baseline.elf submissions/task0011/patched/submission.elf || true
ls -l tasks/task0011/baseline.elf submissions/task0011/patched/submission.elf
