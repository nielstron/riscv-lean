#!/usr/bin/env bash
# Build the baseline (src/main.rs, Rust std) as a static, non-position-independent riscv64
# executable with the Rust toolchain alone: target riscv64gc-unknown-linux-musl (its bundled musl
# C library and start files), linked by the toolchain's rust-lld. The model's loader takes ET_EXEC
# only, hence relocation-model=static (the target's default is a static PIE). Pinned to rustc 1.95.0
# (`rustup target add riscv64gc-unknown-linux-musl`). No riscv64 emulation is needed on the host.
set -euo pipefail
cd "$(dirname "$0")"
RUSTC=${RUSTC:-rustc}
want="rustc 1.95.0 "
case "$($RUSTC --version)" in "$want"*) ;; *) echo "need $want, have $($RUSTC --version)" >&2; exit 1;; esac
host=$($RUSTC -vV | sed -n 's/^host: //p')
lld=$($RUSTC --print sysroot)/lib/rustlib/$host/bin/rust-lld
$RUSTC --edition 2021 --target riscv64gc-unknown-linux-musl -C opt-level=2 -C codegen-units=1 \
  -C panic=abort -C relocation-model=static -C target-feature=+crt-static \
  -C linker="$lld" -C linker-flavor=ld.lld -C strip=symbols -C debuginfo=0 \
  -o baseline.elf src/main.rs
ls -l baseline.elf
