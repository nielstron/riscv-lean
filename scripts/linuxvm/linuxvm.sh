#!/usr/bin/env bash
# Differential test of the environment model against a riscv64 Linux kernel booted under
# qemu-system-riscv64 (needs a running Docker daemon). Same cases and check as scripts/linuxdiff.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build envdiff >/dev/null
docker build -q -t riscv-env-linuxvm -f scripts/linuxvm/Dockerfile scripts >/dev/null
out=$(mktemp -d)
.lake/build/bin/envdiff cases > "$out/cases.json"
docker run --rm -i riscv-env-linuxvm < "$out/cases.json" > "$out/linux.json"
.lake/build/bin/envdiff check "$out/linux.json"
echo "Linux observations: $out/linux.json"
