#!/usr/bin/env bash
# Differential test of the environment model against Linux (needs a running Docker daemon).
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build envdiff >/dev/null
docker build -q -t riscv-env-linuxdiff scripts/linuxdiff >/dev/null
out=$(mktemp -d)
.lake/build/bin/envdiff cases > "$out/cases.json"
docker run --rm -i --tmpfs /sandbox:exec,mode=0755 riscv-env-linuxdiff < "$out/cases.json" > "$out/linux.json"
.lake/build/bin/envdiff check "$out/linux.json"
echo "Linux observations: $out/linux.json"
