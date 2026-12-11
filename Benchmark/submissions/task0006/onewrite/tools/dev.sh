#!/usr/bin/env bash
# Development build of the proof modules (not used by check.py, which reads proof.lean only):
#   tools/dev.sh Status Read ...   compiles proof/<M>.lean to .work/olean/T6<M>.olean, in order.
# A module of proof/gen/ is named gen/<M>.
set -euo pipefail
SUB=$(cd "$(dirname "$0")/.." && pwd)
REPO=$(cd "$SUB/../../../.." && pwd)
OUT=$SUB/.work/olean
mkdir -p "$OUT"
cd "$REPO"
LP=$(~/.elan/bin/lake env printenv LEAN_PATH 2>/dev/null)
for m in "$@"; do
  name=T6$(basename "$m")
  echo "== $m -> $name ($(date +%T))"
  start=$(date +%s)
  LEAN_PATH="$LP:$OUT" ~/.elan/bin/lake env lean -o "$OUT/$name.olean" "$SUB/proof/$m.lean"
  echo "   done in $(( $(date +%s) - start ))s"
done
