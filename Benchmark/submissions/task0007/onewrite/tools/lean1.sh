#!/usr/bin/env bash
# Build one module of proof/ for development: tools/lean1.sh <Module> <file.lean>
# (its .olean goes to .work/olean, which is on the path of the next modules)
set -euo pipefail
SUB="$(cd "$(dirname "$0")/.." && pwd)"
REPO="$(cd "$SUB/../../../.." && pwd)"
F="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"; cd "$REPO"
LP=$(~/.elan/bin/lake env printenv LEAN_PATH 2>/dev/null)
mkdir -p "$SUB/.work/olean"
LEAN_PATH="$LP:$SUB/.work/olean" ~/.elan/bin/lean -o "$SUB/.work/olean/$1.olean" "$F"
