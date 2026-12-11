#!/usr/bin/env bash
# pueue wrapper around dev.sh: compile the given proof modules, oleans to .work/olean.
SUB=$(cd "$(dirname "$0")/.." && pwd)
echo "task0006 dev build of: $*  (oleans in $SUB/.work/olean)"
rc=0
"$SUB/tools/dev.sh" "$@" 2>&1 | grep --line-buffered -v "^warning: Lean_RV64D" | grep --line-buffered -v "linter\|^Hint\|^Note\|simp argument\|^  " ; rc=${PIPESTATUS[0]}
echo "SUMMARY: dev build of $* exit $rc"
exit $rc
