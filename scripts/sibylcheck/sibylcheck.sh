#!/usr/bin/env bash
# Agreement of the Lean port of SibylFS with the original SibylFS (needs a running Docker daemon).
#
# Builds the original checker from the SibylFS sources the port was translated from
# (../third_party/sibylfs_src, pinned), runs SibylFS's own transition function over every trace of
# SibylFS's test suite (../third_party/sibylfs_test_suite), and replays the same labels with the
# port (`lake exe sibylagree`), for the given architecture and user (default: linux, non-root).
#
# Usage: scripts/sibylcheck/sibylcheck.sh [-arch linux|posix|mac_os_x|freebsd] [--root] [SUITE_DIR]
set -euo pipefail
cd "$(dirname "$0")/../.."
arch=linux
root=()
suite=../third_party/sibylfs_test_suite/test-suite
while [ $# -gt 0 ]; do
  case "$1" in
    -arch) arch="$2"; shift 2 ;;
    --root) root=(--root); shift ;;
    *) suite="$1"; shift ;;
  esac
done
lake build sibylagree >/dev/null
docker build -q --build-context sibylfs=../third_party/sibylfs_src -t sibylfs-check scripts/sibylcheck >/dev/null
out=$(mktemp -d)
docker run --rm --memory 6g -v "$(cd "$suite" && pwd)":/suite:ro \
  -v "$PWD/scripts/sibylcheck/runsuite.sh":/runsuite.sh:ro sibylfs-check sh /runsuite.sh -arch "$arch" ${root[@]+"${root[@]}"} > "$out/sibylfs.out"
.lake/build/bin/sibylagree < "$out/sibylfs.out"
echo "SibylFS output: $out/sibylfs.out"
