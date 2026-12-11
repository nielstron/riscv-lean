#!/usr/bin/env bash
# Differential test of the environment model against Linux (needs a running Docker daemon).
# Every case runs twice: on tmpfs and on ext4 (a fresh Docker volume, which Docker Desktop keeps on
# the ext4 disk of its VM), so that choices such as directory order take different values.
# Arguments (such as `--random SEED N`) are passed to envdiff.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build envdiff >/dev/null
docker build -q -t riscv-env-linuxdiff scripts/linuxdiff >/dev/null
out=$(mktemp -d)
.lake/build/bin/envdiff cases "$@" > "$out/cases.json"
status=0
for fs in tmpfs ext4; do
  echo "== $fs"
  if [ $fs = tmpfs ]; then
    mount=(--tmpfs /sandbox:exec,mode=0755)
  else
    vol=riscv-env-linuxdiff-$$
    docker volume create "$vol" >/dev/null
    mount=(-v "$vol":/sandbox)
  fi
  # no core files: qemu writes the core of a guest killed by a signal into the sandbox
  docker run --rm -i --ulimit core=0 "${mount[@]}" riscv-env-linuxdiff < "$out/cases.json" > "$out/linux-$fs.json"
  [ $fs = tmpfs ] || docker volume rm "$vol" >/dev/null
  .lake/build/bin/envdiff check "$out/linux-$fs.json" "$@" || status=1
  echo "Linux observations: $out/linux-$fs.json"
done
exit $status
