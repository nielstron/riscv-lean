#!/usr/bin/env bash
# run lean on a scratch file with the dev oleans of proof/ on the path
cd /local/home/nmuendler/riscv-lean
BASE=$(~/.elan/bin/lake env printenv LEAN_PATH)
LEAN_PATH="Benchmark/submissions/task0009/chunked/.work/olean:$BASE" $(~/.elan/bin/lake env which lean) "${@/#/$OLDPWD/}"
