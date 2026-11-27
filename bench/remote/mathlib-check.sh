#!/usr/bin/env bash
# remote-run bench/remote/mathlib-check.sh OUT MODULE...: build Mathlib modules MODULE... with their import closures
# (Mathlib and the packages below it) on own imports over the published toolchain set (deps/lean), as the dependency
# lane's mathlib part does; OUT gets the build's status.jsonl, summary.json and log. remote-run gives it the deps VM as an
# xlarge job; otherwise it runs in a large VM's slot, beside another job.
set -uo pipefail
out=$1
shift
w=$(mktemp -u /tmp/mathlib-check.XXXXXX)
python3 -B bench/file-build/dependencies.py --deps "$HOME/code/leap-scratch/deps/lean" "$w" mathlib "$@" > "$w.log" 2>&1
status=$?
mkdir -p "$out"
cp "$w.log" "$out/log"
for f in summary.json build/status.jsonl; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/"; done
rm -rf "$w" "$w.log"
exit $status
