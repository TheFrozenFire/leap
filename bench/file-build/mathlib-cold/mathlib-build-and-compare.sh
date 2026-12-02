#!/usr/bin/env bash
# From the Leap checkout, run the cold build and compare every built artifact to stock.
# Usage: mathlib-build-and-compare.sh BUILD COMPARISON PIN [MODULES [WORKSPACE [OLEAN]]]
set -euo pipefail
build=$1
comparison=$2
pin=$3
jobs=$(cd "$(dirname "$0")" && pwd)
if [ -e "$build/artifact-set.txt" ]; then
  printf 'Cold Mathlib artifact set already exists at %s.\n' "$build" >&2
  exit 1
fi
status=0
bash "$jobs/mathlib-cold.sh" "$build" "$pin" "${@:4}" || status=$?
if [ -s "$build/artifact-set.txt" ]; then
  bash "$jobs/mathlib-compare.sh" "$build" "$comparison"
elif [ "$status" -eq 0 ]; then
  printf 'Cold Mathlib produced no artifact set.\n' >&2
  exit 1
fi
exit "$status"
