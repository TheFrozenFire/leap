#!/usr/bin/env bash
# Hill-climbing benchmarks on Mathlib v4.35.0 (56a005855e).
#
#   run.sh build MATHLIB   cold build of the slice; prints wall and user instructions
#   run.sh check MATHLIB   re-elaborate check-files.txt against built imports with lake lean,
#                          which applies the lakefile's Lean options, 16 in parallel
#   run.sh replay MATHLIB HISTORY
#                          apply replay-commits.txt from the git repository HISTORY one by
#                          one, rebuilding the slice after each
#
# MATHLIB is a Mathlib checkout at 56a005855e whose dependency packages are built. `check`
# needs all of Mathlib built; `build` deletes MATHLIB/.lake/build; `replay` starts from a
# built slice and leaves the checkout at the last commit.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mode=$1 mathlib=$(cd "$2" && pwd)
slice=(Mathlib.Algebra.Group.Basic Mathlib.Order.Basic Mathlib.Data.Nat.Basic Mathlib.Data.List.Basic)
cd "$mathlib"

measure() {  # measure LABEL CMD...: one line with wall seconds and user instructions
  local label=$1 out; shift
  out=$(mktemp)
  local s e rc=0
  s=$(date +%s.%N)
  perf stat -x, -e instructions:u -o "$out" -- "$@" >/dev/null 2>&1 || rc=$?
  e=$(date +%s.%N)
  echo "$label rc=$rc wall=$(echo "$e - $s" | bc) instr=$(grep instructions "$out" | cut -d, -f1)"
  rm -f "$out"
  return $rc
}

case $mode in
  build)
    rm -rf .lake/build
    measure build lake build "${slice[@]}"
    ;;
  check)
    export -f measure
    s=$(date +%s.%N)
    xargs -P16 -I{} bash -c 'measure {} lake lean {}' < "$here/check-files.txt"
    echo "check wall=$(echo "$(date +%s.%N) - $s" | bc)"
    ;;
  replay)
    history=$3
    while read -r c; do
      diff=$(git -C "$history" diff --binary "$c^" "$c" -- Mathlib Mathlib.lean)
      [ -n "$diff" ] || { echo "$c empty"; continue; }
      git -C "$history" diff --binary "$c^" "$c" -- Mathlib Mathlib.lean | git apply --whitespace=nowarn
      measure "$c" lake build "${slice[@]}"
    done < "$here/replay-commits.txt"
    ;;
esac
