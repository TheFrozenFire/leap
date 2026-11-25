#!/usr/bin/env bash
# deps-part.sh OUT PART: one part of the dependency validation (deps-lane.sh), run by remote-run in a checkout (its
# working directory): bench/file-build/dependencies.py's build of PART (core: Lean's Init and Std; lean: Lean core's Lean and all of Lake on them; small: the eight
# packages below Mathlib; mathlib: the Mathlib modules the three projects import; mathlib-all: all of Mathlib) in a
# directory of its own on the slot, of which OUT/PART gets the log, summary.json, the build's status.jsonl, each package's packages/P/status.jsonl
# and the plan's expected-modules.txt and owners.json. Exits with dependencies.py's status.
set -uo pipefail
out=$1 part=$2
case $part in
  core) args=(core) ;;
  lean) args=(lean) ;;
  small) args=(small) ;;
  mathlib) args=(mathlib) ;;
  mathlib-all) args=(mathlib Mathlib) ;;
  *) echo "deps-part.sh: unknown part $part" >&2; exit 2 ;;
esac
w=/tmp/deps-$part
rm -rf "$w" "$out/$part"
mkdir -p "$out/$part"
status=0
python3 -B bench/file-build/dependencies.py "$w" "${args[@]}" 2>&1 | tee "$out/$part/log" || status=$?
for f in summary.json inputs/expected-modules.txt inputs/owners.json; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/$part/"; done
for f in status.jsonl memory.json memory-samples.jsonl; do [ ! -e "$w/build/$f" ] || cp "$w/build/$f" "$out/$part/"; done
for f in "$w"/packages/*/status.jsonl; do
  [ -e "$f" ] || continue
  p=$(basename "$(dirname "$f")")
  mkdir -p "$out/$part/packages/$p"
  cp "$f" "$out/$part/packages/$p/"
done
rm -rf "$w"
exit $status
