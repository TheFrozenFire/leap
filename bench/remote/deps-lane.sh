#!/usr/bin/env bash
# deps-lane.sh TREE OUT: build the dependency board for checkout TREE, resuming incomplete parts in OUT. The parts chain
# through dependency sets: core builds Init and Std over none, lean Lean and Lake over core's set, small, mathlib and
# mathlib-all over lean's, and compstark-deps (CompStark's own packages) over mathlib's; each complete part's set
# (OUT/PART/set) comes back to the host, its artifacts hard links to copies already here (they are content-addressed).
# The projects' sets are published as the shared data's deps/P (deps-publish.sh) when they differ from the published.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
source "$REMOTE_DIR/deps-lib.sh"
tree=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
board=$REMOTE_DIR/../deps-board.py
exec 8>"$out/.lock"
flock -n 8
shared_pin
trap shared_unpin EXIT
export REMOTE_SHARED_GENERATION=$SHARED_PINNED
sha=$(git -C "$tree" rev-parse HEAD)
for item in revision generation; do
  value=$sha
  [ "$item" = revision ] || value=$SHARED_PINNED
  if [ -e "$out/$item" ] && [ "$(cat "$out/$item")" != "$value" ]; then
    echo "deps-lane.sh: $out already belongs to a different $item" >&2
    exit 1
  fi
  printf '%s\n' "$value" > "$out/$item"
done
parts=(core lean small mathlib mathlib-all compstark-deps)
printf '%s\n' "${parts[@]}" > "$out/parts.txt"
start=$(date +%s)

(
  part core '' REMOTE_EXCLUSIVE=1
  part lean core REMOTE_TYPE=xlarge
  { part mathlib lean REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib"
    part compstark-deps mathlib REMOTE_TYPE=xlarge; } &
  part small lean REMOTE_EXCLUSIVE=1 &
  part mathlib-all lean REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib-all" &
  wait
) &
while [ -n "$(jobs -pr)" ]; do
  python3 -B "$board" "$out" --progress >/dev/null
  sleep 60
done
wait

: > "$out/complete.txt"
for p in "${parts[@]}"; do
  if [ -e "$out/$p.done" ]; then
    printf '%s\n' "$p" >> "$out/complete.txt"
  fi
done
echo "total: $(( $(date +%s) - start )) s" >> "$out/timing.txt"
python3 -B "$board" "$out"
# The projects' sets, published when they differ from the published ones.
! deps_stale || "$REMOTE_DIR/shared-write" "$REMOTE_DIR/deps-publish.sh" "$out"
if [ "$(wc -l < "$out/complete.txt")" -ne "${#parts[@]}" ]; then
  exit 1
fi
if [ -d "$out/checkpoints" ]; then
  rm -r "$out/checkpoints"
fi
touch "$out/finished"
python3 -B "$HOME/code/leap/bench/dashboard/collect.py" || true
