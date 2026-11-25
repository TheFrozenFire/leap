#!/usr/bin/env bash
# deps-lane.sh TREE OUT: build the dependency board for checkout TREE, resuming incomplete parts in OUT.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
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
parts=(core mathlib small mathlib-all lean)
printf '%s\n' "${parts[@]}" > "$out/parts.txt"
start=$(date +%s)

part() {
  local p=$1 s try t
  shift
  [ ! -e "$out/$p.done" ] || return 0
  t=$(date +%s)
  for try in 1 2; do
    s=0
    (cd "$tree" && env "$@" "$REMOTE_DIR/remote-run" bench/remote/deps-part.sh "$out" "$p") >> "$out/$p.remote.log" 2>&1 || s=$?
    if jq -e '.complete' "$out/$p/summary.json" > /dev/null 2>&1 && [ "$s" != 255 ]; then
      touch "$out/$p.done"
      # The dashboard's Aeneas end to end reads parts as they complete.
      python3 -B "$HOME/code/leap/bench/dashboard/collect.py" > /dev/null || true
      break
    fi
  done
  echo "$p: exit $s, $(( $(date +%s) - t )) s" >> "$out/timing.txt"
}
# Core and Lean build in one lane: in lanes, the kernel worker runs out of memory on Init.Data.UInt.Lemmas, even on
# 32 GB, and blocks everything after it.
part core REMOTE_EXCLUSIVE=1 LEAP_BUILD_LANES=1 &
part mathlib REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib" &
part small REMOTE_EXCLUSIVE=1 &
part mathlib-all REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib-all" &
part lean REMOTE_TYPE=xlarge LEAP_BUILD_LANES=1 &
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
if [ "$(wc -l < "$out/complete.txt")" -ne "${#parts[@]}" ]; then
  exit 1
fi
if [ -d "$out/checkpoints" ]; then
  rm -r "$out/checkpoints"
fi
touch "$out/finished"
python3 -B "$HOME/code/leap/bench/dashboard/collect.py" || true
