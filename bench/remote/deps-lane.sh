#!/usr/bin/env bash
# deps-lane.sh TREE OUT: build the dependency board for checkout TREE, resuming incomplete parts in OUT. The parts chain
# through dependency sets: core builds Init and Std over none, lean Lean and Lake over core's set, and small, mathlib and
# mathlib-all over lean's; each complete part's set (OUT/PART/set) comes back to the host, its artifacts hard links to
# copies already here (they are content-addressed). Mathlib's set, the dependencies of the three projects, is published
# as the shared data's deps/set when it differs from the published one.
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

# dedupe SET: SET's artifacts become hard links to the same-named artifacts of the published set and other parts' sets.
dedupe() {
  python3 - "$1" "$HOME/code/leap-scratch/deps/set" "$out"/*/set <<'PY'
import os, sys
new, *others = sys.argv[1:]
have = {}
for o in others:
    d = os.path.join(o, 'artifacts')
    if os.path.realpath(o) != os.path.realpath(new) and os.path.isdir(d):
        for f in os.listdir(d):
            have.setdefault(f, os.path.join(d, f))
d = os.path.join(new, 'artifacts')
for f in os.listdir(d):
    p, q = os.path.join(d, f), have.get(f)
    if q and not os.path.samefile(p, q) and os.path.getsize(p) == os.path.getsize(q):
        os.unlink(p)
        os.link(q, p)
PY
}

# part P DEPS ENV...: part P over the set of part DEPS (none for core), with ENV for its remote-run; a part whose DEPS
# part is incomplete is incomplete too.
part() {
  local p=$1 deps=$2 s try t args=()
  shift 2
  [ ! -e "$out/$p.done" ] || return 0
  if [ -n "$deps" ]; then
    [ -e "$out/$deps.done" ] || { echo "$p: not built, $deps incomplete" >> "$out/timing.txt"; return 0; }
    args=("$out/$deps/set")
    set -- "$@" "REMOTE_INPUT=$out/$deps/set"
  fi
  t=$(date +%s)
  for try in 1 2; do
    s=0
    (cd "$tree" && env "$@" "$REMOTE_DIR/remote-run" bench/remote/deps-part.sh "$out" "$p" "${args[@]}") >> "$out/$p.remote.log" 2>&1 || s=$?
    if jq -e '.complete' "$out/$p/summary.json" > /dev/null 2>&1 && [ -d "$out/$p/set" ] && [ "$s" != 255 ]; then
      dedupe "$out/$p/set"
      touch "$out/$p.done"
      # The dashboard's Aeneas end to end reads parts as they complete.
      python3 -B "$HOME/code/leap/bench/dashboard/collect.py" > /dev/null || true
      break
    fi
  done
  echo "$p: exit $s, $(( $(date +%s) - t )) s" >> "$out/timing.txt"
}
(
  part core '' REMOTE_EXCLUSIVE=1
  part lean core REMOTE_TYPE=xlarge
  part mathlib lean REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib" &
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
# Mathlib's set, published when its format or modules differ from the published set's.
pub=$HOME/code/leap-scratch/deps/set
if [ -e "$out/mathlib.done" ] &&
  [ "$(cat "$out/mathlib/set/format" "$out/mathlib/set/modules.txt" | sha256sum)" != "$(cat "$pub/format" "$pub/modules.txt" 2> /dev/null | sha256sum)" ]; then
  "$REMOTE_DIR/shared-write" bash -euc 'rm -rf "$2.new"; mkdir -p "$(dirname "$2")"; cp -al "$1" "$2.new"; rm -rf "$2"; mv "$2.new" "$2"' _ \
    "$out/mathlib/set" "$pub"
fi
if [ "$(wc -l < "$out/complete.txt")" -ne "${#parts[@]}" ]; then
  exit 1
fi
if [ -d "$out/checkpoints" ]; then
  rm -r "$out/checkpoints"
fi
touch "$out/finished"
python3 -B "$HOME/code/leap/bench/dashboard/collect.py" || true
