#!/usr/bin/env bash
# bench/gate/queue.sh GATE SHA OUT: the CI's queue, which a candidate's bench/gate/gate.sh runs through the host's main
# checkout (~/code/leap), so that a change of it (the slot count, the order) applies to every waiting CI at once, while
# the CI itself (GATE: the candidate's gate.sh, its shards and verdict) stays the candidate's. Two CIs run at a time,
# each taking a gate slot ($R/gate-slot.K) for its whole run; the others wait in arrival order (a ticket in
# $R/gate-queue, its name the asking time): a CI takes a free slot only when its ticket is the oldest of a live
# process's. Then GATE runs with the slot's lock held (inherited), GATE_SLOT, GATE_ASKED and GATE_STARTED set.
set -euo pipefail
gate=$1
shift
R=$HOME/code/leap-scratch/remote
GATE_ASKED=$(date +%s)
slot=
mkdir -p "$R/gate-queue"
ticket=$R/gate-queue/$(date +%s%N).$$
: > "$ticket"
trap 'rm -f "$ticket"' EXIT
# The oldest ticket of a live process: a CI's own, or an earlier one's that is still waiting (a dead one's is dropped).
first() {
  local t pid
  for t in $(ls "$R/gate-queue" | sort -n); do
    pid=${t##*.}
    if kill -0 "$pid" 2> /dev/null; then echo "$R/gate-queue/$t"; return; fi
    rm -f "$R/gate-queue/$t"
  done
}
while [ -z "$slot" ]; do
  if [ "$(first)" = "$ticket" ]; then
    for k in 0 1; do
      exec {fd}>> "$R/gate-slot.$k"
      if flock -n "$fd"; then slot=$k; break; fi
      exec {fd}>&-
    done
  fi
  [ -n "$slot" ] || sleep 10
done
rm -f "$ticket"
trap - EXIT
export GATE_SLOT=$slot GATE_ASKED GATE_STARTED=$(date +%s)
exec bash "$gate" "$@"
