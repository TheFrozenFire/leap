#!/usr/bin/env bash
# bench/gate/gate.sh SHA OUT: the CI, the correctness gate a landing passes (land runs it on its merge), on SHA's tree:
# its shards at once, each a remote-run on a gate VM of its own (pool role gate), into OUT/NAME with its log in
# OUT/NAME.log; then the verdict (verdict.py: nothing in the CI's scope fails), OUT/verdict.txt, the exit status 0 when it
# passes. Three CIs run at a time, each taking a gate slot ($R/gate-slot.K) for its whole run; the others wait in arrival
# order (a ticket in $R/gate-queue, its name the asking time): a CI takes a free slot only when its ticket is the oldest
# of a live process's.
# Each run is a line of $R/gates.jsonl (the dashboard's velocity data): when it was asked for, when it got its slot and
# when it ended, the revision, the verdict and its number of failures, the shards' VM time and cost, how many shards
# started cold (on a VM stopped while idle, which a resume of minutes brings back) and the causes the CI covers
# (causes.json). OUT/shards.txt has a line per shard: its name, exit status, seconds, and cold or warm.
#   mathlib-1..3  cold leap builds of select.py's Mathlib shards, each in its project's workspace with that project's
#                 representatives, compared with stock (shard-mathlib.sh)
#   core-tests    select.py's Lean core slice with IR, then its Lean tests (shard-core-tests.sh): OUT/core, OUT/tests
#   verus         the kernel's Verus gate (shard-verus.sh), when the candidate changes kernel/src/verified_*.rs or
#                 kernel/verification/: OUT/verus
set -euo pipefail
sha=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
R=$HOME/code/leap-scratch/remote
echo "$sha" > "$out/revision"
asked=$(date +%s)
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
    for k in 0 1 2; do
      exec {fd}>> "$R/gate-slot.$k"
      if flock -n "$fd"; then slot=$k; break; fi
      exec {fd}>&-
    done
  fi
  [ -n "$slot" ] || sleep 10
done
rm -f "$ticket"
started=$(date +%s)
tree=$(mktemp -d /tmp/gate.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
trap 'git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
cd "$tree"
shard() {
  local name=$1 t=$SECONDS status=0
  shift
  # On the gate VMs, whoever calls: land runs with its caller's own VM in REMOTE_VM, which remote-run would take.
  env -u REMOTE_VM REMOTE_TYPE=xlarge bench/remote/remote-run "$@" > "$out/$name.log" 2>&1 || status=$?
  echo "$name $status $((SECONDS - t)) $(grep -q '^remote: resuming .*, stopped while idle$' "$out/$name.log" && echo cold || echo warm)" >> "$out/shards.txt"
}
: > "$out/shards.txt"
pids=()
for k in 1 2 3; do
  shard "mathlib-$k" bench/gate/shard-mathlib.sh "$out/mathlib-$k" "bench/gate/mathlib-$k.txt" "$(cat "bench/gate/workspace-$k.txt")" &
  pids+=($!)
done
shard core-tests bench/gate/shard-core-tests.sh "$out" &
pids+=($!)
# The kernel's Verus gate, for a candidate that changes its verified code or its proofs (against main, where it forked).
if git diff --name-only "$(git -C "$HOME/code/leap" merge-base origin/main "$sha")" "$sha" |
    grep -qE '^kernel/(src/verified_[^/]*\.rs|verification/)'; then
  shard verus bench/gate/shard-verus.sh "$out" &
  pids+=($!)
fi
wait "${pids[@]}"
status=0
python3 -B bench/gate/verdict.py "$out" || status=$?
ended=$(date +%s)
seconds=$(awk '{s += $3} END {print s + 0}' "$out/shards.txt")
jq -nc --argjson asked "$asked" --argjson started "$started" --argjson ended "$ended" --arg revision "$sha" \
  --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --argjson failures "$(jq '.failures | length' "$out/verdict.json")" \
  --argjson vmSeconds "$seconds" --argjson cold "$(grep -c ' cold$' "$out/shards.txt")" --argjson covered "$(jq .covered bench/gate/causes.json)" --argjson causes "$(jq .causes bench/gate/causes.json)" \
  '{asked: $asked, started: $started, ended: $ended, revision: $revision, pass: $pass, failures: $failures,
    vmSeconds: $vmSeconds, dollars: ($vmSeconds / 3600 * 0.20), cold: $cold, covered: $covered, causes: $causes}' >> "$R/gates.jsonl"
cat "$out/verdict.txt"
exit "$status"
