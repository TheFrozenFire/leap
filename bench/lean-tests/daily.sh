#!/usr/bin/env bash
# daily.sh [SHA]: one run of Lean's test suite (lean-tests.service, daily by lean-tests.timer): SHA (by default
# origin/main's head) checked out in ~/code/leap-lean-tests, run.py's build in two shards at once on the pool (a
# remote-run each), then board.py, into ~/code/leap-scratch/lean-tests/runs/MMDD-HHMM-SHORT: board.md, passes.txt and,
# against the latest earlier run of an ancestor, newly-failing.txt. The checkout's path stays the same across runs, so
# that its builds on the pool's VMs stay warm.
set -euo pipefail
repo=$HOME/code/leap
git -C "$repo" fetch -q origin
sha=$(git -C "$repo" rev-parse --verify "${1:-origin/main}^{commit}")
tree=$HOME/code/leap-lean-tests
[ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
git -C "$tree" checkout -q --detach -f "$sha"
git -C "$tree" clean -fdq
out=$HOME/code/leap-scratch/lean-tests/runs/$(date +%m%d-%H%M)-${sha:0:9}
mkdir -p "$out"
echo "$sha" > "$out/revision"
cd "$tree"
pids=()
for k in 0 1; do
  bench/remote/remote-run python3 -B bench/lean-tests/run.py build "$out" "$k/2" > "$out/shard-$k.log" 2>&1 &
  pids+=($!)
done
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
python3 -B bench/lean-tests/board.py "$out" > /dev/null
exit $status
