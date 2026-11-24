#!/usr/bin/env bash
# ground-truth.sh: the 8-core span's daily ground truth (bench/wall.py) at origin/main, on one xlarge pool VM, into
# ~/code/leap-scratch/ground-truth/MMDD-SHA (wall.jsonl, our runs' traces, and wall-report.py's report.txt), stock's
# spans from its per-module baseline with diagnostics measured on that VM type (ground-truth/stock-baseline, made with
# bench/file-build/baseline.sh under REMOTE_TYPE=xlarge remote-run). Then, on a
# worker VM, stock's peak memory on each project's guard closure (bench/file-build/stock-guard-memory.py) into
# ~/code/leap-scratch/baseline-run/guard-memory, and on an xlarge VM stock's kernel on each project's modules
# (bench/file-build/stock-kernel.sh) into ~/code/leap-scratch/baseline-run/kernel, for the projects whose stored
# measurement is stale (its key differs).
set -euo pipefail
repo=$HOME/code/leap
tree=$HOME/code/leap-ground-truth
s=$HOME/code/leap-scratch
git -C "$repo" fetch -q origin
sha=$(git -C "$repo" rev-parse --verify origin/main^{commit})
[ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
git -C "$tree" checkout -q --detach -f "$sha"
git -C "$tree" clean -fdq
out=$s/ground-truth/$(date +%m%d)-${sha:0:9}
mkdir -p "$out"
cd "$tree"
REMOTE_TYPE=xlarge "$tree/bench/remote/remote-run" python3 -B bench/wall.py . "$out" > "$out/remote.log" 2>&1
python3 -B bench/wall-report.py "$out" "$s/ground-truth/stock-baseline"
stale=$(for p in aeneas comppoly compstark; do
  [ "$(python3 -B bench/file-build/stock-guard-memory.py key "$p")" = "$(jq -r .key "$s/baseline-run/guard-memory/$p.json" 2>/dev/null)" ] || echo "$p"
done)
[ -z "$stale" ] || "$tree/bench/remote/remote-run" python3 -B bench/file-build/stock-guard-memory.py measure "$s/baseline-run/guard-memory" $stale \
  > "$out/stock-guard-memory.log" 2>&1
stale=$(for p in aeneas comppoly compstark; do
  [ "$(bench/file-build/stock-kernel.sh key "$p")" = "$(cat "$s/baseline-run/kernel/$p.key" 2>/dev/null)" ] || echo "$p"
done)
[ -z "$stale" ] || REMOTE_TYPE=xlarge "$tree/bench/remote/remote-run" bench/file-build/stock-kernel.sh "$s/baseline-run/kernel" $stale \
  > "$out/stock-kernel.log" 2>&1
python3 -B "$HOME/code/leap/bench/dashboard/collect.py" || true
