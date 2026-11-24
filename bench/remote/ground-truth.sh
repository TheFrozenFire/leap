#!/usr/bin/env bash
# ground-truth.sh: the 8-core span's daily ground truth (bench/wall.py) at origin/main, on one xlarge pool VM, into
# ~/code/leap-scratch/ground-truth/MMDD-SHA (wall.jsonl, our runs' traces, and wall-report.py's report.txt).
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
python3 -B bench/wall-report.py "$out" "$s/baseline-run/out"
python3 -B "$HOME/code/leap/bench/dashboard/collect.py" || true
