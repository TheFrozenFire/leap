#!/usr/bin/env bash
# deps-daily.sh [SHA]: one dependency validation (validate-deps.service, daily by validate-deps.timer): SHA (by
# default origin/main's head) checked out in ~/code/leap-deps, whose deps-lane.sh runs into
# ~/code/leap-scratch/validate-deps/MMDD-HHMM-SHORT. The checkout's path stays the same across runs, so that its
# builds on the pool's slots stay warm.
set -euo pipefail
repo=$HOME/code/leap
d=$HOME/code/leap-scratch/validate-deps
git -C "$repo" fetch -q origin
sha=$(git -C "$repo" rev-parse --verify "${1:-origin/main}^{commit}")
tree=$HOME/code/leap-deps
mkdir -p "$d"
[ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
git -C "$tree" checkout -q --detach -f "$sha"
git -C "$tree" clean -fdq
exec "$tree/bench/remote/deps-lane.sh" "$d/$(date +%m%d-%H%M)-${sha:0:9}"
