#!/usr/bin/env bash
# bench/gate/nightly-head.sh BRANCH: the nightly check (nightly.sh) of origin/BRANCH's head (main, or next while a Lean
# version's port lives there), into ~/code/leap-scratch/nightly/main-MMDD-HHMM-SHORT for main and
# ~/code/leap-scratch/nightly-BRANCH/BRANCH-MMDD-HHMM-SHORT for another branch, apart, so that each compares with its
# own previous nights; then the bisection of its new failures (nightly-bisect.py, into OUT/culprits.txt, which the infra
# agent routes to their owners). nightly.service runs it for main, nightly-next.service for next.
set -uo pipefail
branch=$1
git -C "$HOME/code/leap" fetch -q origin
sha=$(git -C "$HOME/code/leap" rev-parse "origin/$branch")
dir=$HOME/code/leap-scratch/nightly
[ "$branch" = main ] || dir+=-$branch
out=$dir/$branch-$(date +%m%d-%H%M)-${sha:0:9}
status=0
bash "$HOME/code/leap/bench/gate/nightly.sh" "$sha" "$out" || status=$?
[ -s "$out/verdict.json" ] || exit 1
python3 -B "$HOME/code/leap/bench/gate/nightly-bisect.py" "$out" || exit 1
exit "$status"
