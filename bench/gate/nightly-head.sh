#!/usr/bin/env bash
# bench/gate/nightly-head.sh: the nightly check (nightly.sh) of origin/main's head, into
# ~/code/leap-scratch/nightly/main-MMDD-HHMM-SHORT, then the bisection of its new failures (nightly-bisect.py, into
# OUT/culprits.txt, which the infra agent routes to their owners); nightly.service runs it.
set -uo pipefail
git -C "$HOME/code/leap" fetch -q origin
sha=$(git -C "$HOME/code/leap" rev-parse origin/main)
out=$HOME/code/leap-scratch/nightly/main-$(date +%m%d-%H%M)-${sha:0:9}
status=0
bash "$HOME/code/leap/bench/gate/nightly.sh" "$sha" "$out" || status=$?
[ -s "$out/verdict.json" ] || exit 1
python3 -B "$HOME/code/leap/bench/gate/nightly-bisect.py" "$out" || exit 1
exit "$status"
