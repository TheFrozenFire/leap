#!/usr/bin/env bash
# bench/gate/nightly-head.sh: the nightly check (nightly.sh) of origin/main's head, into
# ~/code/leap-scratch/nightly/main-MMDD-HHMM-SHORT; nightly.service runs it.
set -euo pipefail
git -C "$HOME/code/leap" fetch -q origin
sha=$(git -C "$HOME/code/leap" rev-parse origin/main)
exec bash "$HOME/code/leap/bench/gate/nightly.sh" "$sha" "$HOME/code/leap-scratch/nightly/main-$(date +%m%d-%H%M)-${sha:0:9}"
