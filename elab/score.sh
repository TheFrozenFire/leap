#!/usr/bin/env bash
# score.sh OUT: elaborate the term-elab corpus, gating each declaration with leap-kernel, and print the scoreboard.
# Inputs (bench/term-elab.md): ENV (the elaborator's environment snapshot, with the elaboration data),
# CORPUS (corpus.jsonl, with the stock baseline.jsonl beside it) and EXPORT (all of Mathlib exported by ../bench/term-elab/export, the gate's trusted base).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$1
s=${SCRATCH:-$HOME/code/leap-scratch}
ENV=${ENV:-$s/snap/mathlib}
CORPUS=${CORPUS:-$s/term-elab/run2/corpus.jsonl} EXPORT=${EXPORT:-$s/term-elab/mathlib-binders.ndjson}
"$here/build.sh"
mkdir -p "$out"
(cd "$here/lean-meta" && lake build -q)
# Each declaration against what a build of its module sees, with the meta layer on Mathlib.
export LEAP_LEAN_PATH="$(cat "$s/pgo/mathlib-lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$s/term-elab/mathlib-modules/modules.txt"
KERNEL_THREADS=${KERNEL_THREADS:-8} "$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E KERNEL_THREADS -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$here/target/release/leap-elab" run "$ENV" "$CORPUS" "$EXPORT" "$out" -DmaxSynthPendingDepth=3 -DautoImplicit=false --module-env ${ONLY:+--only $ONLY}
python3 "$here/score.py" "$out" "$CORPUS"
