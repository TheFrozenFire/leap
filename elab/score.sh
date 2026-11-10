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
KERNEL_THREADS=${KERNEL_THREADS:-8} "$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G -E KERNEL_THREADS \
  "$here/target/release/leap-elab" run "$ENV" "$CORPUS" "$EXPORT" "$out" -DmaxSynthPendingDepth=3 -DautoImplicit=false ${ONLY:+--only $ONLY}
python3 "$here/score.py" "$out" "$CORPUS"
