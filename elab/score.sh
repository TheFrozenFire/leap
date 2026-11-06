#!/usr/bin/env bash
# score.sh OUT: elaborate the term-elab corpus, gate the results with leap-kernel, print the scoreboard.
# Inputs (bench/term-elab.md): ENV (the elaborator's environment snapshot), META (TermElab.lean meta),
# CORPUS (corpus.jsonl, with the stock baseline.jsonl beside it) and EXPORT (all of Mathlib exported by ../bench/term-elab/export, which the gate reads).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$1
s=${SCRATCH:-$HOME/code/leap-scratch}
ENV=${ENV:-$s/elab-work/env} META=${META:-$s/term-elab/meta.jsonl}
CORPUS=${CORPUS:-$s/term-elab/run2/corpus.jsonl} EXPORT=${EXPORT:-$s/term-elab/mathlib-binders.ndjson}
"$here/build.sh" && (cd "$here/gate" && cargo build --release -q)
mkdir -p "$out"
systemd-run --user --scope -q -p MemoryMax=16G "$here/target/release/leap-elab" run "$ENV" "$META" "$CORPUS" "$out" \
  -DmaxSynthPendingDepth=3 -DautoImplicit=false ${ONLY:+--only $ONLY}
KERNEL_THREADS=${KERNEL_THREADS:-8} flock "$s/heavy.lock" systemd-run --user --scope -q -p MemoryMax=20G \
  "$here/gate/target/release/leap-gate" "$EXPORT" "$out/fragments.ndjson" "$out/gate.jsonl"
python3 "$here/score.py" "$out" "$(dirname "$CORPUS")/baseline.jsonl"
