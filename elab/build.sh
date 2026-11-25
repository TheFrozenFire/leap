#!/usr/bin/env bash
# Profile-guided build for x86-64-v3 (-Ctarget-cpu=x86-64-v3, the AVX2 level that the host's Zen 2 and the Boat VMs' Zen
# 4c and Zen 5 all run, so that the build's machine does not change the binary): an instrumented elaborator elaborates a
# fixed tenth of the corpus (declarations 5, 15, 25, ...) and Mathlib tactic declarations with the meta layer on, and
# the profile it records steers the optimized build. Needs rustup's llvm-tools. Inputs as in score.sh.
set -euo pipefail
cd "$(dirname "$0")"
s=${SCRATCH:-$HOME/code/leap-scratch}
ENV=${ENV:-$s/snap/mathlib} CORPUS=${CORPUS:-$s/term-elab/run2/corpus.jsonl}
host=$(rustc -vV | sed -n 's/^host: //p')
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
if [ ! -x "$profdata" ]; then
  echo "llvm-profdata not found; install it with: rustup component add llvm-tools" >&2
  exit 1
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Cprofile-generate=$work/profile" cargo build --profile measure -q --target-dir target/pgo-generate
EXPORT=${EXPORT:-$s/term-elab/mathlib-binders.ndjson}
"$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G target/pgo-generate/measure/leap-elab run "$ENV" "$CORPUS" "$EXPORT" "$work/out" \
  -DmaxSynthPendingDepth=3 -DautoImplicit=false --only "$(seq -s, 5 10 990)" > "$work/term.log" 2>&1 || { echo "build.sh: the term training run failed, which loses its profile:" >&2; tail -3 "$work/term.log" >&2; exit 1; }
# The meta layer's interpreter: Mathlib tactic declarations (none of the boards'), elaborated with the meta layer on
# Mathlib's IR, whose load runs Lean's initializers from IR too.
(cd lean-meta && lake build -q)
LEAP_LEAN_PATH="$(cat "$s/pgo/mathlib-lean-path.txt"):$PWD/lean-meta/.lake/build/lib/lean" LEAP_LEAN_IMPORTS="$s/term-elab/mathlib-modules/modules.txt" \
  "$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS target/pgo-generate/measure/leap-elab run "$ENV" "$s/pgo/meta-train-451.jsonl" "$EXPORT" "$work/meta" \
  -DmaxSynthPendingDepth=3 -DautoImplicit=false --module-env > "$work/meta.log" 2>&1 || { echo "build.sh: the meta-layer training run failed, which loses its profile:" >&2; tail -3 "$work/meta.log" >&2; exit 1; }
"$profdata" merge -o "$work/merged.profdata" "$work/profile"
RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Cprofile-use=$work/merged.profdata" cargo build --profile measure -q
