#!/usr/bin/env bash
# Profile-guided build for this machine's processor: an instrumented elaborator elaborates a fixed tenth of the
# corpus (declarations 5, 15, 25, ...), and the profile it records steers the optimized build. Needs rustup's
# llvm-tools. Inputs as in score.sh.
set -euo pipefail
cd "$(dirname "$0")"
s=${SCRATCH:-$HOME/code/leap-scratch}
ENV=${ENV:-$s/elab-work/env} META=${META:-$s/term-elab/meta.jsonl} CORPUS=${CORPUS:-$s/term-elab/run2/corpus.jsonl}
host=$(rustc -vV | sed -n 's/^host: //p')
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
if [ ! -x "$profdata" ]; then
  echo "llvm-profdata not found; install it with: rustup component add llvm-tools" >&2
  exit 1
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
RUSTFLAGS="-Ctarget-cpu=native -Cprofile-generate=$work/profile" cargo build --release -q --target-dir target/pgo-generate
systemd-run --user --scope -q -p MemoryMax=16G target/pgo-generate/release/leap-elab run "$ENV" "$META" "$CORPUS" "$work/out" \
  -DmaxSynthPendingDepth=3 -DautoImplicit=false --only "$(seq -s, 5 10 990)" 2>/dev/null
"$profdata" merge -o "$work/merged.profdata" "$work/profile"
RUSTFLAGS="-Ctarget-cpu=native -Cprofile-use=$work/merged.profdata" cargo build --release -q
