#!/usr/bin/env bash
# validate-part.sh TREE OUT PART [MODULE...]: one part of validate.sh's suites, with the elaborator and the meta
# layer's image built in TREE (a leap checkout), into OUT:
#   term            the term-elab corpus as the verification board runs it (elab/score.sh's run, on the snapshot ENV
#                   as there): OUT/term, term.log;
#   verification-P  project P's part of the verification board (elab/verif-run.sh on $s/verif-elab):
#                   OUT/verification/{term,tac}/P, verification-P.log;
#   files-P         the file build of project P (bench/file-build/board.sh's build): OUT/files/P, files/P.log; with
#                   MODULEs, of those modules and the project modules they import.
#   rc-check        the elaborator built with lean-rt's `rc-check` feature (elab/target/rc), file-building for each
#                   project the modules of rc_modules below and the project modules they import: OUT/rc-check/P,
#                   rc-check/P.log, and rc-check/P.report when the run reported a reference-counting violation or a
#                   segmentation fault in the meta layer (either ends the build), with its stack; a failed build of
#                   that elaborator is every project's report.
set -euo pipefail
tree=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
part=$3
shift 3
s=${SCRATCH:-$HOME/code/leap-scratch}
bin=$tree/elab/target/release/leap-elab
image=$tree/elab/lean-meta/.lake/build/lib/lean
# The modules the rc-check part builds: Aeneas's ITreeWP tests, and per project the five modules whose meta layer ran
# the largest share of their instructions in IR (metaRuns.irRuntime of a full file build under LEAP_PROFILE_BUILD)
# among those whose builds with their imports are short.
declare -A rc_modules=(
  [aeneas]="Aeneas.Data.Coinductive.ITreeWP.Tests"
  [comppoly]="CompPoly.Data.MvPolynomial.Notation CompPoly.Univariate.NTTFast.Packed.Unrolled CompPoly.Fields.PrattCertificate CompPoly.Multivariate.Unlawful CompPoly.Fields.Montgomery.Native32Field"
  [compstark]="CompStark.Poseidon2.Unrolled CompStark.Poseidon2.PackedCorrectness CompStark.KoalaBear.Field CompStark.Sound.Johnson CompStark.Stark.ProgGen"
)
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
# file_build BIN P DIR [MODULE...]: BIN's file build of project P into DIR, its log in DIR.log.
file_build() {
  local bin=$1 p=$2 d=$3
  shift 3
  LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$image" "$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH \
    "$bin" build "${checkout[$p]}" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl" \
    "$s/kernel-deps/$p.ndjson" "$d" "$@" > "$d.log" 2>&1 || echo "build failed: $p" >> "$d.log"
}
case $part in
  term)
    # Each declaration against what a build of its module sees, with the meta layer on Mathlib.
    LEAP_LEAN_PATH="$(cat "$s/pgo/mathlib-lean-path.txt"):$image" LEAP_LEAN_IMPORTS="$s/term-elab/mathlib-modules/modules.txt" KERNEL_THREADS=8 \
      "$s/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E KERNEL_THREADS -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
      "$bin" run "${ENV:-$s/snap/mathlib}" "$s/term-elab/run2/corpus.jsonl" "$s/term-elab/mathlib-binders.ndjson" "$out/term" \
      -DmaxSynthPendingDepth=3 -DautoImplicit=false --module-env > "$out/term.log" 2>&1 || true
    ;;
  verification-*)
    # verif-run.sh on a view of $s/verif-elab with P's lines only.
    p=${part#verification-}
    view=$(mktemp -d)
    python3 -c 'import json, sys; sys.stdout.writelines(l for l in open(sys.argv[1]) if json.loads(l)["project"] == sys.argv[2])' \
      "$s/verif-elab/corpus.jsonl" "$p" > "$view/corpus.jsonl"
    ln -s "$s/verif-elab/$p-env" "$s/verif-elab/$p" "$s/verif-elab/baseline.jsonl" "$view/"
    "$tree/elab/verif-run.sh" "$view" "$out/verification" > "$out/verification-$p.log" 2>&1 || true
    rm -rf "$view"
    ;;
  files-*)
    p=${part#files-}
    mkdir -p "$out/files"
    file_build "$bin" "$p" "$out/files/$p" "$@"
    ;;
  rc-check)
    mkdir -p "$out/rc-check"
    if (cd "$tree/elab" && cargo build --release -q --features lean-rt/rc-check --target-dir target/rc) > "$out/rc-check/build.log" 2>&1; then
      for p in aeneas comppoly compstark; do
        # shellcheck disable=SC2086
        file_build "$tree/elab/target/rc/release/leap-elab" "$p" "$out/rc-check/$p" ${rc_modules[$p]}
        sed -nE '/^(rc-check: |segmentation fault in the meta layer)/,$p' "$out/rc-check/$p.log" | head -80 > "$out/rc-check/$p.report"
        [ -s "$out/rc-check/$p.report" ] || rm "$out/rc-check/$p.report"
      done
    else
      for p in aeneas comppoly compstark; do { echo "the rc-check build failed:"; tail -40 "$out/rc-check/build.log"; } > "$out/rc-check/$p.report"; done
    fi
    ;;
  *) echo "validate-part.sh: unknown part $part" >&2; exit 2 ;;
esac
