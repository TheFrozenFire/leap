#!/usr/bin/env bash
# sample.sh: the Lean-test sample the landing guard and the validation's selfhost part run, one test per line: of the
# tests the latest finished daily Lean-test run passed, those in the areas that keep regressing (by name: traces, try?,
# tasks, delab, #eval, grind, simp, match, deriving, linters), at most 100, spread evenly over them. Nothing when no
# daily run has finished.
set -euo pipefail
latest=$(ls -d "$HOME"/code/leap-scratch/lean-tests/runs/*/finished 2>/dev/null | sort | tail -1)
[ -n "$latest" ] || exit 0
awk '{print $2}' "$(dirname "$latest")/passes.txt" |
  grep -iE 'trace|try|task|delab|eval|grind|simp|match|deriv|lint' | awk '{a[NR] = $0} END {s = NR > 100 ? NR / 100 : 1; for (i = 1; i <= NR; i += s) print a[int(i)]}'
