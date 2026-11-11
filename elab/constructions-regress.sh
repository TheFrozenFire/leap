#!/usr/bin/env bash
# constructions-regress.sh BIN CORPUS OUT: kernel-check recursive inductive constructions and their
# computational equations using a built elaborator and matching lean-meta image. CORPUS is a verification
# corpus as for verif.sh; the source fixture replaces CompPoly's root module.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
"$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/constructions-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out/status.jsonl" <<'PY'
import json, sys
rows = [json.loads(line) for line in open(sys.argv[1])]
assert len(rows) == 1, rows
row = rows[0]
assert row['module'] == 'CompPoly' and row['status'] == 'built', row
assert not row['onStandIns'] and row['kernelOwnImports'], row
assert row['kernelCheck']['status'] == 'passed' and row['kernelCheck']['constants'] > 0, row
assert row['proofChecks']['status'] == 'passed' and row['proofChecks']['originalAxioms'] == 0, row
print('recursive inductive constructions and computational equations kernel-checked')
PY
