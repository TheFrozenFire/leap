#!/usr/bin/env bash
# induction-using-regress.sh BIN CORPUS OUT: kernel-check applied, named, local and lambda
# eliminators in induction/cases using clauses with an existing binary and matching meta image.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/induction-using-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/induction-using-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 1, rows
row = rows[0]
assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
assert row['kernelCheck']['status'] == 'passed', row
assert row['proofChecks']['status'] == 'passed' and row['proofChecks']['originalAxioms'] == 0, row
cert = json.loads((out / 'CompPoly.checks.json').read_text())
stock = {r['name']: r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
name = lambda parts: '.'.join(map(str, parts))
visibility = cert['visibility']
absent = set(map(name, visibility['absent']))
axioms = set(map(name, visibility['axioms']))
assert not visibility['unknown'], visibility['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
diff = {n: (stock.get(n), actual.get(n)) for n in stock.keys() | actual.keys() if stock.get(n) != actual.get(n)}
assert not diff, diff
print(f"using-clause eliminators kernel-checked; all {len(stock)} exported names/forms match stock")
PY
