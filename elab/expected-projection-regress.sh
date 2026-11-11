#!/usr/bin/env bash
# expected-projection-regress.sh BIN CORPUS OUT: preserve projected result types across lambda-local instances.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
timeout 180 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/expected-projection-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 1, rows
r = rows[0]
assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
assert r['kernelCheck']['status'] == r['proofChecks']['status'] == 'passed', r
assert r['proofChecks']['originalAxioms'] == 0, r
PY
"$bin" equiv "$here/expected-projection-regress/stock.bin" "$out/CompPoly.bin" > "$out/stock-differential.log"
python3 - "$out" "$here/expected-projection-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
diagnostic = (out / 'stock-differential.log').read_text().splitlines()
assert diagnostic[-1] in ['equal', 'equal up to the renaming of hygienic names'], diagnostic
cert = json.loads((out / 'CompPoly.checks.json').read_text())
name = lambda parts: '.'.join(map(str, parts))
v = cert['visibility']
absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
assert not v['unknown'], v['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
expected = {r['name']: r['form'] for r in map(json.loads, oracle.read_text().splitlines())}
assert actual == expected, {n: (expected.get(n), actual.get(n)) for n in expected.keys() | actual.keys() if expected.get(n) != actual.get(n)}
print(f"projected result type kernel-checked; all declarations and {len(expected)} public forms match stock")
PY
