#!/usr/bin/env bash
# sparse-cases-regress.sh BIN CORPUS OUT: kernel-check sparse matches, their metadata and helper names
# against an independent Lean 4.35 export. CORPUS is a verification corpus as for verif.sh.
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
  "$bin" build "$here/sparse-cases-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/sparse-cases-regress/stock-info.jsonl" <<'PY'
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
stock = list(map(json.loads, Path(sys.argv[2]).read_text().splitlines()))
forms = {r['name']: r['form'] for r in stock if 'name' in r}
name = lambda parts: '.'.join(map(str, parts))
visibility = cert['visibility']
absent = set(map(name, visibility['absent']))
axioms = set(map(name, visibility['axioms']))
assert not visibility['unknown'], visibility['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
diff = {n: (forms.get(n), actual.get(n)) for n in forms.keys() | actual.keys() if forms.get(n) != actual.get(n)}
assert not diff, diff
expected = [r for r in stock if 'sparseCasesOn' in r]
records = list(map(json.loads, (out / 'CompPoly.jsonl').read_text().splitlines()))
actual = [{k: list(map(name, v)) if k == 'ctors' else name(v) if isinstance(v, list) else v
           for k, v in r.items()} for r in records if 'sparseCasesOn' in r]
key = lambda r: json.dumps(r, sort_keys=True)
assert sorted(map(key, actual)) == sorted(map(key, expected)), (expected, actual)
assert any(r['sparseCasesOn'].endswith('select._sparseCasesOn_2') for r in actual), actual
assert any(r['sparseCasesOn'].startswith('_private.') for r in actual), actual
print(f"sparse matches kernel-checked; {len(forms)} exported names/forms and {len(expected)} sparse registrations match stock")
PY
