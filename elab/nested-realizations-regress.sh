#!/usr/bin/env bash
# nested-realizations-regress.sh BIN CORPUS OUT: check nested matcher realization export forms.
# The source snapshot is checked against independent Lean 4.35 public exports, including auxiliaries.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
mkdir "$out/source"
cp "$here/nested-realizations-regress/CompPoly.lean" "$out/source/CompPoly.lean"
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$out/source" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/nested-realizations-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 1, rows
row = rows[0]
assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
assert row['kernelCheck']['status'] == 'passed', row
assert row['proofChecks']['status'] == 'passed' and row['proofChecks']['originalAxioms'] == 0, row
assert row['compatibilityChain'] != 'passed', row
cert = json.loads((out / 'CompPoly.checks.json').read_text())
name = lambda parts: '.'.join(map(str, parts))
absent, axioms, unknown = (set(map(name, cert['visibility'][k])) for k in ['absent', 'axioms', 'unknown'])
assert not unknown, unknown
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
stock = {r['name']: r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
assert actual == stock, {n: (stock.get(n), actual.get(n)) for n in stock.keys() | actual.keys() if stock.get(n) != actual.get(n)}
prefix = '_private.CompPoly.0.NestedRealizationFixture.'
assert prefix + 'exposed.match_1._arg_pusher' in absent, absent
for suffix in ['eq_1', 'eq_2', 'splitter', '_arg_pusher']:
    assert prefix + 'hidden.match_1.' + suffix in absent, absent
proofs = {name(p['name']): p['exportedAs'] for p in cert['proofChecks']['theorems']}
for suffix in ['eq_1', 'eq_2']:
    assert proofs[prefix + 'exposed.match_1.' + suffix] == 'as-is', proofs
assert proofs['NestedRealizationFixture.exposed.eq_def'] == 'axiom', proofs
assert proofs[prefix + 'hidden.eq_def'] == 'absent', proofs
print('nested matcher exports match the complete stock oracle; original proofs checked; compatibility coverage remains unchecked')
PY
