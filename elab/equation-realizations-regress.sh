#!/usr/bin/env bash
# equation-realizations-regress.sh BIN CORPUS OUT: check nested matcher exports from equation realization through a source import.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/equation-realizations-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/equation-realizations-regress/stock-forms.jsonl" <<'CHECK'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
stock = {(r['module'], r['name']): r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
name = lambda parts: '.'.join(map(str, parts))
for row in rows:
    assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
    assert row['kernelCheck']['status'] == 'passed', row
    assert row['proofChecks']['status'] == ('passed' if row['proofChecks']['theorems'] else 'vacuous'), row
    assert row['proofChecks']['originalAxioms'] == 0, row
    assert row['compatibilityChain'] != 'passed', row
    cert = json.loads((out / (row['module'] + '.checks.json')).read_text())
    assert cert['proofChecks']['declarations'] == 'original', cert['proofChecks']
    checks = cert['compatibility']['checks']
    assert checks['importAccess']['status'] == checks['extensionCoverage']['status'] == 'unchecked', checks
    v = cert['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
    expected = {n: f for (m, n), f in stock.items() if m == row['module']}
    assert actual == expected, {n: (expected.get(n), actual.get(n)) for n in expected.keys() | actual.keys() if expected.get(n) != actual.get(n)}
    if row['module'] == 'CompPoly':
        private = '_private.CompPoly.0.EquationContextFixture.'
        proofs = {name(p['name']): p['exportedAs'] for p in cert['proofChecks']['theorems']}
        for parent in ['ignoreProof', 'readIndex', 'choose']:
            assert proofs[private + parent + '.match_1.eq_1'] == 'as-is', proofs
            assert 'EquationContextFixture.' + parent + '.eq_1' in axioms, axioms
            assert private + parent + '.match_1.splitter' not in absent | axioms, v
        assert proofs[private + 'choose.match_1.eq_2'] == 'as-is', proofs
print(f"source-import equation and matcher exports match all {len(stock)} stock names/forms; original proofs checked; compatibility coverage remains unchecked")
CHECK
