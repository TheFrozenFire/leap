#!/usr/bin/env bash
# projections-regress.sh BIN CORPUS OUT: kernel-check dependent projection types, theorem kinds and
# computational projections with a built elaborator and matching lean-meta image. CORPUS is a
# verification corpus as for verif.sh; this fixture replaces CompPoly's root module.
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
  "$bin" build "$here/projections-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/projections-regress/stock-forms.jsonl" <<'PY'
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
name = lambda parts: '.'.join(map(str, parts))
proofs = {name(p['name']): p['exportedAs'] for p in cert['proofChecks']['theorems']}
ns = 'LeapProjectionRegress.'
for n in ['PredicateField.holds', 'CanonicalRemainder.remainder_is_canonical',
          'DependentType.holds', 'ProofField.proof', 'proofField_holds', 'dataField_value']:
    assert proofs[ns + n] == 'axiom', (n, proofs)
forms = cert['visibility']
hidden = {name(n) for k in ['absent', 'axioms', 'unknown'] for n in forms[k]}
produced = set(cert['differential']['extra'])
for n in ['PredicateField.predicate', 'CanonicalRemainder.remainder', 'CanonicalRemainder.canonical',
          'DependentType.carrier', 'DependentType.predicate', 'DependentType.value',
          'ProofField.statement', 'DataField.carrier', 'DataField.value']:
    n = ns + n
    assert n in produced and n not in proofs and n not in hidden, n
# Independent Lean 4.35 export of this fixture, including every exported name and form.
stock = {r['name']: r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
forms = cert['visibility']
absent = set(map(name, forms['absent']))
axioms = set(map(name, forms['axioms']))
assert not forms['unknown'], forms['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
diff = {n: (stock.get(n), actual.get(n)) for n in stock.keys() | actual.keys() if stock.get(n) != actual.get(n)}
assert not diff, diff
print('dependent proof projections and computational projections kernel-checked')
PY
