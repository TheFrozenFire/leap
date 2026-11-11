#!/usr/bin/env bash
# congr-replay-regress.sh BIN CORPUS OUT: check synchronous reuse of an asynchronous congruence realization.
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
  "$bin" build "$here/congr-replay-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/congr-replay-regress/stock-forms.jsonl" "$here/congr-replay-regress/stock-kinds.jsonl" <<'CHECK'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 1 and rows[0]['module'] == 'CompPoly', rows
row = rows[0]
assert row['status'] == 'built' and row['kernelOwnImports'] and not row['onStandIns'], row
assert row['kernelCheck']['status'] == row['proofChecks']['status'] == 'passed', row
assert row['kernelCheck']['constants'] == 33, row['kernelCheck']
assert row['proofChecks']['theorems'] == 19 and row['proofChecks']['originalAxioms'] == 0, row['proofChecks']
cert = json.loads((out / 'CompPoly.checks.json').read_text())
assert cert['proofChecks']['declarations'] == 'original', cert['proofChecks']
name = lambda parts: '.'.join(map(str, parts))
absent, axioms, unknown = (set(map(name, cert['visibility'][k])) for k in ['absent', 'axioms', 'unknown'])
assert not unknown, unknown
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
stock = {r['name']: r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
assert actual == stock, {n: (stock.get(n), actual.get(n)) for n in stock.keys() | actual.keys() if stock.get(n) != actual.get(n)}
proofs = cert['proofChecks']['theorems']
assert len({name(p['name']) for p in proofs}) == len(proofs), proofs
forms = {name(p['name']): p['exportedAs'] for p in proofs}
for parent, form in [('asyncOnly', 'as-is'), ('asyncThenSync', 'axiom'), ('syncThenAsync', 'axiom')]:
    assert forms[f'CongrReplay.{parent}.congr_simp'] == form, forms
records = [json.loads(r) for r in cert['differential']['extraRecords']]
kinds = {name(r['congrKinds']): r['kinds'] for r in records if 'congrKinds' in r}
stock_kinds = {name(r['congrKinds']): r['kinds'] for r in map(json.loads, Path(sys.argv[3]).read_text().splitlines())}
assert kinds == stock_kinds, (kinds, stock_kinds)
assert row['compatibilityChain'] != 'passed', row['compatibilityChain']
print('all 33 stock export names/forms agree; 19 original proofs retained once; all three congr-kind records agree; full compatibility unchecked')
CHECK
