#!/usr/bin/env bash
# fun-ind-metadata-regress.sh BIN CORPUS OUT: kernel-check native functional principles through Lean tactics and source imports.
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
  "$bin" build "$here/fun-ind-metadata-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/fun-ind-metadata-regress" <<'CHECK'
import json, sys
from pathlib import Path
out, fixture = map(Path, sys.argv[1:])
assert 'PANIC' not in (out / 'run.log').read_text(), 'recovered Lean panic'
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
stock = {(r['module'], r['name']): r['form'] for r in map(json.loads, (fixture / 'stock-forms.jsonl').read_text().splitlines())}
name = lambda parts: '.'.join(map(str, parts))
actual_metadata = {}
for row in rows:
    assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
    assert row['kernelCheck']['status'] == row['proofChecks']['status'] == 'passed', row
    assert row['proofChecks']['originalAxioms'] == 0, row
    cert = json.loads((out / (row['module'] + '.checks.json')).read_text())
    v = cert['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
    expected = {n: f for (m, n), f in stock.items() if m == row['module']}
    assert actual == expected, {n: (expected.get(n), actual.get(n)) for n in expected.keys() | actual.keys() if expected.get(n) != actual.get(n)}
    for r in map(json.loads, (out / (row['module'] + '.jsonl')).read_text().splitlines()):
        # MapDeclarationExtension exports entries only for declarations in the public view.
        if 'funIndInfo' in r and name(r['funIndInfo']) in actual:
            r['funIndInfo'], r['funName'] = name(r['funIndInfo']), name(r['funName'])
            actual_metadata[r['funIndInfo']] = r
expected_metadata = {r['funIndInfo']: r for r in map(json.loads, (fixture / 'stock-metadata.jsonl').read_text().splitlines())}
assert actual_metadata == expected_metadata, (actual_metadata, expected_metadata)
print(f"functional induction/cases on source imports kernel-checked; all {len(stock)} exported forms and {len(expected_metadata)} metadata records match stock")
CHECK
