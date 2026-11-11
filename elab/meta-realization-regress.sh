#!/usr/bin/env bash
# meta-realization-regress.sh BIN CORPUS OUT: interpreted realizations retain proofs and declaration metadata.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  -E LEAP_TRACE_META=1 "$bin" build "$here/meta-realization-regress" \
  "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/meta-realization-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
stock = list(map(json.loads, Path(sys.argv[2]).read_text().splitlines()))
log = (out / 'run.log').read_text()
assert 'PANIC' not in log, log[-4000:]
rows = list(map(json.loads, (out / 'build/status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
    assert r['kernelCheck']['status'] == r['proofChecks']['status'] == 'passed', r
    assert r['proofChecks']['originalAxioms'] == 0, r
    cert = json.loads((out / 'build' / (r['module'] + '.checks.json')).read_text())
    assert cert['proofChecks']['declarations'] == 'original', cert['proofChecks']
    name = lambda parts: '.'.join(map(str, parts))
    visibility = cert['visibility']
    absent, axioms = (set(map(name, visibility[k])) for k in ['absent', 'axioms'])
    assert not visibility['unknown'], visibility['unknown']
    actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
    expected = {s['name']: s['form'] for s in stock if s['module'] == r['module']}
    assert actual == expected, (actual, expected)
    if r['module'] == 'CompPoly':
        proofs = {'.'.join(map(str, p['name'])) for p in cert['proofChecks']['theorems']}
        assert {'CongrKindsFixture.' + n for n in ['dependent.hcongr_2', 'imported', 'repeated']} <= proofs, proofs
        records = list(map(json.loads, (out / 'build/CompPoly.jsonl').read_text().splitlines()))
        assert sum(e.get('congrKinds') == ['CongrKindsFixture', 'dependent', 'hcongr_2'] for e in records) == 1, records
assert '[ext] Lean.Meta.congrKindsExt: 1 entries of CompPoly.Data.Option.Lemmas' in log, 'source declaration metadata was not imported'
print('interpreted heterogeneous congruence realization and repeated source queries checked with original proofs and persisted metadata; compatibility remains separately classified')
PY
