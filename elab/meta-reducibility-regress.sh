#!/usr/bin/env bash
# meta-reducibility-regress.sh BIN CORPUS OUT: source reducibility reaches interpreted norm_num.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3/source"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
(
  cd "$here/lean-meta"
  "$s/heavy-run" timeout 30 systemd-run --user --scope -q -p MemoryMax=4G lake env lean ReducibilityTests.lean
) > "$out/helper-test.log" 2>&1
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$here/meta-reducibility-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out/source/build" CompPoly > "$out/source/run.log" 2>&1
python3 - "$out" "$here/meta-reducibility-regress/stock-source-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
d = out / 'source'
assert 'PANIC' not in (d / 'run.log').read_text()
rows = list(map(json.loads, (d / 'build/status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Data.Bytes.Bias', 'CompPoly'], rows
expected = {(r['module'], r['name']): r['form'] for r in map(json.loads, oracle.read_text().splitlines())}
name = lambda ns: '.'.join(map(str, ns))
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
    assert r['kernelCheck']['status'] == r['proofChecks']['status'] == 'passed', r
    assert r['proofChecks']['originalAxioms'] == 0, r
    c = json.loads((d / 'build' / (r['module'] + '.checks.json')).read_text())
    assert c['proofChecks']['declarations'] == 'original', c['proofChecks']
    v = c['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    actual = {n: 'axiom' if n in axioms else 'as-is' for n in c['differential']['extra'] if n not in absent}
    stock = {n: form for (m, n), form in expected.items() if m == r['module']}
    assert actual == stock, (actual, stock)
    assert 'LeapReducibilityFixture.fieldSize.eq_1' not in actual, actual
print('interpreted norm_num preserves source reducibility; all public forms stock-equal; original proofs kernel-checked')
PY
