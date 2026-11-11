#!/usr/bin/env bash
# meta-kind-regress.sh BIN CORPUS OUT: source-imported theorem kinds survive their axiom export forms.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 120 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$here/meta-kind-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
assert 'PANIC' not in (out / 'run.log').read_text()
rows = list(map(json.loads, (out / 'build/status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
    assert r['kernelCheck']['status'] == 'passed', r
    assert r['proofChecks']['status'] == 'passed' and r['proofChecks']['originalAxioms'] == 0, r
    cert = json.loads((out / 'build' / (r['module'] + '.checks.json')).read_text())
    assert cert['proofChecks']['declarations'] == 'original', cert['proofChecks']
    proofs = {'.'.join(map(str, p['name'])): p['exportedAs'] for p in cert['proofChecks']['theorems']}
    expected = 'OriginalKindFixture.' + ('twice_eq' if r['module'] != 'CompPoly' else 'imported_rule')
    assert proofs[expected] == 'axiom', proofs
print('imported theorem grind registration and proof checked with original bodies retained and exported as axioms; compatibility coverage remains explicit')
PY
