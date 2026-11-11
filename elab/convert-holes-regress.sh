#!/usr/bin/env bash
# convert-holes-regress.sh BIN CORPUS OUT: check conversion with deferred and explicit instance goals.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
run() {
  mkdir -p "$2"
  timeout 180 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
    "$bin" build "$1" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
    "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$2" CompPoly > "$2/run.log" 2>&1
}
run "$here/convert-holes-regress" "$out/valid"
for case in Unfilled Invalid; do
  mkdir -p "$out/$case-source" "$out/$case/deps/snap"
  cp "$here/convert-holes-regress/$case.lean" "$out/$case-source/CompPoly.lean"
  cp --reflink=auto -a "$out/valid/deps/snap/." "$out/$case/deps/snap/"
  run "$out/$case-source" "$out/$case"
done
python3 - "$out" "$here/convert-holes-regress" "$bin" <<'PY'
import json, subprocess, sys
from pathlib import Path
out, fixture, binary = map(Path, sys.argv[1:])
oracle = fixture / "stock-forms.jsonl"
for d in ['valid', 'Unfilled', 'Invalid']:
    assert 'PANIC' not in (out / d / 'run.log').read_text(), 'recovered Lean panic'
valid = list(map(json.loads, (out / 'valid/status.jsonl').read_text().splitlines()))
assert len(valid) == 1, valid
r = valid[0]
assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
assert r['kernelCheck']['status'] == r['proofChecks']['status'] == 'passed', r
assert r['kernelCheck']['constants'] == r['proofChecks']['theorems'] == 6, r
assert r['proofChecks']['originalAxioms'] == 0, r
cert = json.loads((out / 'valid/CompPoly.checks.json').read_text())
name = lambda parts: '.'.join(map(str, parts))
v = cert['visibility']
absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
assert not v['unknown'], v['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
expected = {r['name']: r['form'] for r in map(json.loads, oracle.read_text().splitlines())}
assert actual == expected, {n: (expected.get(n), actual.get(n)) for n in expected.keys() | actual.keys() if expected.get(n) != actual.get(n)}
for case, expected_reason in [('Unfilled', 'unsolved goals'), ('Invalid', 'type mismatch')]:
    rows = list(map(json.loads, (out / case / 'status.jsonl').read_text().splitlines()))
    assert len(rows) == 1 and rows[0]['status'] == 'failed', (case, rows)
    assert expected_reason in rows[0].get('reason', '').lower(), (case, rows)
stock, native = fixture / 'stock.bin', out / 'valid/CompPoly.bin'
full = subprocess.run([str(binary), 'equiv', str(stock), str(native)], check=True, capture_output=True, text=True)
(out / 'stock-differential.log').write_text(full.stdout)
assert full.stdout.splitlines()[-1] in ['equal', 'equal up to the renaming of hygienic names'], full.stdout
for name in expected:
    p = subprocess.run([str(binary), 'equiv-show', str(stock), str(native), name + '@type', '12'], check=True, capture_output=True, text=True)
    (out / (name + '.type.log')).write_text(p.stdout)
    assert p.stdout.splitlines()[-1] == 'no difference up to hygienic names', p.stdout
print(f"convert instance holes kernel-checked; all {len(expected)} public types/forms match stock; unfilled instance goal and invalid proof rejected; complete declarations stock-equal")
PY
