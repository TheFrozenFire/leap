#!/usr/bin/env bash
# expected-type-regress.sh BIN CORPUS OUT: check indexing predicates, monadic result inference and explicit proof rejection.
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
  systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
    "$bin" build "$1" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
    "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$2" CompPoly > "$2/run.log" 2>&1
}
run "$here/expected-type-regress" "$out/valid"
mkdir -p "$out/invalid-source" "$out/invalid/deps/snap"
cp "$here/expected-type-regress/Invalid.lean" "$out/invalid-source/CompPoly.lean"
cp --reflink=auto -a "$out/valid/deps/snap/." "$out/invalid/deps/snap/"
run "$out/invalid-source" "$out/invalid"
python3 - "$out" "$here/expected-type-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
for d in ['valid', 'invalid']:
    assert 'PANIC' not in (out / d / 'run.log').read_text(), 'recovered Lean panic'
valid = list(map(json.loads, (out / 'valid/status.jsonl').read_text().splitlines()))
assert len(valid) == 1, valid
r = valid[0]
assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
assert r['kernelCheck']['status'] == r['proofChecks']['status'] == 'passed', r
assert r['proofChecks']['originalAxioms'] == 0, r
cert = json.loads((out / 'valid/CompPoly.checks.json').read_text())
name = lambda parts: '.'.join(map(str, parts))
v = cert['visibility']
absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
assert not v['unknown'], v['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
expected = {r['name']: r['form'] for r in map(json.loads, oracle.read_text().splitlines())}
assert actual == expected, {n: (expected.get(n), actual.get(n)) for n in expected.keys() | actual.keys() if expected.get(n) != actual.get(n)}
invalid = list(map(json.loads, (out / 'invalid/status.jsonl').read_text().splitlines()))
assert len(invalid) == 1 and invalid[0]['status'] == 'failed', invalid
assert invalid[0].get('reason', '').startswith('failed to synthesize (GetElem '), invalid
print(f"expected-type propagation kernel-checked; all {len(expected)} public forms match stock; invalid index proof rejected")
PY
