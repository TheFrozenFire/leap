#!/usr/bin/env bash
# exposure-regress.sh BIN CORPUS OUT: kernel-check equation names through public and private imports.
# The six-module source overlay preserves the corpus import graph; its public names/forms are compared
# with the independent Lean 4.35 snapshot in exposure-regress/stock-forms.jsonl.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
python3 - "$s/projects/CompStark" "$here/exposure-regress" "$out/project" <<'PY'
from pathlib import Path
import sys
source, fixture, target = map(Path, sys.argv[1:])
assert not target.exists(), 'use a fresh output directory'
for p in [source / 'CompStark.lean', *(source / 'CompStark').rglob('*.lean')]:
    rel = p.relative_to(source)
    dest = target / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    replacement = fixture / rel
    if replacement.exists():
        dest.write_text(replacement.read_text())
    else:
        dest.symlink_to(p)
PY
export LEAP_LEAN_PATH="$(cat "$corpus/compstark-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/compstark/imports.txt"
systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$out/project" "$corpus/compstark-env/modules" "$corpus/compstark-env/meta" \
  "$s/parse/stock/compstark/export.jsonl" "$s/kernel-deps/compstark.ndjson" "$out/build" CompStark.Merkle.Packed > "$out/run.log" 2>&1
python3 - "$out/build" "$here/exposure-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 6, rows
oracle = {(r['module'], r['name']): r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
private = '_private.CompStark.Merkle.Packed.0.'
for row in rows:
    assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
    assert row['kernelCheck']['status'] == ('passed' if row['kernelCheck']['constants'] else 'vacuous'), row
    assert row['proofChecks']['status'] == ('passed' if row['proofChecks']['theorems'] else 'vacuous'), row
    assert row['proofChecks']['originalAxioms'] == 0, row
    assert row['compatibilityChain'] != 'passed', row
    module = row['module']
    cert = json.loads((out / (module + '.checks.json')).read_text())
    name = lambda parts: '.'.join(map(str, parts))
    absent, axioms, unknown = (set(map(name, cert['visibility'][k])) for k in ['absent', 'axioms', 'unknown'])
    assert not unknown, (module, unknown)
    expected = {n: f for (m, n), f in oracle.items() if m == module}
    actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
    assert actual == expected, (module, actual, expected)
    if module == 'CompStark.Merkle.Packed':
        assert absent == {private + 'privatePath', private + 'publicPath'}, absent
        proofs = {name(p['name']): p['exportedAs'] for p in cert['proofChecks']['theorems']}
        assert proofs[private + 'OwnershipFixture.privateBump.eq_1'] == 'as-is', proofs
        assert proofs['OwnershipFixture.publicBump.eq_1'] == 'as-is', proofs
print('public/private import paths, complete fixture public forms and original proofs checked; compatibility coverage remains unchecked')
PY
