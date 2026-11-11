#!/usr/bin/env bash
# realizations-regress.sh BIN CORPUS OUT: kernel-check a diamond of source imports and its local/imported
# equation realizations with a built elaborator and matching lean-meta image. StockForms.lean reads the public
# forms of the fixture modules compiled separately by stock Lean; stock-forms.jsonl retains that oracle. The
# asserted equations exercise asynchronous proofs, synchronous definitions and Elab.async=false. The overlay uses the pinned
# CompPoly import layout; certificates are checked directly, without asserting global compatibility.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
python3 - "$s/projects/CompPoly" "$here/realizations-regress" "$out/project" <<'PY'
from pathlib import Path
import sys
source, fixture, target = map(Path, sys.argv[1:])
assert not target.exists(), 'use a fresh output directory'
for p in [source / 'CompPoly.lean', *(source / 'CompPoly').rglob('*.lean')]:
    rel = p.relative_to(source)
    dest = target / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    replacement = fixture / rel
    if replacement.exists():
        dest.write_text(replacement.read_text())
    else:
        dest.symlink_to(p)
PY
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
"$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$out/project" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out/build" CompPoly.Data.Bytes.Vector > "$out/run.log" 2>&1
python3 - "$out/build" "$here/realizations-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 4, rows
for row in rows:
    assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
    assert row['kernelCheck']['status'] == 'passed', row
    assert row['proofChecks']['status'] == 'passed' and row['proofChecks']['originalAxioms'] == 0, row
    checks = row['compatibility']['checks']
    assert checks['importAccess']['status'] == checks['extensionCoverage']['status'] == 'unchecked', row
    assert row['compatibilityChain'] != 'passed', row
def certificate(module):
    return json.loads((out / (module + '.checks.json')).read_text())
def form(cert, name):
    v = cert['visibility']
    parts = name.split('.')
    names = lambda field: [[str(c) for c in n] for n in v[field]]
    assert parts not in names('unknown'), (name, v)
    return 'absent' if parts in names('absent') else 'axiom' if parts in names('axioms') else 'as-is'
oracle = {(r['module'], r['name']): r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
# Every fixture declaration is new relative to the replaced corpus modules, so the
# diagnostic extras provide its complete native inventory, including absent helpers.
absent = {'CompPoly.Data.Bytes.Codec': {'_private.CompPoly.Data.Bytes.Codec.0.RealizationFixture.hiddenProof'}}
for row in rows:
    module = row['module']
    cert = certificate(module)
    expected = {name: value for (owner, name), value in oracle.items() if owner == module}
    assert expected, module
    actual_names = set(cert['differential']['extra'])
    assert actual_names == set(expected) | absent.get(module, set()), (module, actual_names, expected)
    for name, expected_form in expected.items():
        actual = form(cert, name)
        assert actual == expected_form, (module, name, actual, expected_form)
    for name in absent.get(module, set()):
        assert form(cert, name) == 'absent', (module, name)
codec = certificate('CompPoly.Data.Bytes.Codec')
proofs = {'.'.join(map(str, p['name'])): p['exportedAs'] for p in codec['proofChecks']['theorems']}
for name in ['RealizationFixture.importedBump.eq_1', 'RealizationFixture.localBump.eq_1']:
    assert proofs[name] == oracle[('CompPoly.Data.Bytes.Codec', name)], proofs
print('source-import diamond, complete fixture public names/forms and original realized proofs checked; compatibility coverage remains unchecked')
PY
