#!/usr/bin/env bash
# realizations-regress.sh BIN CORPUS OUT: kernel-check a diamond of source imports and its local/imported
# equation realizations with a built elaborator and matching lean-meta image. The source overlay uses the pinned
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
python3 - "$out/build" <<'PY'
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
for module in ['CompPoly.Data.Classes.Serialize', 'CompPoly.Data.Classes.HasSize']:
    assert form(certificate(module), 'instBEqOfDecidableEq.eq_1') == 'axiom'
codec = certificate('CompPoly.Data.Bytes.Codec')
assert form(codec, 'RealizationFixture.importedBump.eq_1') == 'axiom'
assert form(codec, 'RealizationFixture.localBump.eq_1') == 'as-is'
assert form(codec, '_private.CompPoly.Data.Bytes.Codec.0.RealizationFixture.hiddenProof') == 'absent'
proofs = {'.'.join(map(str, p['name'])): p['exportedAs'] for p in codec['proofChecks']['theorems']}
assert proofs['RealizationFixture.importedBump.eq_1'] == 'axiom', proofs
assert proofs['RealizationFixture.localBump.eq_1'] == 'as-is', proofs
print('source-import diamond and original realized proofs kernel-checked; compatibility coverage remains unchecked')
PY
