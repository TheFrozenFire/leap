#!/usr/bin/env bash
# meta-options-regress.sh BIN CORPUS OUT: source and tactic-local options survive native/IR re-entry.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
(
  cd "$here/lean-meta"
  "$s/heavy-run" timeout 30 systemd-run --user --scope -q -p MemoryMax=4G lake env lean OptionsTests.lean
) > "$out/helper-test.log" 2>&1
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$here/meta-options-regress" \
  "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/meta-options-regress" <<'PY'
import json, sys
from pathlib import Path
out, fixture = map(Path, sys.argv[1:])
assert 'PANIC' not in (out / 'run.log').read_text()
rows = list(map(json.loads, (out / 'build/status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Data.Option.Lemmas', 'CompPoly'], rows
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
    assert r['kernelCheck']['status'] == 'passed', r
    assert r['proofChecks']['status'] == ('passed' if r['module'] == 'CompPoly' else 'vacuous'), r
    assert r['proofChecks']['originalAxioms'] == 0, r
    cert = json.loads((out / 'build' / (r['module'] + '.checks.json')).read_text())
    assert cert['proofChecks']['declarations'] == 'original', cert['proofChecks']
records = list(map(json.loads, (out / 'build/CompPoly.jsonl').read_text().splitlines()))
principles = {'.'.join(e['funIndInfo']) for e in records if 'funIndInfo' in e}
expected = {'LeapOptionsFixture.' + f + '.' + mode for f, mode in [
    ('baseline', 'induct_unfolding'), ('sourceScope', 'induct'),
    ('commandScope', 'induct'), ('tacticScope', 'induct'), ('recovery', 'induct_unfolding')]}
assert principles == expected, (principles, expected)
metadata = {}
for record in records:
    if 'funIndInfo' in record:
        record = dict(record)
        for key in ['funIndInfo', 'funName']:
            record[key] = '.'.join(record[key])
        metadata[record['funIndInfo']] = record
stock = {r['funIndInfo']: r for r in map(json.loads, (fixture / 'stock-metadata.jsonl').read_text().splitlines())}
assert metadata == stock, (metadata, stock)
print('source, command-local and tactic-local options select the stock functional principles; error recovery restores enclosing options; all five metadata records stock-equal; original proofs kernel-checked')
PY
