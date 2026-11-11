#!/usr/bin/env bash
# meta-grind-patterns-regress.sh BIN CORPUS OUT: grind ground arguments survive source records and imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3/source"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
(
  cd "$here/lean-meta"
  timeout 30 systemd-run --user --scope -q -p MemoryMax=4G lake env lean GrindPatternTests.lean
) > "$out/roundtrip.log" 2>&1
python3 - "$corpus/comppoly-env/modules" "$s/projects/CompPoly" "$out/source" "$here/meta-grind-patterns-regress" <<'LINKS'
from pathlib import Path
import sys
modules, project, out, fixture = map(Path, sys.argv[1:])
names = (modules / 'modules.txt').read_text().splitlines()
imports = [[int(t.rstrip('pa')) for t in l.split()] for l in (modules / 'imports.txt').read_text().splitlines()]
owned = {names.index('CompPoly.Data.ExtTreeMap.ExtTreeMap')}
for i, deps in enumerate(imports):
    if any(j in owned for j in deps):
        owned.add(i)
for i in owned:
    rel = Path(names[i].replace('.', '/') + '.lean')
    dest = out / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    if (fixture / rel).is_file():
        dest.write_text((fixture / rel).read_text())
    else:
        dest.symlink_to(project / rel)
LINKS
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
timeout 300 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  -E LEAP_TRACE_META_CLASSES=grind.ematch.instance "$bin" build "$out/source" \
  "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out/build" CompPoly.Multivariate.Unlawful > "$out/run.log" 2>&1
python3 - "$out" "$here/meta-grind-patterns-regress" <<'PY'
import json, sys
from pathlib import Path
out, fixture = map(Path, sys.argv[1:])
log = (out / 'run.log').read_text()
assert 'PANIC' not in log
rows = list(map(json.loads, (out / 'build/status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Data.ExtTreeMap.ExtTreeMap', 'CompPoly.Multivariate.Unlawful'], rows
expected = {(r['module'], r['name']): r['form'] for r in map(json.loads, (fixture / 'stock-forms.jsonl').read_text().splitlines())}
name = lambda ns: '.'.join(map(str, ns))
form_differences = []
for r in rows:
    assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
    assert r['kernelCheck']['status'] == r['proofChecks']['status'] == 'passed', r
    assert r['proofChecks']['originalAxioms'] == 0, r
    cert = json.loads((out / 'build' / (r['module'] + '.checks.json')).read_text())
    assert cert['proofChecks']['declarations'] == 'original', cert['proofChecks']
    v = cert['visibility']
    absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
    assert not v['unknown'], v['unknown']
    actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
    stock = {n: f for (m, n), f in expected.items() if m == r['module']}
    for n in sorted(actual.keys() | stock.keys()):
        if actual.get(n) != stock.get(n):
            form_differences.append({'module': r['module'], 'name': n, 'native': actual.get(n), 'stock': stock.get(n)})
records = list(map(json.loads, (out / 'build/CompPoly.Data.ExtTreeMap.ExtTreeMap.jsonl').read_text().splitlines()))
stock_patterns = list(map(json.loads, (fixture / 'stock-patterns.jsonl').read_text().splitlines()))
assert len(stock_patterns) == 2, stock_patterns
for stock in stock_patterns:
    native = next(r for r in records if r.get('ematch') == stock['ematch'])
    assert native['patterns'] == stock['patterns'], (native, stock)
zero = next(r for r in records if r.get('ematch') == ['LeapZeroFixture', 'noZero_zero'])
def ground(x):
    if isinstance(x, dict):
        if x.get('data') == [[['grind', 'ground_pat'], {'bool': True}]]:
            return True
        return any(map(ground, x.values()))
    return isinstance(x, list) and any(map(ground, x))
assert ground(zero['patterns']), zero
for theorem in ['Std.ExtTreeMap.getElem?_empty', 'LeapZeroFixture.not_mem_zero', 'LeapZeroFixture.noZero_zero']:
    assert '[grind.ematch.instance] ' + theorem + ':' in log, theorem
summary = {
    'source': 'replacement regression fixtures, not the original project modules',
    'metadata': 'passed', 'kernel': 'passed', 'originalProofs': 'passed',
    'constants': sum(r['kernelCheck']['constants'] for r in rows),
    'theorems': sum(r['proofChecks']['theorems'] for r in rows),
    'originalAxioms': 0, 'onStandIns': False,
    'publicForms': 'failed' if form_differences else 'passed',
    'formDifferences': form_differences,
}
(out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps(summary), flush=True)
assert not form_differences, form_differences
PY
