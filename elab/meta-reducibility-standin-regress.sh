#!/usr/bin/env bash
# meta-reducibility-standin-regress.sh BIN CORPUS OUT: fieldSize unfolding through a checked stock stand-in.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
python3 - "$corpus/comppoly-env/modules" "$s/projects/CompPoly" "$out/source" "$here/meta-reducibility-regress" <<'LINKS'
from pathlib import Path
import sys
modules, project, out, fixture = map(Path, sys.argv[1:])
names = (modules / 'modules.txt').read_text().splitlines()
imports = [[int(t.rstrip('pa')) for t in l.split()] for l in (modules / 'imports.txt').read_text().splitlines()]
# Preserve ownership for every downstream module, selecting only the two-module regression closure.
owned = {names.index('CompPoly.Fields.KoalaBear.Basic')}
for i, deps in enumerate(imports):
    if any(j in owned for j in deps):
        owned.add(i)
for i in owned:
    rel = Path(names[i].replace('.', '/') + '.lean')
    dest = out / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    if names[i] == 'CompPoly.Fields.KoalaBear.Basic':
        dest.write_text((fixture / 'InvalidDependency.lean').read_text())
    elif names[i] == 'CompPoly.Fields.KoalaBear.Ext5.QuinticIrreducible':
        dest.write_text((fixture / 'StandIn.lean').read_text())
    else:
        dest.symlink_to(project / rel)
LINKS
python3 "$here/../bench/file-build/kernel_base.py" "$corpus/comppoly-env/modules" "$out/source" "$out" \
  CompPoly.Fields.KoalaBear.Ext5.QuinticIrreducible
export LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt")"
mapfile -t kernel_roots < "$out/kernel-roots.txt"
"$s/heavy-run" timeout 600 systemd-run --user --scope -q -p MemoryMax=16G -E LEAN_PATH \
  "$here/../bench/term-elab/export/.lake/build/bin/leapexport" --export-unsafe "${kernel_roots[@]}" \
  > "$out/kernel.ndjson" 2> "$out/kernel-export.log"
export LEAP_LEAN_PATH="$LEAN_PATH:$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  "$bin" build "$out/source" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$out/kernel.ndjson" "$out/build" \
  CompPoly.Fields.KoalaBear.Ext5.QuinticIrreducible > "$out/run.log" 2>&1
python3 - "$out" "$here/meta-reducibility-regress/stock-standin-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out, oracle = map(Path, sys.argv[1:])
assert 'PANIC' not in (out / 'run.log').read_text()
rows = list(map(json.loads, (out / 'build/status.jsonl').read_text().splitlines()))
assert [r['module'] for r in rows] == ['CompPoly.Fields.KoalaBear.Basic', 'CompPoly.Fields.KoalaBear.Ext5.QuinticIrreducible'], rows
bad, result = rows
assert bad['status'] == 'failed' and bad['stage'] == 'elaborate' and 'True' in bad['reason'], bad
assert bad['standIn'] is True, bad
assert result['status'] == 'built' and result['onStandIns'] and not result['kernelOwnImports'], result
assert result['kernelCheck']['status'] == result['proofChecks']['status'] == 'passed', result
assert result['proofChecks']['originalAxioms'] == 0, result
assert result['compatibilityChain'] == 'unchecked', result
basic_import = [r for r in result['kernelImports'] if r['module'] == bad['module']]
assert len(basic_import) == 1 and basic_import[0]['source'] == 'stock-stand-in' and not basic_import[0]['kernelOwnImports'], basic_import
c = json.loads((out / 'build' / (result['module'] + '.checks.json')).read_text())
assert c['proofChecks']['declarations'] == 'original', c['proofChecks']
assert c['proofChecks']['theoremBodies'] == 'retained-in-module-bin', c['proofChecks']
assert c['proofChecks']['theorems'] == [{'name': ['LeapReducibilityFixture', 'standInFieldSize'], 'exportedAs': 'axiom'}], c['proofChecks']
name = lambda ns: '.'.join(map(str, ns))
v = c['visibility']
absent, axioms = (set(map(name, v[k])) for k in ['absent', 'axioms'])
assert not v['unknown'], v['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in c['differential']['extra'] if n not in absent}
stock = {r['name']: r['form'] for r in map(json.loads, oracle.read_text().splitlines())}
assert actual == stock, (actual, stock)
assert 'KoalaBear.fieldSize.eq_1' not in actual, actual
print('numeric fieldSize unfolding through stock stand-in checked with original proof and stock export forms; invalid dependency body rejected; stand-in chain remains explicit')
PY
