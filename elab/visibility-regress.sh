#!/usr/bin/env bash
# visibility-regress.sh BIN CORPUS OUT: kernel-check syntax-definition exposure and private inductive
# exports with a built elaborator and matching lean-meta image. CORPUS is a verification corpus as
# for verif.sh; this fixture replaces CompPoly's root and does not invoke source-built macros.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
"$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/visibility-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/visibility-regress/stock-forms.jsonl" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 1, rows
row = rows[0]
assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
assert row['kernelCheck']['status'] == 'passed', row
assert row['proofChecks']['status'] == 'passed' and row['proofChecks']['originalAxioms'] == 0, row
cert = json.loads((out / 'CompPoly.checks.json').read_text())
name = lambda parts: '.'.join(map(str, parts))
produced = set(cert['differential']['extra'])
forms = cert['visibility']
absent, axioms, unknown = (set(map(name, forms[k])) for k in ['absent', 'axioms', 'unknown'])
def form(n):
    assert n in produced and n not in unknown, n
    return 'absent' if n in absent else 'axiom' if n in axioms else 'as-is'
ns = 'LeapVisibilityRegress.'
for n, expected in [('hiddenParser', 'axiom'), ('exposedParser', 'as-is'),
                    ('hiddenMacro', 'axiom'), ('exposedMacro', 'as-is'),
                    ('exposedRules', 'axiom'), ('sectionMacro', 'axiom'),
                    ('hiddenSectionMacro', 'axiom'), ('hiddenRules', 'axiom'),
                    ('hiddenMetaDefinition', 'axiom'), ('exposedDefinition', 'as-is'),
                    ('metaSectionMacro', 'as-is'), ('hiddenMetaSectionMacro', 'axiom'),
                    ('metaHiddenRules', 'as-is')]:
    assert form(ns + n) == expected, (n, form(ns + n), expected)
records = list(map(json.loads, (out / 'CompPoly.jsonl').read_text().splitlines()))
macros = {name(r['macro']): name(r['decl']) for r in records if 'macro' in r}
# `macro` forwards attributes to its parser, while its generated `macro_rules` uses section exposure.
for n, expected in [('hiddenMacro', 'axiom'), ('exposedMacro', 'axiom'),
                    ('exposedRules', 'as-is'), ('sectionMacro', 'axiom'),
                    ('hiddenSectionMacro', 'axiom'), ('hiddenRules', 'axiom'),
                    ('metaSectionMacro', 'as-is'), ('hiddenMetaSectionMacro', 'as-is'),
                    ('metaHiddenRules', 'axiom')]:
    assert form(macros[ns + n]) == expected, (n, macros[ns + n], expected)
prefix = '_private.CompPoly.0.' + ns
for n in ['HiddenTree', 'HiddenTree.leaf', 'HiddenTree.node', 'HiddenTree.rec',
          'HiddenShape', 'HiddenShape.mk', 'HiddenShape.rec']:
    assert form(prefix + n) == 'as-is', n
for n in ['HiddenTree.casesOn', 'HiddenTree.below', 'HiddenTree.brecOn', 'HiddenShape.size']:
    assert form(prefix + n) == 'absent', n
proofs = {name(p['name']): p['exportedAs'] for p in cert['proofChecks']['theorems']}
assert proofs[ns + 'originalProof'] == 'axiom', proofs
# Independent Lean 4.35 export of this fixture, including every exported name and form.
stock = {r['name']: r['form'] for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
forms = cert['visibility']
absent = set(map(name, forms['absent']))
axioms = set(map(name, forms['axioms']))
assert not forms['unknown'], forms['unknown']
actual = {n: 'axiom' if n in axioms else 'as-is' for n in cert['differential']['extra'] if n not in absent}
diff = {n: (stock.get(n), actual.get(n)) for n in stock.keys() | actual.keys() if stock.get(n) != actual.get(n)}
assert not diff, diff
print('syntax exposure and private inductive forms checked; original proofs kernel-checked')
PY
