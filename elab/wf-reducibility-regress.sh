#!/usr/bin/env bash
# wf-reducibility-regress.sh BIN CORPUS OUT: check well-founded reducibility defaults, explicit
# overrides and realized equation tags against independent stock Lean 4.35 metadata.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
export LEAP_LEAN_IMPORTS="$corpus/comppoly/imports.txt"
systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" build "$here/wf-reducibility-regress" "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out" CompPoly > "$out/run.log" 2>&1
python3 - "$out" "$here/wf-reducibility-regress/stock-red.jsonl" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
rows = list(map(json.loads, (out / 'status.jsonl').read_text().splitlines()))
assert len(rows) == 1, rows
row = rows[0]
assert row['status'] == 'built' and not row['onStandIns'] and row['kernelOwnImports'], row
assert row['kernelCheck']['status'] == 'passed', row
assert row['proofChecks']['status'] == 'passed' and row['proofChecks']['originalAxioms'] == 0, row
records = list(map(json.loads, (out / 'CompPoly.jsonl').read_text().splitlines()))
name = lambda parts: '.'.join(map(str, parts))
red = {name(r['reducibility']): r['status'] for r in records if 'reducibility' in r}
defeq = {name(r['defeq']) for r in records if 'defeq' in r}
stock = {r['name']: r for r in map(json.loads, Path(sys.argv[2]).read_text().splitlines())}
prefix = 'LeapWfReducibilityRegress.'
definitions = {prefix + n for n in ['down', 'semi', 'red', 'inst', 'impl', 'structural']}
equations = {n for n in stock if n.startswith(prefix) and n.rsplit('.', 1)[-1].startswith('eq_')}
assert equations, stock
for n in definitions | equations:
    expected = stock[n]
    assert red.get(n, 'semireducible') == expected['status'], (n, expected, red.get(n))
    assert (n in defeq) == expected['defeq'], (n, expected, n in defeq)
assert red[prefix + 'down'] == 'irreducible', red
assert prefix + 'semi' not in red and prefix + 'structural' not in red, red
print(f"well-founded reducibility and {len(equations)} realized equation tags match stock; original proofs kernel-checked")
PY
