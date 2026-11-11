#!/usr/bin/env bash
# kernel-check-regress.sh BIN CORPUS OUT: grind field proofs use the independent kernel primitive.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
bin=$(realpath "$1")
corpus=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
s=${SCRATCH:-$HOME/code/leap-scratch}
export LEAP_LEAN_PATH="$(cat "$corpus/comppoly-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
"$s/heavy-run" timeout 180 systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH \
  -E LEAP_TRACE_META=1 "$bin" build "$here/kernel-check-regress" \
  "$corpus/comppoly-env/modules" "$corpus/comppoly-env/meta" \
  "$s/parse/stock/comppoly/export.jsonl" "$s/kernel-deps/comppoly.ndjson" "$out/build" \
  CompPoly > "$out/run.log" 2>&1
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
log = (out / 'run.log').read_text()
assert 'PANIC' not in log, log[-4000:]
assert '[kernel] check passed' in log, 'fixture did not exercise Kernel.check'
rows = list(map(json.loads, (out / 'build/status.jsonl').read_text().splitlines()))
assert len(rows) == 1 and rows[0]['module'] == 'CompPoly', rows
r = rows[0]
assert r['status'] == 'built' and not r['onStandIns'] and r['kernelOwnImports'], r
assert r['kernelCheck']['status'] == 'passed', r
assert r['proofChecks']['status'] == 'passed' and r['proofChecks']['originalAxioms'] == 0, r
cert = json.loads((out / 'build/CompPoly.checks.json').read_text())
assert cert['proofChecks']['declarations'] == 'original', cert['proofChecks']
proofs = {'.'.join(map(str, p['name'])) for p in cert['proofChecks']['theorems']}
assert {'KernelCheckFixture.' + n for n in ['rationalHalf', 'fieldHalf', 'localLet', 'inverse']} <= proofs, proofs
print('grind field proofs checked through native Kernel.check and original theorem bodies; compatibility coverage remains explicit')
PY
