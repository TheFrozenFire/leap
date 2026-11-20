#!/usr/bin/env bash
# guards.sh: the standard project guard. One remote-run job of this checkout file-builds, for each project, the modules
# of guards.txt and the project modules they import, on own imports (validate-part.sh's files-P part restricted to
# them; two projects at a time), into ~/code/leap-scratch/guards/CHECKOUT; then every module the builds recorded must be built on own imports
# and compatible with stock. Prints each project's compatible n/n and every module that is not, and exits nonzero
# unless all are.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
top=$(git -C "$here" rev-parse --show-toplevel)
out=$HOME/code/leap-scratch/guards/$(basename "$top")
rm -rf "$out"
mkdir -p "$out"
status=0
cd "$top"
"$top/bench/remote/remote-run" bash -c '
  set -u
  top=$1 out=$2
  part() { "$top/bench/validate-part.sh" "$top" "$out" "files-$1" $(awk -v p=$1 "\$1 == p {print \$2}" "$top/bench/file-build/guards.txt"); }
  # Two builds at a time fit a 16 GB VM: Aeneas beside CompPoly and then CompStark.
  part aeneas & part comppoly; part compstark; wait
  # Keep the statuses and the measurements behind their module peaks.
  find "$out/files" -mindepth 2 ! -name status.jsonl ! -name memory.json ! -name memory-samples.jsonl -delete' _ "$top" "$out" || status=$?
python3 - "$here/guards.txt" "$out" <<'PY' || status=1
import json, sys
from pathlib import Path
guards, out = sys.argv[1], Path(sys.argv[2])
want = {}
for l in open(guards):
    if l.strip() and not l.startswith('#'):
        p, m = l.split()
        want.setdefault(p, set()).add(m)
bad = 0
for p, ms in want.items():
    f = out / 'files' / p / 'status.jsonl'
    rows = {r['module']: r for r in map(json.loads, f.read_text().splitlines())} if f.exists() else {}
    ok = [m for m, r in rows.items() if r['status'] == 'built' and r['compatible'] and not r['onStandIns']]
    print(f'{p}: compatible {len(ok)}/{len(rows)} ({len(ms)} guards)')
    for m in sorted(ms - rows.keys()):
        print(f'  not built at all: {m}'); bad += 1
    for m, r in sorted(rows.items()):
        if m not in ok:
            bad += 1
            why = 'on stand-ins' if r['onStandIns'] else (r.get('reason') or r.get('firstDifference') or r['status'])
            print(f'  {m}: {r["status"]}, {str(why)[:200]}')
print('guards: pass' if not bad else f'guards: FAIL ({bad} modules), logs in {out}/files')
sys.exit(1 if bad else 0)
PY
exit $status
