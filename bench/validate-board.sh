#!/usr/bin/env bash
# validate-board.sh OUT: the boards of validate.sh's parts in OUT (term-board.txt, verif-board.txt, file-board.md,
# standin-causes.txt), and passes.txt: the passing term and verification lines and the modules built on own imports
# and compatible with stock. Prints the changes of passes.txt against the previous run (the latest other directory
# beside OUT that has one) and the headline numbers. Removes the bulky outputs; the term and verification gates'
# gate.jsonl (each line's verdict and reason) and elab.jsonl (its instructions) and each project's file-build
# status.jsonl stay.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
out=$(cd "$1" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
python3 "$repo/elab/score.py" "$out/term" "$s/term-elab/run2/corpus.jsonl" > "$out/term-board.txt" 2>&1 || true
{ cat "$out"/verification-*.log | grep -E '^(term|tac) [a-z]+: ' || true
  python3 "$repo/elab/verif.py" "$out/verification" "$s/verif-elab/baseline.jsonl"; } > "$out/verif-board.txt" 2>&1 || true
python3 "$repo/bench/file-build/board.py" "$out/files" "$s/baseline-run/out" > "$out/file-board.md" 2>&1 || true
python3 "$repo/bench/file-build/standin_causes.py" "$out/files" > "$out/standin-causes.txt" 2>&1 || true

python3 - "$out" <<'EOF'
import json, os, sys
from pathlib import Path
out = Path(sys.argv[1])
def lines(p):
    return [json.loads(l) for l in p.read_text().splitlines()] if p.exists() else []
passes, heads = set(), []
corpus = [json.loads(l)['name'] for l in open(os.path.expanduser('~/code/leap-scratch/term-elab/run2/corpus.jsonl'))]
gate = {g['index']: g['pass'] for g in lines(out / 'term/gate.jsonl')}
term = {'.'.join(map(str, corpus[i])) for i, ok in gate.items() if ok}
passes |= {f'term {n}' for n in term}
heads.append(f'term-elab: {len(term)}/{len(corpus)}')
v, n = 0, 0
for part in ('term', 'tac'):
    for d in sorted((out / 'verification' / part).glob('*')):
        c = lines(d / 'corpus.jsonl')
        g = {r['index']: r['pass'] for r in lines(d / 'gate.jsonl')}
        e = {r['index']: r['ok'] for r in lines(d / 'elab.jsonl')}
        ok = {'.'.join(map(str, c[i]['name'])) for i in g if g[i] and e.get(i)}
        passes |= {f'verification {d.name} {x}' for x in ok}
        v, n = v + len(ok), n + len(c)
heads.append(f'verification: {v}/{n}')
for d in sorted(p for p in (out / 'files').iterdir() if p.is_dir()):
    rows = [r for r in lines(d / 'status.jsonl') if r['status'] == 'built' and not r['onStandIns']]
    for r in rows:
        passes.add(f'built {d.name} {r["module"]}')
        if r['compatible']:
            passes.add(f'compatible {d.name} {r["module"]}')
    heads.append(f'{d.name}: {len(rows)} built on own imports, {sum(r["compatible"] for r in rows)} compatible')
(out / 'passes.txt').write_text(''.join(f'{p}\n' for p in sorted(passes)))
runs = [p for p in out.parent.iterdir() if p != out and (p / 'passes.txt').exists()]
if runs:
    prev = max(runs, key=lambda p: (p / 'passes.txt').stat().st_mtime)
    before = set((prev / 'passes.txt').read_text().splitlines())
    print(f'against {prev.name} ({(prev / "revision").read_text().strip()[:12]}):')
    for p in sorted(before - passes):
        print(f'  newly failing: {p}')
    for p in sorted(passes - before):
        print(f'  newly passing: {p}')
for h in heads:
    print(h)
EOF
find "$out/term" "$out/verification" -type f ! -name gate.jsonl ! -name elab.jsonl -delete 2>/dev/null || true
find "$out/term" "$out/verification" -depth -type d -empty -delete 2>/dev/null || true
find "$out/files" -mindepth 2 -maxdepth 2 ! -name status.jsonl -exec rm -rf {} +
