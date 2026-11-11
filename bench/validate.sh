#!/usr/bin/env bash
# validate.sh SHA OUT: the full suites on one commit. Builds commit SHA once in a temporary worktree (elab/build.sh and
# the meta layer's image) and runs, with that one binary, the term-elab corpus (elab/score.sh's run), the verification
# board (elab/verif-run.sh on $s/verif-elab) and the file-build board (bench/file-build/board.sh's builds, board.py and
# standin_causes.py). OUT keeps the boards, the logs, each project's file-build status.jsonl and passes.txt, the
# passing term and verification lines and the modules built on own imports, compatible with stock and equal to it.
# Prints the changes of passes.txt against the previous run (the latest other directory beside OUT that has one) and
# the headline numbers. The worktree and the bulky outputs are removed at the end; the term and verification gates'
# gate.jsonl (each line's verdict and reason) and elab.jsonl (its instructions) stay. Run it as a systemd user unit.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
[ ! -e "$2" ] || { echo "validate.sh: $2 exists" >&2; exit 1; }
mkdir -p "$2"
out=$(cd "$2" && pwd)
wt=$(mktemp -d /tmp/validate.XXXXXX)
cleanup() {
  rm -f "$wt/elab/target"
  git -C "$repo" worktree remove --force "$wt"
  find "$out/term" "$out/verification" -type f ! -name gate.jsonl ! -name elab.jsonl -delete 2>/dev/null || true
  find "$out/term" "$out/verification" -depth -type d -empty -delete 2>/dev/null || true
  find "$out/files" -mindepth 2 -maxdepth 2 ! -name status.jsonl -exec rm -rf {} +
}
trap cleanup EXIT
git -C "$repo" worktree add -q --detach "$wt" "$sha"
# The release builds' artifacts persist across runs.
mkdir -p "$s/validate-target"
ln -s "$s/validate-target" "$wt/elab/target"
echo "$sha" > "$out/revision"
"$wt/elab/build.sh" > "$out/build.log" 2>&1
(cd "$wt/elab/lean-meta" && lake build -q) >> "$out/build.log" 2>&1
bin=$wt/elab/target/release/leap-elab
image=$wt/elab/lean-meta/.lake/build/lib/lean

# The term-elab corpus as the verification board runs: each declaration against what a build of its module sees, with
# the meta layer on Mathlib.
LEAP_LEAN_PATH="$(cat "$s/pgo/mathlib-lean-path.txt"):$image" LEAP_LEAN_IMPORTS="$s/term-elab/mathlib-modules/modules.txt" KERNEL_THREADS=8 \
  "$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G -E KERNEL_THREADS -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS \
  "$bin" run "$s/snap/mathlib" "$s/term-elab/run2/corpus.jsonl" "$s/term-elab/mathlib-binders.ndjson" "$out/term" \
  -DmaxSynthPendingDepth=3 -DautoImplicit=false --module-env > "$out/term.log" 2>&1 || true
python3 "$wt/elab/score.py" "$out/term" "$s/term-elab/run2/corpus.jsonl" > "$out/term-board.txt" 2>&1 || true

"$wt/elab/verif-run.sh" "$s/verif-elab" "$out/verification" > "$out/verif-board.txt" 2>&1 || true

declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
mkdir -p "$out/files"
for p in comppoly compstark aeneas; do
  LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$image" systemd-run --user --scope -q -p MemoryMax=24G -E LEAP_LEAN_PATH \
    "$bin" build "${checkout[$p]}" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl" \
    "$s/kernel-deps/$p.ndjson" "$out/files/$p" > "$out/files/$p.log" 2>&1 || echo "build failed: $p" >> "$out/files/$p.log"
done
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
        if r['equivalent']:
            passes.add(f'equal {d.name} {r["module"]}')
    heads.append(f'{d.name}: {len(rows)} built on own imports, {sum(r["compatible"] for r in rows)} compatible, {sum(r["equivalent"] for r in rows)} equal')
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
