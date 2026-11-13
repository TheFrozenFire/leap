#!/usr/bin/env bash
# corpus.sh MATHLIB FILES OUT: build a term-mode corpus and stock Lean's baseline.
#
# MATHLIB is a Mathlib checkout at 56a005855e with all of Mathlib built (`lake exe cache get`).
# Extracts term-mode declarations of tier 1 (see ../verif-elab/corpus.sh) from the Mathlib files
# listed in FILES (files.txt for the benchmark corpus, heldout-files.txt for the held-out one),
# samples 1,000 of them (at most 12 per file, seeded), replays each sampled declaration against what a
# build of its module M sees (`import all M`, as ../verif-elab/corpus.sh does), one process per
# module, and keeps the declarations whose replay reproduces the original. Writes OUT/corpus.jsonl (the
# benchmark input, each line with its replay's auxiliary constants, `replayAux`, and the instances the replay hides,
# `laterInstances`), OUT/baseline.jsonl
# (stock Lean's instructions per declaration) and OUT/aux-divergence.jsonl (the lines whose replay
# names its auxiliary constants otherwise than the original build), and prints the totals.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "$1" && pwd)
files=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
mkdir -p "$3/extract"
out=$(cd "$3" && pwd)
lean=$(cd "$mathlib" && elan which lean)
cc -O2 -shared -fPIC -I"$(dirname "$(dirname "$lean")")/include" -o "$out/libinstructions.so" "$here/instructions.c"
export LEAN_PATH=$(cd "$mathlib" && lake env printenv LEAN_PATH)
# Mathlib's lakefile options that affect elaboration.
run() { (cd "$mathlib" && "$lean" --load-dynlib="$out/libinstructions.so" --run "$here/TermElab.lean" \
  -DmaxSynthPendingDepth=3 -DautoImplicit=false "$@"); }
export -f run; export mathlib out here lean

xargs -P8 -I{} bash -c 'f={}; m=${f%.lean}; m=${m//\//.}; run extract "$m" "$mathlib/$f" "$out/extract/$m.jsonl" 2>"$out/extract/$m.err" || echo "extract failed: $f"' < "$files"

python3 - "$out" <<'EOF'
import json, random, sys, collections, glob
out = sys.argv[1]
by_file = collections.defaultdict(list)
for path in sorted(glob.glob(f'{out}/extract/*.jsonl')):
    for line in open(path):
        d = json.loads(line)
        if d['tier'] == 1 and not d['tactics']:
            by_file[path].append(line)
rng = random.Random(20261106)
lines = []
for path in sorted(by_file):
    ls = by_file[path][:]
    rng.shuffle(ls)
    lines += ls[:12]
rng.shuffle(lines)
open(f'{out}/sample.jsonl', 'w').writelines(lines[:1000])
print(f'{sum(map(len, by_file.values()))} term-mode declarations in {len(by_file)} files; sampled {min(1000, len(lines))}')
EOF

# The sample by module, each module's lines in sample order, replayed one process per module.
python3 - "$out" <<'EOF'
import json, os, sys
out = sys.argv[1]
os.makedirs(f'{out}/groups', exist_ok=True)
groups = {}
for line in open(f'{out}/sample.jsonl'):
    groups.setdefault(json.loads(line)['module'], []).append(line)
for m, ls in groups.items():
    open(f'{out}/groups/{m}.jsonl', 'w').writelines(ls)
open(f'{out}/groups.txt', 'w').writelines(f'{m}\n' for m in sorted(groups))
EOF
mkdir -p "$out/replay"
xargs -P3 -I{} bash -c 'm={}; run replay-module "$out/groups/$m.jsonl" "$out/replay/$m.jsonl" "$m" 2>"$out/replay/$m.err" || echo "replay failed: $m"' < "$out/groups.txt"

python3 - "$out" <<'EOF'
import json, sys, collections
out = sys.argv[1]
sample, replay = [], []
for m in open(f'{out}/groups.txt').read().split():
    group = [json.loads(l) for l in open(f'{out}/groups/{m}.jsonl')]
    results = [json.loads(l) for l in open(f'{out}/replay/{m}.jsonl')]
    assert len(group) == len(results), m
    sample += group
    replay += results
keep = [(s, r) for s, r in zip(sample, replay) if r['ok']]
with open(f'{out}/corpus.jsonl', 'w') as c, open(f'{out}/baseline.jsonl', 'w') as b:
    for s, r in keep:
        c.write(json.dumps({**s, 'replayAux': r['replayAux'], 'laterInstances': r['laterInstances']}, separators=(',', ':')) + '\n')
        b.write(json.dumps({'name': r['name'], 'instructions': r['instructions']}) + '\n')
with open(f'{out}/aux-divergence.jsonl', 'w') as d:
    for s, r in keep:
        if r['auxDivergence'] is not None:
            d.write(json.dumps({'module': s['module'], 'name': r['name'], **r['auxDivergence']}) + '\n')
fails = collections.Counter(r['reason'][:80] for r in replay if not r['ok'])
instr = sorted(r['instructions'] for _, r in keep)
print(f'corpus: {len(keep)} of {len(replay)} replayed declarations; dropped: {dict(fails)}')
print(f'kinds: {dict(collections.Counter(s["kind"] for s, _ in keep))}')
print(f'stock instructions: total {sum(instr)/1e9:.1f} G, median {instr[len(instr)//2]/1e6:.1f} M, max {instr[-1]/1e6:.0f} M')
EOF
