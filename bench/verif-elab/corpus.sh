#!/usr/bin/env bash
# corpus.sh PROJECT NAME FILES TIER OUT: build tier TIER (1 or 2) of a verification corpus from one
# Lean 4.35 project.
#
# PROJECT is a built checkout of the project; FILES lists its files to draw from (NAME-files.txt for
# the benchmark corpus, NAME-heldout-files.txt for the held-out one). Extracts every declaration of
# FILES with ../term-elab/TermElab.lean, term-mode and tactic proofs alike, and samples 400 of the
# tier's (at most 12 per file, seeded; tier 1 is written without `match`, `do`, `where`, `let rec`
# and termination hints, tier 2 with them or as a `mutual` block, and is sampled in turns over its
# feature combinations, so that each combination gets an equal share as far as it has
# declarations). Replays each sampled declaration against what a build of its module M sees
# (`import all M` at the exported level: the bodies and private declarations of the modules
# imported with `import all` all the way, the exported part of the others), one process per module,
# and keeps the declarations whose replay reproduces the original and passes the kernel. Writes to
# OUT: corpus.jsonl (each line tagged with "project": NAME, grouped by module, with its replay's
# auxiliary constants, `replayAux`), baseline.jsonl (stock Lean's instructions per declaration, in the
# same order), aux-divergence.jsonl (the lines whose replay names its auxiliary constants otherwise
# than the original build) and imports.txt (the project's built modules, the environment env.sh
# exports), and prints the totals, the tactics and the features used.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
harness=$(cd "$here/../term-elab" && pwd)
project=$(cd "$1" && pwd)
name=$2
files=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
tier=$4
mkdir -p "$5/extract"
out=$(cd "$5" && pwd)
lean=$(cd "$project" && elan which lean)
cc -O2 -shared -fPIC -I"$(dirname "$(dirname "$lean")")/include" -o "$out/libinstructions.so" "$harness/instructions.c"
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
run() { (cd "$project" && "$lean" --load-dynlib="$out/libinstructions.so" --run "$harness/TermElab.lean" "$@"); }
export -f run; export project out lean harness

(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "${m//\//.}"; fi; done) > "$out/imports.txt"

xargs -P6 -I{} bash -c 'f={}; m=${f%.lean}; m=${m//\//.}; run extract "$m" "$project/$f" "$out/extract/$m.jsonl" 2>"$out/extract/$m.err" || echo "extract failed: $f"' < "$files"

python3 - "$out" "$tier" <<'EOF'
import json, random, sys, collections, glob
out, tier = sys.argv[1], int(sys.argv[2])
by_file = {p: [l for l in open(p) if json.loads(l)['tier'] == tier] for p in sorted(glob.glob(f'{out}/extract/*.jsonl'))}
rng = random.Random(20261106)
lines = []
for path in sorted(by_file):
    ls = by_file[path][:]
    rng.shuffle(ls)
    lines += ls[:12]
rng.shuffle(lines)
if tier == 2:
    strata = collections.defaultdict(list)
    for l in lines:
        strata[tuple(sorted(json.loads(l)['features']))].append(l)
    turns = [strata[k] for k in sorted(strata)]
    lines = [s[i] for i in range(max(map(len, turns), default=0)) for s in turns if i < len(s)]
open(f'{out}/sample.jsonl', 'w').writelines(lines[:400])
print(f'{sum(map(len, by_file.values()))} tier-{tier} declarations in {len(by_file)} files; sampled {min(400, len(lines))}')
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

python3 - "$out" "$name" <<'EOF'
import json, sys, collections
out, name = sys.argv[1], sys.argv[2]
sample, replay = [], []
for m in open(f'{out}/groups.txt').read().split():
    group = [json.loads(l) for l in open(f'{out}/groups/{m}.jsonl')]
    results = [json.loads(l) for l in open(f'{out}/replay/{m}.jsonl')]
    assert len(group) == len(results), m
    sample += group
    replay += results
for r in replay:
    if r['ok'] and r['kernelError'] is not None:
        r['ok'], r['reason'] = False, 'kernel: ' + r['kernelError']
keep = [(s, r) for s, r in zip(sample, replay) if r['ok']]
with open(f'{out}/corpus.jsonl', 'w') as c, open(f'{out}/baseline.jsonl', 'w') as b:
    for s, r in keep:
        c.write(json.dumps({'project': name, **s, 'replayAux': r['replayAux'], 'laterInstances': r['laterInstances']}, separators=(',', ':')) + '\n')
        b.write(json.dumps({'name': r['name'], 'instructions': r['instructions']}) + '\n')
# Where the replay's auxiliary constants are named otherwise than the original build's: kept, listed.
with open(f'{out}/aux-divergence.jsonl', 'w') as d:
    for s, r in keep:
        if r['auxDivergence'] is not None:
            d.write(json.dumps({'project': name, 'module': s['module'], 'name': r['name'], **r['auxDivergence']}) + '\n')
fails = collections.Counter(r['reason'][:80] for r in replay if not r['ok'])
instr = sorted(r['instructions'] for _, r in keep)
tactic = [s for s, _ in keep if s['tactics']]
print(f'corpus: {len(keep)} of {len(replay)} replayed declarations; dropped: {dict(fails)}')
print(f'kinds: {dict(collections.Counter(s["kind"] for s, _ in keep))}; with tactic proofs: {len(tactic)}')
print(f'features: {dict(collections.Counter(f for s, _ in keep for f in s["features"]).most_common())}')
print(f'stock instructions: total {sum(instr)/1e9:.1f} G, median {instr[len(instr)//2]/1e6:.1f} M, max {instr[-1]/1e6:.0f} M')
structural = {'tacticSeq', 'tacticSeq1Indented', 'tacticSeqBracketed', 'optConfig', 'location', 'locationHyp', 'rwRule', 'rwRuleSeq', 'simpLemma', 'simpArgs', 'simpStar', 'simpErase', 'discharger', 'config'}
uses = collections.Counter('.'.join(map(str, k)) for s in tactic for k in {tuple(k) for k in s['tactics']}
                           if 'Tactic' in map(str, k) and str(k[-1]) not in structural)
print('declarations using each tactic:', ', '.join(f'{k.split(".")[-1]} {v}' for k, v in uses.most_common(30)))
EOF
