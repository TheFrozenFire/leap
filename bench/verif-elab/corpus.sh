#!/usr/bin/env bash
# corpus.sh PROJECT NAME FILES OUT: build a verification corpus from one Lean 4.35 project.
#
# PROJECT is a built checkout of the project; FILES lists its files to draw from (NAME-files.txt for
# the benchmark corpus, NAME-heldout-files.txt for the held-out one). Extracts every declaration of
# FILES with ../term-elab/TermElab.lean, term-mode and tactic proofs alike, samples 400 of them (at
# most 12 per file, seeded), replays the sample against the environment of all the project's built
# modules, and keeps the declarations whose replay reproduces the original. Writes to OUT:
# corpus.jsonl (each line tagged with "project": NAME), baseline.jsonl (stock Lean's instructions per
# declaration) and imports.txt (the environment's modules), and prints the totals and the tactics used.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
harness=$(cd "$here/../term-elab" && pwd)
project=$(cd "$1" && pwd)
name=$2
files=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
mkdir -p "$4/extract"
out=$(cd "$4" && pwd)
lean=$(cd "$project" && elan which lean)
cc -O2 -shared -fPIC -I"$(dirname "$(dirname "$lean")")/include" -o "$out/libinstructions.so" "$harness/instructions.c"
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
run() { (cd "$project" && "$lean" --load-dynlib="$out/libinstructions.so" --run "$harness/TermElab.lean" "$@"); }
export -f run; export project out lean harness

(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "${m//\//.}"; fi; done) > "$out/imports.txt"

xargs -P6 -I{} bash -c 'f={}; m=${f%.lean}; m=${m//\//.}; run extract "$m" "$project/$f" "$out/extract/$m.jsonl" 2>"$out/extract/$m.err" || echo "extract failed: $f"' < "$files"

python3 - "$out" <<'EOF'
import json, random, sys, collections, glob
out = sys.argv[1]
by_file = {p: open(p).readlines() for p in sorted(glob.glob(f'{out}/extract/*.jsonl'))}
rng = random.Random(20261106)
lines = []
for path in sorted(by_file):
    ls = by_file[path][:]
    rng.shuffle(ls)
    lines += ls[:12]
rng.shuffle(lines)
open(f'{out}/sample.jsonl', 'w').writelines(lines[:400])
print(f'{sum(map(len, by_file.values()))} declarations in {len(by_file)} files; sampled {min(400, len(lines))}')
EOF

run replay "$out/sample.jsonl" "$out/replay.jsonl" $(cat "$out/imports.txt")

python3 - "$out" "$name" <<'EOF'
import json, sys, collections
out, name = sys.argv[1], sys.argv[2]
sample = [json.loads(l) for l in open(f'{out}/sample.jsonl')]
replay = [json.loads(l) for l in open(f'{out}/replay.jsonl')]
assert len(sample) == len(replay)
keep = [(s, r) for s, r in zip(sample, replay) if r['ok']]
with open(f'{out}/corpus.jsonl', 'w') as c, open(f'{out}/baseline.jsonl', 'w') as b:
    for s, r in keep:
        c.write(json.dumps({'project': name, **s}, separators=(',', ':')) + '\n')
        b.write(json.dumps({'name': r['name'], 'instructions': r['instructions']}) + '\n')
fails = collections.Counter(r['reason'][:80] for r in replay if not r['ok'])
instr = sorted(r['instructions'] for _, r in keep)
tactic = [s for s, _ in keep if s['tactics']]
print(f'corpus: {len(keep)} of {len(replay)} replayed declarations; dropped: {dict(fails)}')
print(f'kinds: {dict(collections.Counter(s["kind"] for s, _ in keep))}; with tactic proofs: {len(tactic)}')
print(f'stock instructions: total {sum(instr)/1e9:.1f} G, median {instr[len(instr)//2]/1e6:.1f} M, max {instr[-1]/1e6:.0f} M')
structural = {'tacticSeq', 'tacticSeq1Indented', 'tacticSeqBracketed', 'optConfig', 'location', 'locationHyp', 'rwRule', 'rwRuleSeq', 'simpLemma', 'simpArgs', 'simpStar', 'simpErase', 'discharger', 'config'}
uses = collections.Counter('.'.join(map(str, k)) for s in tactic for k in {tuple(k) for k in s['tactics']}
                           if 'Tactic' in map(str, k) and str(k[-1]) not in structural)
print('declarations using each tactic:', ', '.join(f'{k.split(".")[-1]} {v}' for k, v in uses.most_common(30)))
EOF
