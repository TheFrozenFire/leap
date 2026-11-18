#!/usr/bin/env bash
# stock-baselines.sh OUT: stock Lean's baselines of the current boards measured again on this machine, whose processor
# decides the instruction counts: OUT/term-elab/baseline.jsonl for $s/term-elab/run2/corpus.jsonl,
# OUT/verif-elab/baseline.jsonl for $s/verif-elab/corpus.jsonl (each declaration replayed as the corpora's corpus.sh
# replays it: TermElab.lean replay-module, one process per module, its instructions counted on the elaborating
# thread) and OUT/baseline-run/P for the file-build board (file-build/baseline.sh; each project's peak memory of a
# cold `lake build` is taken over from $s/baseline-run/out). Each baseline lists the corpus's lines in its order; a
# line whose replay fails stops the script.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
out=$(cd "$1" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
lean=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
cc -O2 -shared -fPIC -I"$(dirname "$(dirname "$lean")")/include" -o "$out/libinstructions.so" "$here/term-elab/instructions.c"

# replay CORPUS PROJECT OUT [PROJECT_NAME] [-D...]: OUT/baseline.jsonl for CORPUS's lines (of PROJECT_NAME's only, if
# given), replayed in PROJECT.
replay() {
  local corpus=$1 project=$2 dir=$3 name=$4
  shift 4
  mkdir -p "$dir/groups" "$dir/replay"
  python3 - "$corpus" "$dir" "$name" <<'EOF'
import json, sys
corpus, dir, name = sys.argv[1:]
groups = {}
for line in open(corpus):
    d = json.loads(line)
    if name in ('', d.get('project')):
        groups.setdefault(d['module'], []).append(line)
for m, ls in groups.items():
    open(f'{dir}/groups/{m}.jsonl', 'w').writelines(ls)
open(f'{dir}/groups.txt', 'w').writelines(f'{m}\n' for m in groups)
EOF
  export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH) project dir lean here out opts="$*"
  xargs -P3 -I{} bash -c 'm={}; cd "$project" && "$lean" --load-dynlib="$out/libinstructions.so" --run "$here/term-elab/TermElab.lean" $opts \
    replay-module "$dir/groups/$m.jsonl" "$dir/replay/$m.jsonl" "$m" 2> "$dir/replay/$m.err" || echo "replay failed: $m"' < "$dir/groups.txt"
  python3 - "$corpus" "$dir" "$name" <<'EOF'
import json, sys
corpus, dir, name = sys.argv[1:]
results = {}
for m in open(f'{dir}/groups.txt').read().split():
    group = [json.loads(l) for l in open(f'{dir}/groups/{m}.jsonl')]
    replay = [json.loads(l) for l in open(f'{dir}/replay/{m}.jsonl')]
    assert len(group) == len(replay), f'{m}: {len(replay)} of {len(group)} lines replayed'
    for d, r in zip(group, replay):
        assert r['ok'], f'{m} {d["name"]}: {r["reason"]}'
        results[(m, json.dumps(d['name']))] = r
with open(f'{dir}/baseline.jsonl', 'w') as b:
    for line in open(corpus):
        d = json.loads(line)
        if name in ('', d.get('project')):
            r = results[(d['module'], json.dumps(d['name']))]
            b.write(json.dumps({'name': r['name'], 'instructions': r['instructions']}) + '\n')
EOF
}

replay "$s/term-elab/run2/corpus.jsonl" "$s/ml-check" "$out/term-elab" '' -DmaxSynthPendingDepth=3 -DautoImplicit=false
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
for p in comppoly compstark aeneas; do
  replay "$s/verif-elab/corpus.jsonl" "${checkout[$p]}" "$out/verif-elab/$p" "$p"
done
python3 - "$s/verif-elab/corpus.jsonl" "$out/verif-elab" <<'EOF'
import json, sys
corpus, dir = sys.argv[1:]
per = {}
lines = [json.loads(l) for l in open(corpus)]
for p in {d['project'] for d in lines}:
    per[p] = iter(open(f'{dir}/{p}/baseline.jsonl').readlines())
open(f'{dir}/baseline.jsonl', 'w').writelines(next(per[d['project']]) for d in lines)
EOF

declare -A opts=([comppoly]= [compstark]= [aeneas]=-Dweak.linter.dupNamespace=false)
for p in comppoly compstark aeneas; do
  mkdir -p "$out/baseline-run/$p"
  cp "$s/baseline-run/out/$p/memory.json" "$out/baseline-run/$p/"
  "$here/file-build/baseline.sh" "${checkout[$p]}" "$p" "$out/baseline-run" ${opts[$p]}
done
