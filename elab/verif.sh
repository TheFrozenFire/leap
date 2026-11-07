#!/usr/bin/env bash
# verif.sh CORPUS OUT: score a verification corpus. CORPUS holds corpus.jsonl (declarations with a `project`),
# baseline.jsonl (stock Lean's instructions per declaration) and, per project P, P-env/export.ndjson and
# P-env/meta.jsonl (written by TermElab.lean). Builds as score.sh does, builds each project's environment
# snapshot once (OUT/P-env), splits each project's declarations into the term part and the tactic part (those
# with a `by` block), elaborates and gates each part, and prints the scoreboard (verif.py).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
corpus=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
"$here/build.sh"
(cd "$here/gate" && cargo build --release -q)
projects=$(python3 -c 'import json, sys; print(" ".join(sorted({json.loads(l)["project"] for l in open(sys.argv[1])})))' "$corpus/corpus.jsonl")
for p in $projects; do
  [ -d "$out/$p-env" ] || "$here/target/release/leap-elab" build-env "$corpus/$p-env/export.ndjson" "$out/$p-env"
  python3 - "$corpus/corpus.jsonl" "$p" "$out" <<'EOF'
import json, os, sys
corpus, project, out = sys.argv[1:]
def has_by(n):
    return isinstance(n, dict) and (n.get('k') == ['Lean', 'Parser', 'Term', 'byTactic'] or any(has_by(c) for c in n.get('c', [])))
parts = {'term': [], 'tac': []}
for line in open(corpus):
    d = json.loads(line)
    if d['project'] == project:
        parts['tac' if has_by(d['decl']) else 'term'].append(line)
for part, lines in parts.items():
    os.makedirs(f'{out}/{part}/{project}', exist_ok=True)
    open(f'{out}/{part}/{project}/corpus.jsonl', 'w').writelines(lines)
EOF
  for part in term tac; do
    d="$out/$part/$p"
    echo "$part $p: $(systemd-run --user --scope -q -p MemoryMax=16G "$here/target/release/leap-elab" run "$out/$p-env" "$corpus/$p-env/meta.jsonl" "$d/corpus.jsonl" "$d" 2>&1 | grep elaborated)"
    KERNEL_THREADS=${KERNEL_THREADS:-8} flock "$s/heavy.lock" systemd-run --user --scope -q -p MemoryMax=30G \
      "$here/gate/target/release/leap-gate" "$corpus/$p-env/export.ndjson" "$d/fragments.ndjson" "$d/gate.jsonl" 2>&1 | tail -1
  done
done
python3 "$here/verif.py" "$out" "$corpus/baseline.jsonl"
