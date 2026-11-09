#!/usr/bin/env bash
# verif.sh CORPUS OUT: score a verification corpus. CORPUS holds corpus.jsonl (declarations with a `project`),
# baseline.jsonl (stock Lean's instructions per declaration) and, per project P, P-env/export.ndjson,
# P-env/modules, P-env/meta and P-env/lean-path.txt (written by env.sh) and P/imports.txt (by corpus.sh). Builds as
# score.sh does and the meta layer's entry points (lean-meta, elab/META.md), builds each project's environment
# snapshot once (OUT/P-env), splits each project's declarations into the term part and the tactic part (those
# with a `by` block), elaborates each part with every declaration against what a build of its module sees (as
# the stock baseline's replay does), gates each part, and prints the scoreboard
# (verif.py).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
corpus=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
"$here/build.sh"
(cd "$here/gate" && cargo build --release -q)
(cd "$here/lean-meta" && lake build -q)
projects=$(python3 -c 'import json, sys; print(" ".join(sorted({json.loads(l)["project"] for l in open(sys.argv[1])})))' "$corpus/corpus.jsonl")
for p in $projects; do
  [ -d "$out/$p-env" ] || "$here/target/release/leap-elab" build-env "$corpus/$p-env/modules" "$corpus/$p-env/meta" "$out/$p-env"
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
  export LEAP_LEAN_PATH="$(cat "$corpus/$p-env/lean-path.txt"):$here/lean-meta/.lake/build/lib/lean"
  export LEAP_LEAN_IMPORTS="$corpus/$p/imports.txt"
  for part in term tac; do
    d="$out/$part/$p"
    # The run's exit status: a crash leaves the declarations after it without results, which verif.py counts.
    status=0
    systemd-run --user --scope -q -p MemoryMax=16G -E LEAP_LEAN_PATH -E LEAP_LEAN_IMPORTS "$here/target/release/leap-elab" \
      run "$out/$p-env" "$d/corpus.jsonl" "$d" --module-env > "$d/run.log" 2>&1 || status=$?
    echo "$part $p: $(grep elaborated "$d/run.log" || echo 'no summary') (exit $status)"
    KERNEL_THREADS=${KERNEL_THREADS:-8} "$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G \
      "$here/gate/target/release/leap-gate" "$corpus/$p-env/export.ndjson" "$d/fragments.ndjson" "$d/gate.jsonl" 2>&1 | tail -1
  done
done
python3 "$here/verif.py" "$out" "$corpus/baseline.jsonl"
