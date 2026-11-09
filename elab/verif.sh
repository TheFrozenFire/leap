#!/usr/bin/env bash
# verif.sh CORPUS OUT: score a verification corpus. CORPUS holds corpus.jsonl (declarations with a `project`),
# baseline.jsonl (stock Lean's instructions per declaration) and, per project P, P-env/export.ndjson,
# P-env/modules, P-env/meta and P-env/lean-path.txt (written by env.sh) and P/imports.txt (by corpus.sh). Builds as
# score.sh does and the meta layer's entry points (lean-meta, elab/META.md), takes each project's environment
# snapshot from the shared cache (env_snapshot below), splits each project's declarations into the term part and the tactic part (those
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
# Environment snapshots are shared by every run in $s/env-cache, one per key: the hash of the sources that define the
# snapshot's format and of the inputs (each file's path, size and modification time). A snapshot is built into a
# temporary directory and renamed into place under the key's lock; keys no run has used for a day are removed.
cache="$s/env-cache"
mkdir -p "$cache"
find "$cache" -mindepth 1 -maxdepth 1 -mmin +1440 -exec rm -rf {} +
env_snapshot() {
  local inputs=$1 key
  key=$( { (cd "$here/src" && cat env.rs expr.rs term.rs name.rs level.rs ingest.rs info.rs info/load.rs json.rs modules.rs meta/discr.rs)
           (cd "$inputs" && find -L modules meta -type f -printf '%p %s %T@\n' | sort); } | sha256sum | cut -c1-16)
  (
    flock 9
    if [ ! -d "$cache/$key" ]; then
      rm -rf "$cache/$key.tmp"
      "$here/target/release/leap-elab" build-env "$inputs/modules" "$inputs/meta" "$cache/$key.tmp" >&2
      mv "$cache/$key.tmp" "$cache/$key"
    fi
    touch "$cache/$key"
  ) 9>"$cache/$key.lock"
  echo "$cache/$key"
}
projects=$(python3 -c 'import json, sys; print(" ".join(sorted({json.loads(l)["project"] for l in open(sys.argv[1])})))' "$corpus/corpus.jsonl")
for p in $projects; do
  env=$(env_snapshot "$corpus/$p-env")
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
      run "$env" "$d/corpus.jsonl" "$d" --module-env > "$d/run.log" 2>&1 || status=$?
    echo "$part $p: $(grep elaborated "$d/run.log" || echo 'no summary') (exit $status)"
    KERNEL_THREADS=${KERNEL_THREADS:-8} "$s/heavy-run" systemd-run --user --scope -q -p MemoryMax=24G \
      "$here/gate/target/release/leap-gate" "$corpus/$p-env/export.ndjson" "$d/corpus.jsonl" "$d/fragments.ndjson" "$d/gate.jsonl" 2>&1 | tail -1
  done
done
python3 "$here/verif.py" "$out" "$corpus/baseline.jsonl"
