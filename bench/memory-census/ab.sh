#!/usr/bin/env bash
# ab.sh P ROUNDS BASE_TREE: P's full build in 8 lanes, BASE_TREE's measured binary against this checkout's, alternating
# (each round's first side swapping from round to round);
# a line per build: wall, peak Pss (peak.py), modules built and compatible, span (span.py).
set -euo pipefail
p=$1 rounds=$2 base=$3
s=$HOME/code/leap-scratch
tree=$(git rev-parse --show-toplevel)
declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
dest=$s/memory-census/ab-$p-$(git -C "$tree" rev-parse --short=9 HEAD); mkdir -p "$dest"
run() {
  local side=$1 t=$2
  export LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$t/elab/lean-meta/.lake/build/lib/lean"
  local args=(taskset -c 0-7 "$t/elab/target/measure/leap-elab" build "${checkout[$p]}" "$s/deps/$p" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl")
  rm -rf "$work/b"
  local start=$(date +%s%N)
  LEAP_BUILD_LANES=8 "${args[@]}" "$work/b" > "$work/$side.log" 2>&1 & local pid=$!
  local peak; peak=$(python3 -B "$tree/bench/memory-census/peak.py" "$pid")
  wait "$pid" || echo "$side exited $?" >&2
  local wall=$(( ($(date +%s%N) - start) / 1000000 ))
  cp "$work/b/trace.jsonl" "$dest/$side-trace.jsonl"; cp "$work/b/status.jsonl" "$dest/$side-status.jsonl"; cp "$work/$side.log" "$dest/$side.log"
  python3 -B - "$side" "$wall" "$peak" "$work/b" "$t/bench" <<'PY'
import json, sys
side, wall, peak, b, bench = sys.argv[1:]
sys.path.insert(0, bench)
import span
rows = [json.loads(l) for l in open(f'{b}/status.jsonl')]
built = sum(r['status'] == 'built' for r in rows); compat = sum(r.get('compatible') is True for r in rows)
t = span.in_lanes(span.read(f'{b}/trace.jsonl'))
sp, total, crit = span.summary(t)
print(json.dumps({'side': side, 'wall': int(wall) / 1000, 'peakGiB': round(json.loads(peak)['peakPss'] / 2**30, 2), 'modules': len(rows),
                  'built': built, 'compatible': compat, 'spanG': round(sp / 1e9), 'totalG': round(total / 1e9), 'criticalG': round(crit / 1e9)}))
PY
}
first=$(awk -v p="$p" '$1 == p {print $2; exit}' "$tree/bench/file-build/guards.txt")
LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$tree/elab/lean-meta/.lake/build/lib/lean" LEAP_BUILD_LANES=1 \
  "$tree/elab/target/measure/leap-elab" build "${checkout[$p]}" "$s/deps/$p" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl" "$work/warm" "$first" > /dev/null 2>&1
# The two sides swap order each round (base first in odd rounds, candidate first in even ones), so that a drift over the
# run (the VM's neighbours, its caches) falls on both alike.
for r in $(seq "$rounds"); do
  if [ $((r % 2)) = 1 ]; then run base "$base"; run candidate "$tree"; else run candidate "$tree"; run base "$base"; fi
done
