#!/usr/bin/env bash
# baseline.sh PROJECT NAME OUT: stock Lean's baseline of a built Lean 4.35 project.
# Rebuilds each file with a built .olean using its Lake target's Lean options and one Lean thread.
# Reports each module's instructions and build verdict in OUT/NAME/baseline.jsonl (with its kernel instructions and user
# and kernel cycles, diagnostics for bench/span.py's other metrics), and measures
# peak PSS of a project build. Modules already measured are skipped.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
name=$2
mkdir -p "$3/$name"
out=$(cd "$3/$name" && pwd)
lean=$(cd "$project" && elan which lean)
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
export project out lean LEAN_NUM_THREADS=1
(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "$f"; fi; done) > "$out/files.txt"
sed -e 's/\.lean$//' -e 's#/#.#g' "$out/files.txt" > "$out/modules.txt"
resolver=$here/../../elab/lean-meta/.lake/build/bin/leap-lake-options
(cd "$project" && "$resolver" "$out/modules.txt" "$("$lean" --print-prefix)") > "$out/lake-options.json"

mkdir -p "$out/stat"
xargs -P4 -I{} bash -c '
  set -eu
  f=$1; m=${f%.lean}; m=${m//\//.}
  [ -s "$out/stat/$m.json" ] && exit 0
  options=$(jq -ce --arg module "$m" ".[\$module].settings" "$out/lake-options.json")
  mapfile -d "" -t opts < <(jq -j ".[] | (\"-D\" + .name + \"=\" + (.value | tostring)), \"\\u0000\"" <<< "$options")
  tmp=$(mktemp -d)
  cleanup() { rm -r "$tmp"; }
  trap cleanup EXIT
  ok=true
  (cd "$project" && perf stat -e instructions:u,instructions:k,cycles:u,cycles:k -x, -o "$out/stat/$m.txt" "$lean" "${opts[@]}" "$f" -o "$tmp/o.olean" -i "$tmp/o.ilean" > "$out/stat/$m.log" 2>&1) || ok=false
  count() { grep ",$1," "$out/stat/$m.txt" | cut -d, -f1; }
  instructions=$(count instructions:u) kernel=$(count instructions:k) cycles=$(count cycles:u) kernel_cycles=$(count cycles:k)
  for n in "$instructions" "$kernel" "$cycles" "$kernel_cycles"; do
    [[ $n =~ ^[0-9]+$ ]] || { echo "No counts for $m" >&2; exit 1; }
  done
  printf "{\"module\": \"%s\", \"ok\": %s, \"instructions\": %s, \"instructionsKernel\": %s, \"cyclesUser\": %s, \"cyclesKernel\": %s}\n" \
    "$m" "$ok" "$instructions" "$kernel" "$cycles" "$kernel_cycles" > "$out/stat/$m.json.tmp"
  mv "$out/stat/$m.json.tmp" "$out/stat/$m.json"
' _ {} < "$out/files.txt"
while read -r m; do cat "$out/stat/$m.json"; done < "$out/modules.txt" > "$out/baseline.jsonl"
python3 - "$out/baseline.jsonl" <<'PY'
import json, sys
rs = [json.loads(l) for l in open(sys.argv[1])]
ok = [r for r in rs if r['ok']]
print(f"{len(ok)} of {len(rs)} modules built; {sum(r['instructions'] for r in ok) / 1e9:.1f} G instructions")
PY
bash "$here/stock-memory.sh" "$project" "$name" "$(dirname "$out")"
