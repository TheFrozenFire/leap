#!/usr/bin/env bash
# baseline.sh PROJECT NAME OUT [-Dname=value...]: stock Lean's per-module baseline of one Lean 4.35 project.
# PROJECT is a built checkout; the options are the project's Lean options from its lakefile. Builds each
# file with a built .olean again with stock `lean` (linters off, `-Dlinter.all=false`), its outputs in a
# temporary directory, and writes OUT/NAME/baseline.jsonl: per module, the user instructions of the `lean`
# process (all its threads: import, elaborate, check, write) and whether it succeeded. Modules already measured are
# skipped.
set -euo pipefail
project=$(cd "$1" && pwd)
name=$2
mkdir -p "$3/$name"
out=$(cd "$3/$name" && pwd)
shift 3
opts="$*"
lean=$(cd "$project" && elan which lean)
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
export project out lean opts
(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "$f"; fi; done) > "$out/files.txt"
mkdir -p "$out/stat"
xargs -P4 -I{} bash -c '
  f={}; m=${f%.lean}; m=${m//\//.}
  [ -s "$out/stat/$m.json" ] && exit 0
  tmp=$(mktemp -d)
  ok=true
  (cd "$project" && perf stat -e instructions:u -x, -o "$out/stat/$m.txt" "$lean" -Dlinter.all=false $opts "$f" -o "$tmp/o.olean" -i "$tmp/o.ilean" > "$out/stat/$m.log" 2>&1) || ok=false
  rm -rf "$tmp"
  echo "{\"module\": \"$m\", \"ok\": $ok, \"instructions\": $(grep instructions "$out/stat/$m.txt" | cut -d, -f1)}" > "$out/stat/$m.json"
' < "$out/files.txt"
sed -e 's/\.lean$//' -e 's#/#.#g' "$out/files.txt" | while read -r m; do cat "$out/stat/$m.json"; done > "$out/baseline.jsonl"
python3 - "$out/baseline.jsonl" <<'PY'
import json, sys
rs = [json.loads(l) for l in open(sys.argv[1])]
ok = [r for r in rs if r['ok']]
print(f"{len(ok)} of {len(rs)} modules built; {sum(r['instructions'] for r in ok) / 1e9:.1f} G instructions")
PY
bash "$(dirname "$0")/stock-memory.sh" "$project" "$name" "$(dirname "$out")"
