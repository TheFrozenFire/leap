#!/usr/bin/env bash
# census.sh PROJECT NAME OUT: the commands of every built module of one Lean 4.35 project, as stock Lean
# elaborates them. PROJECT is a built checkout. Runs ../term-elab/TermElab.lean census on each of its
# files with a built .olean and writes OUT/NAME/M.jsonl per module M (one line per command) and
# OUT/NAME/modules.txt, skipping modules already written; census.py makes the board.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
harness=$(cd "$here/../term-elab" && pwd)
project=$(cd "$1" && pwd)
name=$2
mkdir -p "$3/$name"
out=$(cd "$3/$name" && pwd)
lean=$(cd "$project" && elan which lean)
cc -O2 -shared -fPIC -I"$(dirname "$(dirname "$lean")")/include" -o "$out/libinstructions.so" "$harness/instructions.c"
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
run() { (cd "$project" && "$lean" --load-dynlib="$out/libinstructions.so" --run "$harness/TermElab.lean" "$@"); }
export -f run; export project out lean harness
(cd "$project" && git ls-files '*.lean' | grep -v -E '^(\.lake|lakefile)' | while read -r f; do
  m=${f%.lean}; if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "$f"; fi; done) > "$out/files.txt"
sed -e 's/\.lean$//' -e 's#/#.#g' "$out/files.txt" > "$out/modules.txt"
xargs -P4 -I{} bash -c 'f={}; m=${f%.lean}; m=${m//\//.}; [ -s "$out/$m.jsonl" ] && exit 0
  run census "$m" "$project/$f" "$out/$m.jsonl.tmp" 2>"$out/$m.err" && mv "$out/$m.jsonl.tmp" "$out/$m.jsonl" || echo "census failed: $f"' < "$out/files.txt"
