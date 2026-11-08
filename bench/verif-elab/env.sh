#!/usr/bin/env bash
# env.sh PROJECT IMPORTS OUT: export the environment a verification corpus elaborates against.
#
# IMPORTS is the imports.txt that corpus.sh wrote. Writes OUT/export.ndjson (the environment's
# constants, from ../term-elab/export, lean4export with binder names and infos kept, which the gate's kernel
# reads), OUT/modules (each module's records in binary, which leap-elab build-env reads), OUT/meta.jsonl
# (the elaboration data of ../term-elab/TermElab.lean `meta`) and OUT/lean-path.txt (the project's
# LEAN_PATH, where leap-elab's meta layer finds the IR, elab/META.md).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
harness=$(cd "$here/../term-elab" && pwd)
project=$(cd "$1" && pwd)
imports=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
mkdir -p "$3"
out=$(cd "$3" && pwd)
(cd "$harness/export" && lake build -q)
lean=$(cd "$project" && elan which lean)
export LEAN_PATH=$(cd "$project" && lake env printenv LEAN_PATH)
echo "$LEAN_PATH" > "$out/lean-path.txt"
cd "$project"
"$harness/export/.lake/build/bin/leapexport" $(cat "$imports") > "$out/export.ndjson"
"$harness/export/.lake/build/bin/leapexport" --modules="$out/modules" $(cat "$imports")
"$lean" --run "$harness/TermElab.lean" meta "$out/meta.jsonl" $(cat "$imports")
