#!/usr/bin/env bash
# parse.sh PROJECT OUT [JOBS]: stock Lean's parse of every file of PROJECT (aeneas, comppoly or compstark; the files
# of ../verif-elab/PROJECT-files.txt and PROJECT-heldout-files.txt), the reference for leap's parser. Writes
# OUT/PROJECT/export.jsonl (ParseExport.lean over all the project's modules) and OUT/PROJECT/FILE.jsonl per file
# (ParseDump.lean --state), skipping files already written. JOBS files run at a time (default 4).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../lean-version.sh"
project=$1 out=$2 jobs=${3:-4}
s=${SCRATCH:-$HOME/code/leap-scratch}
# The pinned copies at the corpus commits (file-build.md).
case $project in
  aeneas) dir=$s/aeneas-lib/backends/lean ;;
  comppoly) dir=$s/projects/CompPoly ;;
  compstark) dir=$s/projects/CompStark ;;
  *) echo "unknown project $project" >&2; exit 2 ;;
esac
lean=$HOME/.elan/toolchains/$LEAN_ELAN/bin/lean
mkdir -p "$out/$project"
out=$(cd "$out" && pwd)
[ -f "$out/libinstructions.so" ] || cc -O2 -shared -fPIC -I"$(dirname "$(dirname "$lean")")/include" -o "$out/libinstructions.so" "$here/../term-elab/instructions.c"
files=$(cat "$here/../verif-elab/$project-files.txt" "$here/../verif-elab/$project-heldout-files.txt" | sort)
cd "$dir"
export LEAN_PATH=$(lake env printenv LEAN_PATH) lean out project here
[ -s "$out/$project/export.jsonl" ] || systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G -E LEAN_PATH "$lean" --run "$here/ParseExport.lean" \
  "$out/$project/export.jsonl" $(for f in $files; do echo "${f%.lean}" | tr / .; done)
one() {
  f=$1 o="$out/$project/${1%.lean}.jsonl"
  [ -s "$o" ] && return 0
  mkdir -p "$(dirname "$o")"
  systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=12G -E LEAN_PATH "$lean" --load-dynlib="$out/libinstructions.so" --run "$here/ParseDump.lean" \
    "$(echo "${f%.lean}" | tr / .)" "$f" "$o.tmp" --state > "$o.log" 2>&1 && mv "$o.tmp" "$o" || echo "failed: $f"
}
export -f one
printf '%s\n' $files | xargs -P "$jobs" -I{} bash -c 'one {}'
