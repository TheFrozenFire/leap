#!/usr/bin/env bash
# stock-memory.sh PROJECT NAME OUT: a cold project build against warm dependencies, measured once per baseline.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
mkdir -p "$3/$2"
out=$(cd "$3/$2" && pwd)
if [ -s "$out/memory.json" ] && python3 - "$out/memory.json" <<'PY'
import json, sys
sys.exit(json.load(open(sys.argv[1])).get('exitCode') != 0)
PY
then
  exit 0
fi
tmp=$(mktemp -d "$out/.memory-build.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
rsync -a --exclude=/.git --exclude=/.lake "$project/" "$tmp/"
mkdir "$tmp/.lake"
ln -s "$project/.lake/packages" "$tmp/.lake/packages"
cd "$tmp"
export LEAN_NUM_THREADS=1 LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
unset LEAN_PATH
"$HOME/code/leap-scratch/heavy-run" systemd-run --user --slice=leap.slice --scope -q -p MemoryMax=24G \
  python3 "$here/memory.py" "$out" "$HOME/.elan/bin/lake" --old --no-cache build > "$out/memory.log" 2>&1
