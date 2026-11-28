#!/usr/bin/env bash
# stock-memory.sh PROJECT NAME OUT: a cold project build against warm dependencies, measured once per baseline, into
# OUT/NAME/memory.json: as leap's file builds are (validate-part.sh's file_build, stock-guard-memory.py's guard closures),
# its process tree's peak PSS (leap-elab measure-memory, peakPss) and, in a cgroup of its own, the peak of its anonymous
# memory plus the processes' file-backed and shared PSS (bench/cgroup-anon-peak.py: peakMemory, with its two parts).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
mkdir -p "$3/$2"
out=$(cd "$3/$2" && pwd)
if [ -s "$out/memory.json" ] && [ -s "$out/memory-samples.jsonl" ] && python3 - "$out/memory.json" <<'PY'
import json, sys
m = json.load(open(sys.argv[1]))
sys.exit(m.get('exitCode') != 0 or not m.get('peakPss') or not m.get('peakMemory'))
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
XDG_RUNTIME_DIR=/run/user/$(id -u) PEAK=$tmp/.peak SAMPLER=$here/../cgroup-anon-peak.py \
  /usr/bin/systemd-run --user --scope -q --collect -p MemoryAccounting=yes bash -c \
  'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
   "$@"; status=$?; kill $sampler; wait $sampler; exit $status' _ \
  "$here/../../elab/target/release/leap-elab" measure-memory "$out" "$HOME/.elan/bin/lake" --old --no-cache build > "$out/memory.log" 2>&1
read -r cgroup cgroup_millis memory memory_millis memory_anon memory_file < "$tmp/.peak"
jq --argjson c "$cgroup" --argjson cm "$cgroup_millis" --argjson m "$memory" --argjson mm "$memory_millis" \
  --argjson ma "$memory_anon" --argjson mf "$memory_file" \
  '. + {peakCgroup: $c, peakCgroupMillis: $cm, peakMemory: $m, peakMemoryMillis: $mm, peakMemoryAnon: $ma, peakMemoryFilePss: $mf}' \
  "$out/memory.json" > "$out/memory.json.tmp"
mv "$out/memory.json.tmp" "$out/memory.json"
