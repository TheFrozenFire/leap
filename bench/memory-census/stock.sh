#!/usr/bin/env bash
# stock.sh P: the memory census of stock's cold `lake build` of P (as stock-wall.py runs it: the pinned project against
# its built dependencies, on CPUs 0-7) with census.py sampling lake's process tree. Writes
# ~/code/leap-scratch/memory-census/stock-P/: census.jsonl, build.log and summary.txt (summary.py).
set -euo pipefail
p=$1
s=$HOME/code/leap-scratch
tree=$(git rev-parse --show-toplevel)
declare -A project=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean)
dest=$s/memory-census/stock-$p
rm -rf "$dest"; mkdir -p "$dest"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
rsync -a --exclude=/.git --exclude=/.lake "${project[$p]}/" "$work/"
mkdir "$work/.lake"
ln -s "${project[$p]}/.lake/packages" "$work/.lake/packages"
echo "CPU $(awk -F ': ' '/model name/ {print $2; exit}' /proc/cpuinfo), $(nproc) cores, $(awk '/MemTotal/ {printf "%.0f", $2/1048576}' /proc/meminfo) GiB" > "$dest/machine.txt"
start=$(date +%s)
(cd "$work" && env -u LEAN_PATH -u LEAN_NUM_THREADS LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true \
  taskset -c 0-7 "$HOME/.elan/bin/lake" --old --no-cache build) > "$dest/build.log" 2>&1 & build=$!
python3 -B "$tree/bench/memory-census/census.py" "$build" "$dest/census.jsonl"
wait "$build" || echo "build exited $?" >> "$dest/build.log"
echo "wall $(( $(date +%s) - start )) s" >> "$dest/machine.txt"
python3 -B "$tree/bench/memory-census/summary.py" "$dest" > "$dest/summary.txt"
cat "$dest/summary.txt"
