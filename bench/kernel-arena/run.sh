#!/usr/bin/env bash
# kernel-arena/run.sh IN OUT: the Lean Kernel Arena's Mathlib benchmark on this machine. Four checkers check the
# export IN (lean4export NDJSON) one after another, each as the arena builds and runs it, with four checking threads:
# leap-kernel (this checkout's kernel/, built by kernel/build.sh, KERNEL_THREADS=4, the export on standard input),
# stock's kernel (leanchecker --from-export of the Lean 4.35.0 toolchain), con-ron and nano-lean (built from their
# repositories at the revisions below, in ~/.cache/kernel-arena, once per revision). Writes OUT/results.jsonl, one
# line per checker: its revision, exit status, user instructions of the whole process tree (perf stat -e
# instructions:u), wall time and peak resident set, and this machine's processor.
set -euo pipefail
in=$(realpath "$1")
mkdir -p "$2"
out=$(cd "$2" && pwd)
tree=$(cd "$(dirname "$0")/../.." && pwd)
cache=$HOME/.cache/kernel-arena
mkdir -p "$cache"
cpu=$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -1)
: > "$out/results.jsonl"

# checkout NAME URL REV BUILD: NAME's repository at REV in the cache, built by BUILD once; prints its directory.
checkout() {
  local d=$cache/$1-$3
  if [ ! -e "$d/.built" ]; then
    rm -rf "$d"
    git clone -q "$2" "$d"
    git -C "$d" checkout -q "$3"
    (cd "$d" && bash -c "$4") > "$out/$1.build.log" 2>&1
    touch "$d/.built"
  fi
  echo "$d"
}

# measure NAME REV DIR STDIN CMD...: CMD run in DIR (STDIN its standard input, or /dev/null), appended to results.
measure() {
  local name=$1 rev=$2 dir=$3 stdin=$4 status=0
  shift 4
  (cd "$dir" && /usr/bin/time -f '%e %M' -o "$out/$name.time" \
    perf stat -x, -e instructions:u -o "$out/$name.perf" -- "$@" < "$stdin" > "$out/$name.log" 2>&1) || status=$?
  python3 - "$out" "$name" "$rev" "$status" "$cpu" >> "$out/results.jsonl" <<'PY'
import json, sys
out, name, rev, status, cpu = sys.argv[1:]
wall, rss = open(f'{out}/{name}.time').read().split()[-2:]
instructions = next(int(l.split(',')[0]) for l in open(f'{out}/{name}.perf') if ',instructions' in l)
print(json.dumps({'checker': name, 'revision': rev, 'exit': int(status), 'instructions': instructions,
                  'wall': float(wall), 'maxRssKiB': int(rss), 'processor': cpu}))
PY
}

(cd "$tree/kernel" && ./build.sh) > "$out/leap-kernel.build.log" 2>&1
KERNEL_THREADS=4 measure leap-kernel "$(git -C "$tree" rev-parse HEAD)" "$tree/kernel" "$in" target/release/leap-kernel
measure official v4.35.0 "$cache" /dev/null "$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker" --from-export "$in"
rev=de06320fcdce1ee999bb7a751725e5840d54c3fe
measure con-ron "$rev" "$(checkout con-ron https://github.com/leanprover/con-ron "$rev" 'cargo build --release')" /dev/null \
  ./target/release/con-ron --verified --jobs=4 "$in"
rev=5cd4a25de7cdd8a5fadde3fec53e41a6a8693138
measure nano-lean "$rev" "$(checkout nano-lean https://github.com/sdiehl/nano-lean "$rev" scripts/pgo.sh)" /dev/null \
  target/release/nl-fast -q -j 4 "$in"
cat "$out/results.jsonl"
