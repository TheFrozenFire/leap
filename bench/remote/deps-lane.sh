#!/usr/bin/env bash
# deps-lane.sh OUT: the dependency validation of this checkout's HEAD into OUT (README): the parts of deps-part.sh,
# each a remote-run of this checkout (core, Lean's Init and Std, first, then mathlib, the Mathlib modules the three
# projects import, on a worker slot; then small on a worker slot, and mathlib-all and lean (Lean core's Lean on Init and Std)
# each on an xlarge VM, at the same time), a part whose remote-run fails
# before or around its build (exit 255) once more, then deps-board.py's board.
set -euo pipefail
tree=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)
[ ! -e "$1" ] || { echo "deps-lane.sh: $1 exists" >&2; exit 1; }
mkdir -p "$1"
out=$(cd "$1" && pwd)
git -C "$tree" rev-parse HEAD > "$out/revision"
printf '%s\n' core mathlib small mathlib-all lean > "$out/parts.txt"
start=$(date +%s)
# part PART [VAR=VALUE...]: deps-part.sh PART through remote-run, with the variables given; its stderr (the slot,
# the build, the job's peak memory) in OUT/PART.remote.log.
part() {
  local p=$1 s try t
  shift
  t=$(date +%s)
  for try in 1 2; do
    s=0
    (cd "$tree" && env "$@" bench/remote/remote-run bench/remote/deps-part.sh "$out" "$p") >> "$out/$p.remote.log" 2>&1 || s=$?
    [ "$s" = 255 ] || break
  done
  echo "$p: exit $s, $(( $(date +%s) - t )) s" >> "$out/timing.txt"
  [ "$s" = 255 ] || echo "$p" >> "$out/complete.txt"
}
part core
part mathlib
part small &
part mathlib-all REMOTE_TYPE=xlarge &
part lean REMOTE_TYPE=xlarge &
wait
echo "total: $(( $(date +%s) - start )) s" >> "$out/timing.txt"
python3 -B "$tree/bench/deps-board.py" "$out"
