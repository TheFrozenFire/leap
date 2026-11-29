#!/usr/bin/env bash
# remote-run bench/gate/shard-probe.sh OUT mathlib WORKSPACE MODULE... | OUT tests TEST...: one probe of the nightly's
# bisection (nightly-bisect.py), on a gate VM in the probed commit's checkout (nightly-bisect.py copies this script
# into it): a cold build of the MODULEs with their closures in WORKSPACE, compared with stock (shard-mathlib.sh), into
# OUT/build and OUT/comparison, or the TESTs, each a build of its own (run.py build), into OUT/tests.
set -euo pipefail
out=$1 kind=$2
shift 2
mkdir -p "$out"
case $kind in
  mathlib)
    workspace=$1
    shift
    printf '%s\n' "$@" > "$out/modules.txt"
    exec bash bench/gate/shard-mathlib.sh "$out" "$out/modules.txt" ${workspace:+"$workspace"} ;;
  tests)
    exec python3 -B bench/lean-tests/run.py build "$out/tests" 0/1 "$@" ;;
esac
echo "shard-probe.sh: KIND is mathlib or tests" >&2
exit 2
