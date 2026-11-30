#!/usr/bin/env bash
# remote-run bench/gate/shard-mathlib.sh OUT MODULES [WORKSPACE]: one of the CI's Mathlib shards, on a gate VM in the candidate's
# checkout: a cold `leap build` of the modules MODULES lists (select.py's) with their import closures, at the Mathlib
# pin the projects share (ml-check's; a WORKSPACE without Mathlib among its packages has none), from an empty cache, compared module by module with stock
# (bench/file-build/mathlib-cold/mathlib-build-and-compare.sh): OUT/build and OUT/comparison. The build's artifact set
# (OUT/build/.lake, which remote-run leaves on the VM) goes once compared: kept, each CI would grow the VM's disk, and its
# resume with it.
set -uo pipefail
out=$1 modules=$2
mathlib=$(git -C "$HOME/code/leap-scratch/ml-check" rev-parse HEAD)
[ -z "${3:-}" ] || [ -d "$HOME/code/leap-scratch/$3/.lake/packages/mathlib" ] || mathlib=none
status=0
bash bench/file-build/mathlib-cold/mathlib-build-and-compare.sh "$out/build" "$out/comparison" "$mathlib" "$modules" "${@:3}" || status=$?
rm -rf "$out/build/.lake"
exit "$status"
