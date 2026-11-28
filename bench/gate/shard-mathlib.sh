#!/usr/bin/env bash
# remote-run bench/gate/shard-mathlib.sh OUT MODULES [WORKSPACE]: one of the CI's Mathlib shards, on a gate VM in the candidate's
# checkout: a cold `leap build` of the modules MODULES lists (select.py's) with their import closures, at the Mathlib
# pin the projects share (ml-check's), from an empty cache, compared module by module with stock
# (bench/file-build/mathlib-cold/mathlib-build-and-compare.sh): OUT/build and OUT/comparison.
set -uo pipefail
out=$1 modules=$2
mathlib=$(git -C "$HOME/code/leap-scratch/ml-check" rev-parse HEAD)
exec bash bench/file-build/mathlib-cold/mathlib-build-and-compare.sh "$out/build" "$out/comparison" "$mathlib" "$modules" "${@:3}"
