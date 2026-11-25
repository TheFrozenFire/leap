#!/usr/bin/env bash
# deps-publish.sh OUT: the dependency sets of run OUT (a dependency lane's or deps-sets.sh's) into the shared data's
# working copy, for shared-write to publish: deps/comppoly and deps/aeneas mathlib's set, deps/compstark
# compstark-deps's (hard-linked copies, each replacing the previous whole).
set -euo pipefail
out=$1 d=$HOME/code/leap-scratch/deps
mkdir -p "$d"
for p in comppoly aeneas compstark; do
  part=mathlib
  [ "$p" != compstark ] || part=compstark-deps
  [ -s "$out/$part/set/format" ] || { echo "deps-publish.sh: $out/$part has no complete set" >&2; exit 1; }
  rm -rf "$d/$p.new"
  cp -al "$out/$part/set" "$d/$p.new"
  rm -rf "$d/$p"
  mv "$d/$p.new" "$d/$p"
done
