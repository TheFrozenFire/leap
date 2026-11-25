#!/usr/bin/env bash
# kernel-arena/export.sh OUT: the Lean Kernel Arena's Mathlib test exported as the arena exports it (its
# tests/mathlib.yaml: Mathlib at the revision below with its build cache, then `lake env leanexport Mathlib` with the
# toolchain's bundled exporter), into OUT/mathlib.ndjson, and its sha256 into OUT/mathlib.ndjson.sha256. The Mathlib
# checkout and its cache stay in ~/.cache/kernel-arena.
set -euo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
rev=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
d=$HOME/.cache/kernel-arena/mathlib-$rev
if [ ! -e "$d/.lake/build" ]; then
  rm -rf "$d"
  mkdir -p "$d"
  git -C "$d" init -q
  git -C "$d" fetch -q --depth 1 https://github.com/leanprover-community/mathlib4 "$rev"
  git -C "$d" checkout -q FETCH_HEAD
  (cd "$d" && lake exe cache get)
fi
cd "$d"
lake env "$(elan which leanexport)" Mathlib > "$out/mathlib.ndjson.tmp"
mv "$out/mathlib.ndjson.tmp" "$out/mathlib.ndjson"
(cd "$out" && sha256sum mathlib.ndjson > mathlib.ndjson.sha256)
cat "$out/mathlib.ndjson.sha256"
wc -l "$out/mathlib.ndjson"
