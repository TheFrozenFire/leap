#!/bin/bash
# build-env.sh PROJECT DIR HOT: compile the Lean code a verification environment runs to native code, as DIR/native.so
# for LEAP_NATIVE: the import closure of PROJECT's verification imports (Lean core, the packages, the stock-built
# project modules), or with PROJECT mathlib the term-elab corpus's Mathlib environment, and this tree's LeapMeta. The
# functions the file HOT names (profile-env.sh) are placed together.
# Modules compiled before (DIR/cache) are not compiled again. Run it on a VM (bench/remote/remote-run), from the tree
# whose leap-elab will load the library.
set -euo pipefail
P=$1; OUT=$2; HOT=$(realpath "$3")
tree=$(cd "$(dirname "$0")/../.." && pwd)
S=$HOME/code/leap-scratch
# The environments: a verification project's, or Mathlib's of the term-elab corpus.
case $P in
  mathlib) paths=$S/pgo/mathlib-lean-path.txt imports=$S/term-elab/mathlib-modules/modules.txt;;
  *) paths=$S/verif-elab/$P-env/lean-path.txt imports=$S/verif-elab/$P/imports.txt;;
esac
lean_path=$(cat "$paths"):$tree/elab/lean-meta/.lake/build/lib/lean
(cd "$tree/elab/lean-native" && cargo build --release -q)
mkdir -p "$OUT"
"$tree/elab/lean-native/target/release/lean-native" build "$lean_path" "$OUT" "$HOT" $(cat "$imports") LeapMeta
