#!/bin/bash
# build-env.sh PROJECT OUT: compile the Lean code a verification environment runs to native code, as OUT/native.so for
# LEAP_NATIVE: the import closure of PROJECT's verification imports (Lean core, the packages, the stock-built project
# modules) and this tree's LeapMeta. Modules compiled before (OUT/cache) are not compiled again. Run it on a VM
# (bench/remote/remote-run), from the tree whose leap-elab will load the library.
set -euo pipefail
P=$1; OUT=$2
tree=$(cd "$(dirname "$0")/../.." && pwd)
S=$HOME/code/leap-scratch
lean_path=$(cat "$S/verif-elab/$P-env/lean-path.txt"):$tree/elab/lean-meta/.lake/build/lib/lean
(cd "$tree/elab/lean-native" && cargo build --release -q)
mkdir -p "$OUT"
"$tree/elab/lean-native/target/release/lean-native" build "$lean_path" "$OUT" $(cat "$S/verif-elab/$P/imports.txt") LeapMeta
