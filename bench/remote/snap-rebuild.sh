#!/usr/bin/env bash
# snap-rebuild.sh REV OUT: the four shared snapshots (mathlib, comppoly, compstark, aeneas) built whole with the
# elaborator of this checkout, at REV, as one remote-run: each from the published module exports (leap-elab build-env)
# into OUT/snap/NAME, so that every file the schema covers (the environment's layout as well as the elaboration data) is
# REV's. land runs it before it takes the shared data's write lock, then puts OUT/snap/NAME in snap/NAME's place under it.
# Fails unless each has REV's schema (snap-schema.py).
set -euo pipefail
remote=$(dirname "$(readlink -f "$0")")
rev=$(git rev-parse --verify "$1^{commit}")
out=$2
[ "$(git rev-parse HEAD)" = "$rev" ] || { echo "snap-rebuild: this checkout is not at ${rev:0:12}" >&2; exit 1; }
rm -rf "$out"
mkdir -p "$out"
REMOTE_TYPE=xlarge "$remote/remote-run" bash -euc '
  root=/home/agent/code/leap-scratch out=$1
  bin=$PWD/elab/target/release/leap-elab
  mkdir -p "$out/snap"
  "$bin" build-env "$root/term-elab/mathlib-modules" "$root/term-elab/meta" "$out/snap/mathlib"
  for p in comppoly compstark aeneas; do "$bin" build-env "$root/verif-elab/$p-env/modules" "$root/verif-elab/$p-env/meta" "$out/snap/$p"; done' _ "$out"
want=$(python3 -B "$remote/snap-schema.py" rev "$rev")
have=$(python3 -B "$remote/snap-schema.py" published "$out")
[ "$have" = "$want" ] || { echo "snap-rebuild: the snapshots in $out have schema $have, not ${rev:0:12}'s $want" >&2; exit 1; }
echo "snap-rebuild: the four snapshots in $out/snap have schema $want (${rev:0:12})" >&2
