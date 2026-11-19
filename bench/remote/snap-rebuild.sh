#!/usr/bin/env bash
# snap-rebuild.sh REV: rebuild the four shared snapshots (~/code/leap-scratch/snap/{mathlib,comppoly,compstark,aeneas},
# leap-elab build-meta, each written beside and renamed into place) with the elaborator of this checkout, at REV, as
# one remote-run; run it under shared-write. Does nothing when the snapshots already have REV's schema
# (snap-schema.py), or when origin/main's schema is no longer REV's (a later landing changed the types again and rebuilds
# them itself). Fails unless the snapshots have REV's schema afterwards.
set -euo pipefail
remote=$(dirname "$(readlink -f "$0")")
rev=$(git rev-parse --verify "$1^{commit}")
schema() { python3 -B "$remote/snap-schema.py" "$@"; }
want=$(schema rev "$rev")
git fetch -q origin
[ "$(schema published)" != "$want" ] || { echo "snap-rebuild: the snapshots already have schema $want" >&2; exit 0; }
latest=$(schema rev origin/main)
[ "$latest" = "$want" ] || { echo "snap-rebuild: origin/main has schema $latest now, not ${rev:0:12}'s $want; its landing rebuilds the snapshots" >&2; exit 0; }
[ "$(git rev-parse HEAD)" = "$rev" ] || { echo "snap-rebuild: this checkout is not at ${rev:0:12}" >&2; exit 1; }
"$remote/remote-run" bash -euc '
  root=/home/agent/code/leap-scratch
  bin=$PWD/elab/target/release/leap-elab
  "$bin" build-meta "$root/term-elab/meta" "$root/snap/mathlib"
  for p in comppoly compstark aeneas; do "$bin" build-meta "$root/verif-elab/$p-env/meta" "$root/snap/$p"; done'
have=$(schema published)
[ "$have" = "$want" ] || { echo "snap-rebuild: the snapshots have schema $have after the rebuild, not $want" >&2; exit 1; }
echo "snap-rebuild: the four shared snapshots have schema $want (${rev:0:12})" >&2
