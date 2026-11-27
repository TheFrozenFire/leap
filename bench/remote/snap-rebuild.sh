#!/usr/bin/env bash
# snap-rebuild.sh REV: rebuild the four shared snapshots (~/code/leap-scratch/snap/{mathlib,comppoly,compstark,aeneas})
# whole with the elaborator of this checkout, at REV, as one remote-run: each from the published module exports
# (leap-elab build-env into a new directory, renamed into place), so that every file the schema covers (the
# environment's layout as well as the elaboration data) is REV's; a rebuild of the elaboration data alone would carry
# the old snapshot's constants over. Run it under the shared data's write lock (land holds it from before its push until
# it publishes). Does nothing when the snapshots already have REV's schema (snap-schema.py). Fails unless the snapshots
# have REV's schema afterwards.
set -euo pipefail
remote=$(dirname "$(readlink -f "$0")")
rev=$(git rev-parse --verify "$1^{commit}")
schema() { python3 -B "$remote/snap-schema.py" "$@"; }
want=$(schema rev "$rev")
[ "$(schema published "$HOME/code/leap-scratch")" != "$want" ] || { echo "snap-rebuild: the snapshots already have schema $want" >&2; exit 0; }
[ "$(git rev-parse HEAD)" = "$rev" ] || { echo "snap-rebuild: this checkout is not at ${rev:0:12}" >&2; exit 1; }
REMOTE_TYPE=xlarge "$remote/remote-run" bash -euc '
  root=/home/agent/code/leap-scratch
  bin=$PWD/elab/target/release/leap-elab
  # build-env MODULES META SNAP into an empty directory: build-env reuses a snapshot already in its directory.
  whole() { rm -rf "$3.new"; "$bin" build-env "$1" "$2" "$3.new"; rm -rf "$3"; mv "$3.new" "$3"; }
  whole "$root/term-elab/mathlib-modules" "$root/term-elab/meta" "$root/snap/mathlib"
  for p in comppoly compstark aeneas; do whole "$root/verif-elab/$p-env/modules" "$root/verif-elab/$p-env/meta" "$root/snap/$p"; done'
have=$(schema published "$HOME/code/leap-scratch")
[ "$have" = "$want" ] || { echo "snap-rebuild: the snapshots have schema $have after the rebuild, not $want" >&2; exit 1; }
echo "snap-rebuild: the four shared snapshots have schema $want (${rev:0:12})" >&2
