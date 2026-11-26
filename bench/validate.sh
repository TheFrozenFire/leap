#!/usr/bin/env bash
# validate.sh SHA OUT: the full suites on one commit. Builds commit SHA once in a temporary worktree (elab/build.sh and
# the meta layer's image) and runs, with that one binary, the term-elab corpus (elab/score.sh's run), the verification
# board (elab/verif-run.sh on $s/verif-elab), the file-build board, the rc-check file builds and the fixture suite, one validate-part.sh part after another, and
# validate-board.sh's boards and passes.txt. bench/remote/validate.sh runs the parts on Boat VMs in parallel. Run it
# as a systemd user unit.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
[ ! -e "$2" ] || { echo "validate.sh: $2 exists" >&2; exit 1; }
mkdir -p "$2"
out=$(cd "$2" && pwd)
wt=$(mktemp -d /tmp/validate.XXXXXX)
cleanup() {
  rm -f "$wt/elab/target"
  git -C "$repo" worktree remove --force "$wt"
}
trap cleanup EXIT
git -C "$repo" worktree add -q --detach "$wt" "$sha"
# The release builds' artifacts persist across runs.
mkdir -p "$s/validate-target"
ln -s "$s/validate-target" "$wt/elab/target"
echo "$sha" > "$out/revision"
"$wt/elab/build.sh" > "$out/build.log" 2>&1
(cd "$wt/elab/lean-meta" && lake build -q) >> "$out/build.log" 2>&1
"$wt/elab/native.sh" >> "$out/build.log" 2>&1
for part in term verification-comppoly verification-compstark verification-aeneas files-comppoly files-compstark files-aeneas rc-check heap-check fixtures; do
  "$repo/bench/validate-part.sh" "$wt" "$out" "$part"
done
"$repo/bench/validate-board.sh" "$out"
