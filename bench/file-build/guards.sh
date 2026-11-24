#!/usr/bin/env bash
# guards.sh [BASE]: measure the named guard modules and their import closures against BASE on one VM. BASE is by default
# the main this checkout last merged (its merge base with origin/main), so that the comparison is of the checkout's own
# changes, as land's is (land passes the main it merged): main's landings since would show as the checkout's.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
top=$(git -C "$here" rev-parse --show-toplevel)
cd "$top"
source "$top/bench/remote/lib.sh"
base=$(git rev-parse --verify "${1:-$(git merge-base HEAD origin/main)}^{commit}")
head=$(git rev-parse HEAD)
unset REMOTE_SHARED_GENERATION
shared_pin
trap shared_unpin EXIT
export REMOTE_SHARED_GENERATION=$SHARED_PINNED
out=$HOME/code/leap-scratch/guards/$(basename "$top")
mkdir -p "$(dirname "$out")"
exec 8>"$out.lock"
flock 8
clean=false
[ -n "$(git status --porcelain)" ] || clean=true
key="$head $base $SHARED_PINNED"
cached() {
  [ "$(cat "$out/key" 2>/dev/null)" = "$key" ] || return 1
  local project artifact
  for project in comppoly compstark aeneas; do
    for artifact in status.jsonl memory.json memory-samples.jsonl trace.jsonl; do
      [ -s "$out/files/$project/$artifact" ] && [ -s "$out/reference/files/$project/$artifact" ] || return 1
    done
  done
  [ -s "$out/lean-tests/ours-0.jsonl" ] && [ -s "$out/reference/lean-tests/ours-0.jsonl" ] &&
    [ -s "$out/dependencies/status.jsonl" ] && [ -s "$out/reference/dependencies/status.jsonl" ]
}
if [ "$clean" = true ] && cached; then
  echo "guard results: $out (same revisions and inputs)"
else
  # The Lean-test sample: of the tests the latest finished daily Lean-test run passed, those in the areas that keep
  # regressing (by name: traces, try?, tasks, delab, #eval, grind, simp, match, deriving, linters), at most 100, spread
  # evenly over them.
  runs=$HOME/code/leap-scratch/lean-tests/runs
  latest=$(ls -d "$runs"/*/finished 2>/dev/null | sort | tail -1)
  tests=()
  [ -z "$latest" ] || mapfile -t tests < <(awk '{print $2}' "$(dirname "$latest")/passes.txt" |
    grep -iE 'trace|try|task|delab|eval|grind|simp|match|deriv|lint' | awk '{a[NR] = $0} END {s = NR > 100 ? NR / 100 : 1; for (i = 1; i <= NR; i += s) print a[int(i)]}')
  stage=$(mktemp -d "$(dirname "$out")/.guard.XXXXXXXX")
  trap 'rm -rf "$stage"; shared_unpin' EXIT
  status=0
  env -u REMOTE_SHARED_WRITER -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS \
    RUSTFLAGS=-Ctarget-cpu=x86-64-v3 REMOTE_BUILD=release REMOTE_EXCLUSIVE=1 "$top/bench/remote/remote-run" "$here/guard-run.sh" "$stage" "$base" "${tests[@]}" 8>&- || status=$?
  if [ "$status" = 0 ] && [ "$clean" = true ]; then printf '%s\n' "$key" > "$stage/key"; fi
  rm -rf "$out"
  mv "$stage" "$out"
  echo "guard results: $out"
  [ "$status" = 0 ] || exit "$status"
fi
python3 -B "$here/guard-results.py" "$out" "$base" "$head"
