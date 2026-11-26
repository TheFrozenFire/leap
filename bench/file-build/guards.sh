#!/usr/bin/env bash
# REMOTE_VM=VM guards.sh [BASE [DEPS]]: the landing guard (guard-run.sh, guard-results.py), on VM, your own Boat VM:
# build the named guard modules and their import closures, and Lean core's, on this checkout, and run the Lean-test
# sample here and on BASE. BASE is by default the main this checkout last merged (its merge base with origin/main), as
# land's is (land passes the main it merged). This checkout's builds read the dependency sets in DEPS, by default the
# published ones (~/code/leap-scratch/deps); land passes the sets it made for a landing that changes the artifact
# format (deps-sets.sh's OUT/deps).
set -euo pipefail
: "${REMOTE_VM:?guards.sh runs on your own VM: REMOTE_VM=ID}"
here=$(cd "$(dirname "$0")" && pwd)
top=$(git -C "$here" rev-parse --show-toplevel)
cd "$top"
source "$top/bench/remote/lib.sh"
base=$(git rev-parse --verify "${1:-$(git merge-base HEAD origin/main)}^{commit}")
deps=$(cd "${2:-$HOME/code/leap-scratch/deps}" && pwd)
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
key="$head $base $SHARED_PINNED $deps $(cat "$deps"/*/format "$deps"/*/modules.txt | sha256sum | cut -c1-16)"
cached() {
  [ "$(cat "$out/key" 2>/dev/null)" = "$key" ] || return 1
  local project
  for project in comppoly compstark aeneas; do
    [ -s "$out/files/$project/status.jsonl" ] || return 1
  done
  [ -s "$out/lean-tests/ours-0.jsonl" ] && [ -s "$out/reference/lean-tests/ours-0.jsonl" ] && [ -s "$out/dependencies/status.jsonl" ]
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
  # The sample's results on BASE, kept per BASE, shared data and sample for two days.
  refs=$HOME/code/leap-scratch/guard-reference
  mkdir -p "$refs"
  find "$refs" -mindepth 1 -maxdepth 1 -mtime +2 -exec rm -rf {} +
  refkey=${base:0:12}-g$SHARED_PINNED-$(printf '%s\n' "${tests[@]}" | sha256sum | cut -c1-16)
  stage=$(mktemp -d "$(dirname "$out")/.guard.XXXXXXXX")
  trap 'rm -rf "$stage"; shared_unpin' EXIT
  status=0
  # The published sets are in the shared data; a deps-sets.sh run's (its OUT/deps) come to the VM with the job.
  input=$refs
  [ "$deps" = "$HOME/code/leap-scratch/deps" ] || input=$refs:$(dirname "$deps")
  env -u REMOTE_SHARED_WRITER -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS REMOTE_INPUT="$input" \
    "$top/bench/remote/remote-run" "$here/guard-run.sh" "$stage" "$base" "$refkey" "$deps" "${tests[@]}" 8>&- || status=$?
  if [ "$status" = 0 ] && [ "$clean" = true ]; then printf '%s\n' "$key" > "$stage/key"; fi
  rm -rf "$out"
  mv "$stage" "$out"
  echo "guard results: $out"
  [ "$status" = 0 ] || exit "$status"
fi
python3 -B "$here/guard-results.py" "$out"
