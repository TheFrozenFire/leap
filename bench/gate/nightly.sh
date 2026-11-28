#!/usr/bin/env bash
# bench/gate/nightly.sh SHA OUT: the nightly check of main's head SHA, the large counterpart of the CI (gate.sh): every
# module in scope, each shard a remote-run on a gate VM of its own, into OUT/NAME, then the same verdict (verdict.py:
# nothing fails but the recorded deviations), OUT/verdict.txt, exit status 0 when it passes; a line of
# $R/nightlies.jsonl. A failure the CI's selection would not have caught is a cause select.py adds when rerun.
#   mathlib      all of Mathlib, cold, compared with stock (shard-mathlib.sh with every module)
#   core-tests   all of Init and Std from source and Lean and Lake over them with IR, then every Lean test
#                (shard-core-tests.sh over full lists)
set -euo pipefail
sha=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
R=$HOME/code/leap-scratch/remote
S=$HOME/code/leap-scratch
echo "$sha" > "$out/revision"
started=$(date +%s)
tree=$(mktemp -d /tmp/nightly.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
trap 'git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
cd "$tree"
# The nightly's lists, every module and test, in place of select.py's: all of Mathlib's sources, Init, Std, Lean and
# Lake, and every test stock passes.
grep -E '^Mathlib(\.|$)' "$S/snap/mathlib/modules.txt" > bench/gate/mathlib-all.txt
cut -d' ' -f1 "$S/deps/ours/modules.txt" | grep -E '^(Init|Std)(\.|$)' > bench/gate/core-roots.txt
cut -d' ' -f1 "$S/deps/ours/modules.txt" | grep -E '^(Lean|Lake)(\.|$)' > bench/gate/lean-roots.txt
python3 -B -c 'import sys; sys.path.insert(0, "bench/lean-tests"); import run; print("\n".join(sorted(set(t for k in (0, 1) for t in run.shard_targets(run.PREP, k, 2)))))' > bench/gate/tests.txt
shard() {
  local name=$1 t=$SECONDS status=0
  shift
  REMOTE_TYPE=xlarge bench/remote/remote-run "$@" > "$out/$name.log" 2>&1 || status=$?
  echo "$name $status $((SECONDS - t)) $(grep -q '^remote: resuming .*, stopped while idle$' "$out/$name.log" && echo cold || echo warm)" >> "$out/shards.txt"
}
: > "$out/shards.txt"
shard mathlib bench/gate/shard-mathlib.sh "$out/mathlib" bench/gate/mathlib-all.txt &
a=$!
shard core-tests bench/gate/shard-core-tests.sh "$out" &
b=$!
wait "$a" "$b"
cp bench/gate/tests.txt "$out/tests.txt"
status=0
python3 -B bench/gate/verdict.py "$out" || status=$?
ended=$(date +%s)
seconds=$(awk '{s += $3} END {print s + 0}' "$out/shards.txt")
jq -nc --argjson started "$started" --argjson ended "$ended" --arg revision "$sha" \
  --argjson pass "$([ "$status" = 0 ] && echo true || echo false)" --argjson failures "$(jq '.failures | length' "$out/verdict.json")" \
  --argjson vmSeconds "$seconds" '{started: $started, ended: $ended, revision: $revision, pass: $pass, failures: $failures,
    vmSeconds: $vmSeconds, dollars: ($vmSeconds / 3600 * 0.20)}' >> "$R/nightlies.jsonl"
cat "$out/verdict.txt"
exit "$status"
