#!/usr/bin/env bash
# deps-daily.sh [SHA]: run or resume the daily dependency validation.
set -euo pipefail
repo=$HOME/code/leap
d=$HOME/code/leap-scratch/validate-deps
source "$repo/bench/remote/lib.sh"
mkdir -p "$d"
exec 9>"$d/daily.lock"
flock -n 9
pending=$R/deps-pending
tree=$HOME/code/leap-deps

git -C "$repo" fetch -q origin
resume=false
if [ "$#" = 0 ] && [ -s "$pending" ] && [ ! -e "$(cat "$pending")/finished" ]; then
  resume=true
  out=$(cat "$pending")
  sha=$(cat "$out/revision")
  export REMOTE_SHARED_GENERATION=$(cat "$out/generation")
else
  sha=$(git -C "$repo" rev-parse --verify "${1:-origin/main}^{commit}")
  out=$d/$(date +%m%d-%H%M)-${sha:0:9}
fi
shared_pin
trap shared_unpin EXIT
until shared_format_check "$sha"; do
  if "$resume" || ! shared_regenerating; then
    exit 1
  fi
  say "dependency validation is waiting for the shared export to publish"
  shared_unpin
  flock "$R/shared-write.lock" true
  shared_pin
done
export REMOTE_SHARED_GENERATION=$SHARED_PINNED

[ -e "$tree/.git" ] || git -C "$repo" worktree add -q --detach "$tree" "$sha"
git -C "$tree" checkout -q --detach -f "$sha"
git -C "$tree" clean -fdq
mkdir -p "$out"
printf '%s\n' "$sha" > "$out/revision"
printf '%s\n' "$SHARED_PINNED" > "$out/generation"
printf '%s\n' "$out" > "$pending.tmp"
mv "$pending.tmp" "$pending"

"$repo/bench/remote/deps-lane.sh" "$tree" "$out"
unlink "$pending"
