#!/usr/bin/env bash
# deps-daily.sh [SHA]: run or resume the daily dependency validation. An unfinished run resumes when it is of main's
# head and started today; otherwise it is marked abandoned and a run of main's head starts.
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
  old=$(cat "$pending")
  started=${old##*/}
  if [ "$(cat "$old/revision")" = "$(git -C "$repo" rev-parse origin/main)" ] && [ "${started%%-*}" = "$(date +%m%d)" ]; then
    resume=true
  else
    say "abandoning the unfinished dependency validation $old"
    touch "$old/abandoned"
    unlink "$pending"
  fi
fi
if "$resume"; then
  out=$old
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
