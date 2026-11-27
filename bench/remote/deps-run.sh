#!/usr/bin/env bash
# deps-run.sh PART...: run or resume the dependency validation's parts PART... (deps-lane.sh) at main's head. An
# unfinished run of the same parts resumes when it is of main's head and started today; otherwise it is marked
# abandoned and a run of main's head starts. Runs of different part sets run side by side.
set -euo pipefail
repo=$HOME/code/leap
d=$HOME/code/leap-scratch/validate-deps
source "$repo/bench/remote/lib.sh"
mkdir -p "$d"
set=$(IFS=+; echo "$*")
exec 9>"$d/$set.lock"
flock -n 9
mkdir -p "$R/deps-pending"
pending=$R/deps-pending/$set
tree=$HOME/code/leap-deps-$set

git -C "$repo" fetch -q origin
resume=false
if [ -s "$pending" ] && [ ! -e "$(cat "$pending")/finished" ]; then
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
  sha=$(git -C "$repo" rev-parse --verify "origin/main^{commit}")
  out=$d/$(date +%m%d-%H%M)-${sha:0:9}
  # A run of another part set may start this minute at this revision: the directory is claimed by its creation.
  until mkdir "$out" 2> /dev/null; do sleep 60; out=$d/$(date +%m%d-%H%M)-${sha:0:9}; done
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

"$repo/bench/remote/deps-lane.sh" "$tree" "$out" "$@"
unlink "$pending"
# Older runs' dependency sets and checkpoints go: the two latest runs of each part keep theirs.
python3 -B "$repo/bench/remote/deps-prune.py"
