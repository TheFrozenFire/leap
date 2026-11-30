#!/usr/bin/env bash
# bench/remote/release-tag.sh TAG VM: release TAG of leap: release/build.sh on TAG's commit (a worktree of it, with this
# checkout's release/ beside its sources as .release/), run on the Boat VM VM (remote-run's REMOTE_VM) over the shared
# data's artifact toolchain set of TAG's LeapMeta, then release/cache.sh (its binary cache) on a pool xlarge, into
# ~/artifacts/leap-releases/TAG. Publishing it is a step of its own, once the release is checked:
# release/publish.sh ~/artifacts/leap-releases/TAG ~/sites/leap-release/current.
set -euo pipefail
tag=$1 vm=$2
repo=$(cd "$(dirname "$0")/../.." && pwd)
revision=$(git -C "$repo" rev-parse "$tag^{commit}")
key=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$revision")
source "$repo/bench/remote/lib.sh"
generation=$(shared_generation)
[ -s "$GENERATIONS/$generation/deps/leap/$key/format" ] ||
  { echo "release-tag.sh: shared data generation $generation has no toolchain set deps/leap/$key for $tag" >&2; exit 1; }
tree=$HOME/scratch/release-$tag
dist=$HOME/artifacts/leap-releases/$tag
[ ! -e "$dist" ] || { echo "release-tag.sh: $dist exists" >&2; exit 1; }
git -C "$repo" worktree add -q --detach "$tree" "$revision"
trap 'git -C "$repo" worktree remove --force "$tree"' EXIT
# This checkout's release scripts, untracked beside TAG's sources (TAG may have release/ of its own).
cp -r "$repo/release" "$tree/.release"
(cd "$tree" && REMOTE_VM=$vm "$repo/bench/remote/remote-run" bash .release/build.sh "$tag" . \
  "$HOME/code/leap-scratch/deps/leap/$key" "$tree/dist")
# The release's binary cache: its workspaces built on a pool xlarge (network, room and cores for Mathlib).
(cd "$tree" && env -u REMOTE_VM REMOTE_TYPE=xlarge "$repo/bench/remote/remote-run" bash .release/cache.sh "$tree/dist")
[ "$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$tree/dist/metadata.json")" = "$revision" ]
mkdir -p "$(dirname "$dist")"
mv "$tree/dist" "$dist"
echo "release-tag.sh: $tag is in $dist; publish it with: release/publish.sh $dist ~/sites/leap-release/current"
