#!/usr/bin/env bash
# deps-sets.sh SHA: the projects' dependency sets made again with revision SHA's elaborator and published into the shared
# data's working copy (deps-publish.sh), for a landing that changes the artifact format (land runs it under
# shared-write): the dependency lane's chain of the parts the sets need (toolchain, core, mathlib, compstark-deps; no
# boards), in a worktree at SHA, into ~/code/leap-scratch/validate-deps/sets-SHORT.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
source "$REMOTE_DIR/deps-lib.sh"
sha=$(git -C "$HOME/code/leap" rev-parse --verify "$1^{commit}")
tree=$(mktemp -d /tmp/deps-sets.XXXXXX)
git -C "$HOME/code/leap" worktree add -q --detach "$tree" "$sha"
trap 'git -C "$HOME/code/leap" worktree remove --force "$tree"' EXIT
out=$HOME/code/leap-scratch/validate-deps/sets-${sha:0:9}
mkdir -p "$out"
printf '%s\n' "$sha" > "$out/revision"
printf '%s\n' toolchain core mathlib compstark-deps > "$out/parts.txt"
rm -f "$out"/*.ended
part toolchain '' REMOTE_EXCLUSIVE=1
part core '' REMOTE_EXCLUSIVE=1
part mathlib toolchain REMOTE_TYPE=xlarge "REMOTE_DEPS_CHECKPOINT=$out/checkpoints/mathlib"
part compstark-deps mathlib REMOTE_TYPE=xlarge
"$REMOTE_DIR/deps-publish.sh" "$out"
rm -rf "$out/checkpoints"
