#!/usr/bin/env bash
# bench/remote/port-branch.sh OLD NEW CUT P0 BRANCH: move branch BRANCH of the old repository's clone OLD (whose main's
# commit CUT the public repository's first commit P0 was made from) to the public repository's clone NEW, without
# rebasing: BRANCH must contain CUT (its owner merged it), and its whole change since CUT to the public paths (every path
# outside bench-internal/, lab-internal/ and agents/) becomes one commit on top of P0 in NEW, branch BRANCH, with a
# trailer naming the commit it was ported from; that commit's tree is BRANCH's public part. Its change to the internal
# paths stays on BRANCH in OLD, which keeps all of its history. Prints the new commit.
set -euo pipefail
old=$1 new=$2 cut=$3 p0=$4 branch=$5
head=$(git -C "$old" rev-parse --verify "$branch^{commit}")
git -C "$old" merge-base --is-ancestor "$cut" "$head" ||
  { echo "port-branch.sh: $branch does not contain $cut: merge it first" >&2; exit 1; }
! git -C "$new" rev-parse -q --verify "refs/heads/$branch" > /dev/null ||
  { echo "port-branch.sh: $new already has a branch $branch" >&2; exit 1; }
internal='^(bench-internal|lab-internal|agents)/'
patch=$(mktemp)
trap 'rm -f "$patch"' EXIT
mapfile -t public < <(git -C "$old" diff --name-only --no-renames "$cut" "$head" | grep -vE "$internal" | sed 's/^/:(literal)/')
[ "${#public[@]}" = 0 ] || git -C "$old" diff --binary --no-renames "$cut" "$head" -- "${public[@]}" > "$patch"
work=$(mktemp -d)
git -C "$new" worktree add -q -b "$branch" "$work" "$p0"
trap 'rm -f "$patch"; git -C "$new" worktree remove --force "$work"' EXIT
[ ! -s "$patch" ] || git -C "$work" apply --index --binary "$patch"
git -C "$work" commit -q --allow-empty -m "$branch: its change since the cutover, ported from the old repository" \
  -m "Ported-from: zksecurity/leap-internal@$head"
git -C "$work" rev-parse HEAD
