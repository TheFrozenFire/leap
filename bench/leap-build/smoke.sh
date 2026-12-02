#!/usr/bin/env bash
# `leap build Dep smoke` of a root package and its local dependency, both configured by `lakefile.lean`, from a fresh copy (no
# Lake configuration cache, sources the user cache has not seen), then `leap exe smoke`, on the checkout's own
# toolchain set (`deps/leap/NAME`, NAME what `leapmeta-key.py dir HEAD` names): it passes when both succeed, the
# program prints `smoke 42` and `leap exe` builds nothing `leap build` built.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/elab/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/remote/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -s "$scratch/deps/leap/$name" "$base.$$" && mv -T "$base.$$" "$base"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$here/root" "$here/dep" "$work/"
# Sources of this run alone: every module is built, none taken from the user cache.
for f in "$work"/dep/Dep.lean "$work"/root/Root.lean "$work"/root/Main.lean; do echo "-- run $$ $(date +%s%N)" >> "$f"; done
cd "$work/root"
unset LEAN_PATH LEAP_LEAN_PATH
(exec -a leap "$leap" build Dep smoke) || { echo "leap-build smoke: leap build failed" >&2; exit 1; }
out=$( (exec -a leap "$leap" exe smoke) 2> "$work/exe.log" ) || { cat "$work/exe.log" >&2; echo "leap-build smoke: leap exe smoke failed" >&2; exit 1; }
# The build before built every module the program takes, over the dependency set the program's build finds.
! grep -q "Built" "$work/exe.log" || { cat "$work/exe.log" >&2; echo "leap-build smoke: leap exe smoke rebuilt modules leap build had built" >&2; exit 1; }
[ "$out" = "smoke 42" ] || { echo "leap-build smoke: leap exe smoke printed '$out', not 'smoke 42'" >&2; exit 1; }
echo "leap-build smoke: pass"
