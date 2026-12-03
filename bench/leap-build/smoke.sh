#!/usr/bin/env bash
# `leap build Dep smoke` of a root package and its local dependency, both configured by `lakefile.lean`, from a fresh copy (no
# Lake configuration cache, sources the user cache has not seen), then `leap exe smoke`, on the checkout's own
# toolchain set (`deps/leap/NAME`, NAME what `leapmeta-key.py dir HEAD` names): it passes when both succeed, the
# program prints `smoke 42`, `leap exe` builds nothing `leap build` built, and a package over the root built next
# builds nothing but its own module.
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
# A package over the root, built next with the same cache: Root, built above over the dependency set of Dep, is a
# dependency here, built over the toolchain's set, and comes from the user cache as Dep does: nothing is built but Top.
mkdir -p "$work/top"
cp "$work/root/lean-toolchain" "$work/top/"
printf 'import Lake\nopen Lake DSL\n\npackage top\n\nrequire root from ".." / "root"\n\nlean_lib Top\n' > "$work/top/lakefile.lean"
printf 'import Root\n\ndef Top.value : Nat := Root.value + 1\n' > "$work/top/Top.lean"
cd "$work/top"
(exec -a leap "$leap" build Top) > "$work/top.log" 2>&1 || { cat "$work/top.log" >&2; echo "leap-build smoke: leap build Top failed" >&2; exit 1; }
built=$(grep -o "Built [A-Za-z.]*" "$work/top.log" | sort -u | tr '\n' ' ')
[ "$built" = "Built Top " ] || { cat "$work/top.log" >&2; echo "leap-build smoke: leap build Top built $built, not Top alone" >&2; exit 1; }
echo "leap-build smoke: pass"
