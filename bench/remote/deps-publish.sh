#!/usr/bin/env bash
# deps-publish.sh OUT: the dependency sets of the parts run OUT (a dependency lane's or deps-sets.sh's) completed into the
# shared data's working copy, for shared-write to publish (deps-lib.sh's deps_sets: deps/core core's set, deps/lean
# toolchain's, deps/comppoly and deps/aeneas mathlib's, deps/compstark compstark-deps's), hard-linked copies, each
# replacing the previous whole. A project's set its build would find no usable artifact in for a module it imports
# (deps-usable.py) is not published: the previous one stays, and OUT/refused.txt names the modules (empty when none).
# A run that made the artifact toolchain set (part leap, over its own Lean core) publishes it as its revision's
# deps/leap/DIR (leap-publish.sh) together with the sets built over it, mathlib's and compstark-deps': all three or none
# of them, so that no published set is built over a Lean core its toolchain set lacks.
set -euo pipefail
out=$1 d=$HOME/code/leap-scratch/deps
here=$(dirname "$(readlink -f "$0")")
mkdir -p "$d"
source "$here/deps-lib.sh"
refused=$(deps_sets | python3 -B "$here/deps-usable.py" "$out") || [ -n "$refused" ]
if [ -n "$refused" ]; then printf '%s\n' "$refused"; fi > "$out/refused.txt"
held=
if grep -qsx leap "$out/parts.txt"; then
  if [ -e "$out/leap.done" ] && [ -e "$out/mathlib.done" ] && [ -e "$out/compstark-deps.done" ] && [ ! -s "$out/refused.txt" ]; then
    "$here/leap-publish.sh" "$out/leap/set" "$(cd "$HOME/code/leap" && python3 -B "$here/leapmeta-key.py" dir "$(cat "$out/revision")")"
  else
    held='mathlib compstark-deps'
    echo "deps-publish.sh: not publishing the run's toolchain set nor the sets over it: leap, mathlib and compstark-deps did not all complete with usable sets" >&2
  fi
fi
deps_sets | while read -r p part; do
  [ -e "$out/$part.done" ] || continue
  case " $held " in *" $part "*) continue ;; esac
  if grep -q "^$p " "$out/refused.txt"; then
    echo "deps-publish.sh: not publishing deps/$p: its project's build would find no usable artifact for these modules:" >&2
    grep "^$p " "$out/refused.txt" >&2
    continue
  fi
  rm -rf "$d/$p.new"
  cp -al "$out/$part/set" "$d/$p.new"
  rm -rf "$d/$p"
  mv "$d/$p.new" "$d/$p"
done
