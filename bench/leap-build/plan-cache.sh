#!/usr/bin/env bash
# `leap build`'s plan cache (`build::plan_cache`) on a copy of the smoke workspace (smoke.sh, whose toolchain set it
# installs) with a globbed library `Extra` added: the resolver runs again after each change of what it reads (a
# lakefile, the manifest, a globbed directory's listing, a module's header, a variable Lake reads, the targets), and
# not after an edit below a module's header or a run with nothing changed. A run of the resolver writes its entry anew,
# so a miss shows as a changed entry and a hit as the same one.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
leap=$repo/elab/target/release/leap-elab
bash "$here/smoke.sh"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$here/root" "$here/dep" "$work/"
cd "$work/root"
mkdir Extra
echo "def a := 1" > Extra/A.lean
printf '\nlean_lib Extra where\n  globs := #[.submodules `Extra]\n' >> lakefile.lean
unset LEAN_PATH LEAP_LEAN_PATH
# The entries, each by its observations' file and inode.
entries() { find .lake/leap/plans -name observed.json -printf '%h %i\n' 2>/dev/null | sort; }
fails=0
run() { (exec -a leap "$leap" build "$@") > "$work/build.log" 2>&1 || { echo "plan-cache: leap build $* failed" >&2; cat "$work/build.log" >&2; exit 1; }; }
# expect miss|hit WHAT [VAR=VALUE…] [-- TARGET…]: one build of Extra (or the targets), with the variables set.
expect() {
  local want=$1 what=$2; shift 2
  local vars=() targets=(Extra)
  while [ $# -gt 0 ] && [ "$1" != -- ]; do vars+=("$1"); shift; done
  [ "${1:-}" = -- ] && { shift; targets=("$@"); }
  local before; before=$(entries)
  (if [ ${#vars[@]} -gt 0 ]; then export "${vars[@]}"; fi; run "${targets[@]}")
  local got=hit; [ "$(entries)" = "$before" ] || got=miss
  if [ "$got" = "$want" ]; then echo "plan-cache: $what: $got"; else echo "plan-cache: $what: $got, expected $want" >&2; fails=$((fails + 1)); fi
}
expect miss "first run"
python3 -c 'import json, sys; o = json.load(open(sys.argv[1])); print("plan-cache: the resolver read the variables", " ".join(o["env"]), "and started", [" ".join([s["cmd"]] + s["args"]) for s in o["spawned"]])' .lake/leap/plans/*/observed.json
expect hit "nothing changed"
echo "-- edited" >> lakefile.lean
expect miss "root lakefile"
echo "-- edited" >> ../dep/lakefile.lean
expect miss "dependency lakefile"
expect hit "nothing changed after a miss"
[ -f lake-manifest.json ] || { echo "plan-cache: the resolver wrote no manifest" >&2; exit 1; }
echo >> lake-manifest.json
expect miss "manifest"
echo "def b := 2" > Extra/B.lean
expect miss "a file added to a globbed directory"
grep -q '"Extra.B"' .lake/leap/plan.json || { echo "plan-cache: the plan after the miss lacks Extra.B" >&2; fails=$((fails + 1)); }
echo "def a2 := 2" >> Extra/A.lean
expect hit "an edit below a module's header"
{ echo "import Extra.B"; cat Extra/A.lean; } > "$work/A.lean" && mv "$work/A.lean" Extra/A.lean
expect miss "a module's header"
for var in LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=0 LEAN_CC=/bin/false LEAN_AR=/bin/false; do
  expect miss "variable ${var%%=*}" "$var"
done
expect miss "variables unset again"
expect miss "the targets" -- Extra Root
expect hit "the earlier targets' entry" -- Extra
[ "$fails" = 0 ] || { echo "plan-cache: $fails failed" >&2; exit 1; }
echo "plan-cache: pass"
