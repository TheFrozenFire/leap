#!/usr/bin/env bash
# From the Leap checkout, build Mathlib at PIN into OUT with an empty Leap cache.
# Usage: mathlib-cold.sh OUT PIN
set -euo pipefail
out=$(realpath -m "$1")
mathlib=$2
repo=$(pwd)
shared=$HOME/code/leap-scratch
toolchain=leanprover--lean4---v4.35.0
if [[ ! ${REMOTE_SHARED_GENERATION:-} =~ ^[0-9]+$ ]]; then
  printf 'Cold Mathlib needs a pinned shared data generation. Run it through remote-run.\n' >&2
  exit 1
fi
key=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir HEAD)
base=$shared/deps/leap/$key
test -s "$base/leapmeta-key"
test -x "$base/bin/cadical"
test "$(cat "$base/leapmeta-key")" = "$(python3 -B "$repo/bench/remote/leapmeta-key.py" rev HEAD)"
if [ -e "$out/inputs.txt" ]; then
  printf 'Cold Mathlib output already exists at %s.\n' "$out" >&2
  exit 1
fi
mkdir -p "$out" "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/mathlib-cold.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
printf 'Leap %s\nMathlib %s\nGeneration %s\nToolchain %s\n' \
  "$(git rev-parse HEAD)" "$mathlib" "$REMOTE_SHARED_GENERATION" "$key" | tee "$out/inputs.txt"

project=$work/Mathlib
git init -q "$project"
git -C "$project" fetch -q --depth=1 "$shared/ml-check" "$mathlib"
git -C "$project" checkout -q --detach FETCH_HEAD
git -C "$project" remote add origin https://github.com/leanprover-community/mathlib4.git
test "$(cat "$project/lean-toolchain")" = leanprover/lean4:v4.35.0
test ! -e "$project/.lake"
printf '%s\n' "$project" > "$out/workspace.txt"

mkdir -p "$work/cache/toolchains" "$work/empty" "$work/tmp" "$work/bin" "$work/elan/toolchains/$toolchain"
ln -s "$base" "$work/cache/toolchains/$toolchain"
cp --reflink=auto "$repo/elab/target/release/leap-elab" "$work/bin/"
ln -s leap-elab "$work/bin/leap"
cache=$(readlink -m "$HOME/.cache/leap")
mkdir -p "$cache"
stock_elan=${ELAN_HOME:-$HOME/.elan}
uid=$(id -u)
gid=$(id -g)
printf 'Starting leap build on %s with an empty cache and stock roots hidden\n' "$(hostname)"

status=0
/usr/bin/time -f 'wall=%e user=%U sys=%S maxrss_kib=%M' -o "$out/time.txt" \
  sudo -n -E unshare --mount --propagation private bash -euc '
  work=$1
  cache=$2
  stock_elan=$3
  shared=$4
  uid=$5
  gid=$6
  mount --bind "$work/cache" "$cache"
  for root in "$stock_elan/toolchains" "$stock_elan/bin" \
      "$shared/ml-check" "$shared/projects" "$shared/aeneas-lib" \
      "$shared/parse" "$shared/term-elab" "$shared/verif-elab" "$shared/snap"; do
    if [ -d "$root" ]; then mount --bind "$work/empty" "$root"; fi
  done
  cd "$work/Mathlib"
  exec setpriv --reuid "$uid" --regid "$gid" --init-groups --no-new-privs \
    env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT \
      -u LEAP_TOOLCHAIN -u LEAP_BUILD_CACHE -u LEAP_BUILD_LANES -u LAKE_OVERRIDE_LEAN \
      ELAN_HOME="$work/elan" ELAN= LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= \
      LEAP_BUILD_CACHE="$work/build-cache" TMPDIR="$work/tmp" \
      PATH="/home/agent/.cargo/bin:/usr/local/bin:/usr/bin:/bin" \
      "$work/bin/leap" build Mathlib
  ' _ "$work" "$cache" "$stock_elan" "$shared" "$uid" "$gid" > "$out/build.out" 2>&1 || status=$?

printf '%s\n' "$status" > "$out/build.exit"
tail -n 15 "$out/build.out"
state=$project/.lake/leap
if [ -s "$state/set/modules.txt" ]; then
  retained=$out/.lake
  mkdir -p "$retained"
  test ! -e "$retained/set"
  mv -T "$state/set" "$retained/set"
  printf '%s\n' "$retained/set" > "$out/artifact-set.txt"
fi
for name in build.log plan.json; do
  if [ -f "$state/$name" ]; then cp "$state/$name" "$out/"; fi
done
if [ -f "$state/build/status.jsonl" ]; then
  cp "$state/build/status.jsonl" "$out/"
  python3 - "$project" "$state/build" "$out" <<'PY'
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import sys

project, build, out = map(Path, sys.argv[1:])
plan = json.loads((out / "plan.json").read_text())
tracked = subprocess.check_output(
    ["git", "-C", project, "ls-files", "-z", "--", "Mathlib.lean", "Mathlib"]
).decode().split("\0")
expected_files = {name for name in tracked if name.endswith(".lean")}
planned_files = {
    str(path.relative_to(project))
    for m in plan["modules"] if (path := Path(m["file"])).is_relative_to(project)
}
status = list(map(json.loads, (out / "status.jsonl").open()))
rows = {r["module"]: r for r in status}
planned = {m["name"] for m in plan["modules"]}
coverage = dict(
    tracked_mathlib=len(expected_files),
    planned_mathlib=len(expected_files & planned_files),
    missing_mathlib=sorted(expected_files - planned_files),
    planned=len(planned),
    duplicate_plan_rows=len(plan["modules"]) - len(planned),
    recorded=len(rows),
    missing_rows=sorted(planned - rows.keys()),
    extra_rows=sorted(rows.keys() - planned),
    duplicate_rows=len(status) - len(rows),
)
counts = Counter(row["status"] for row in rows.values())
cached = sum(bool(row.get("cached")) for row in rows.values())
stand_ins = sum(bool(row.get("standIn") or row.get("onStandIns")) for row in rows.values())
roots = Counter()

def root(module):
    seen = set()
    while module in rows and rows[module]["status"] == "blocked":
        if module in seen:
            raise ValueError(f"blocked cycle at {module}")
        seen.add(module)
        module = rows[module]["by"]
    return module

for module, row in rows.items():
    if row["status"] == "blocked":
        roots[root(module)] += 1
names = {m for m, row in rows.items() if row["status"] == "failed"} | roots.keys()
report = []
for module in sorted(names, key=lambda m: (-roots[m], m)):
    row = rows.get(module, {})
    report.append(dict(module=module, blocks=roots[module], stage=row.get("stage"),
                       line=row.get("line"), reason=row.get("reason")))
    messages = build / (module + ".messages")
    if messages.is_file():
        (out / "failures").mkdir(exist_ok=True)
        shutil.copyfile(messages, out / "failures" / messages.name)
summary = dict(coverage=coverage, counts=counts, cached=cached, standIns=stand_ins, roots=report)
(out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(dict(counts), "cached", cached)
print(f"plan covers {coverage['planned_mathlib']}/{coverage['tracked_mathlib']} tracked Mathlib sources,"
      f" {coverage['recorded']}/{coverage['planned']} unique status rows")
for row in report:
    print(row["blocks"], row["module"], row["stage"], (row["reason"] or "").splitlines()[:2])
if any(coverage[key] for key in ("missing_mathlib", "missing_rows", "extra_rows", "duplicate_rows", "duplicate_plan_rows")):
    raise SystemExit("Mathlib sources, plan and build status cover different modules")
if cached or stand_ins:
    raise SystemExit(f"Cold Mathlib used {cached} cached modules and {stand_ins} stand-ins")
PY
else
  for log in "$work/cache/resolver/"*.tmp/build.log; do
    if [ -f "$log" ]; then cp "$log" "$out/resolver.log"; fi
  done
  for file in "$work/tmp/"leap-run-*/build/Leap.RunMain.run*; do
    if [ -f "$file" ]; then cp "$file" "$out/"; fi
  done
  if [ "$status" -eq 0 ]; then
    printf 'Cold Mathlib produced no build status.\n' >&2
    exit 1
  fi
fi
exit "$status"
