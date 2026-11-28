#!/usr/bin/env bash
# From the Leap checkout, build Mathlib at PIN into OUT with an empty Leap cache.
# MODULES lists workspace targets, one per line. The default target is Mathlib.
# WORKSPACE is a project checkout relative to the shared data directory.
# Usage: mathlib-cold.sh OUT PIN [MODULES [WORKSPACE]]
set -euo pipefail
out=$(realpath -m "$1")
mathlib=$2
modules=${3:-}
workspace=${4:-}
repo=$(pwd)
shared=$HOME/code/leap-scratch
toolchain=leanprover--lean4---v4.35.0
if [[ ! ${REMOTE_SHARED_GENERATION:-} =~ ^[0-9]+$ ]]; then
  printf 'Cold Mathlib needs a pinned shared data generation. Run it through remote-run.\n' >&2
  exit 1
fi
key=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir HEAD)
base=$shared/deps/leap/$key
expected=$(python3 -B "$repo/bench/remote/leapmeta-key.py" rev HEAD)
if [ ! -s "$base/format" ] || [ ! -x "$base/bin/cadical" ] ||
    [ "$(cat "$base/leapmeta-key" 2>/dev/null)" != "$expected" ]; then
  printf 'Shared generation %s needs toolchain %s with matching LeapMeta and cadical.\n' \
    "$REMOTE_SHARED_GENERATION" "$key" >&2
  exit 1
fi
if [ -e "$out/inputs.txt" ]; then
  printf 'Cold Mathlib output already exists at %s.\n' "$out" >&2
  exit 1
fi
mkdir -p "$out" "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/mathlib-cold.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
if [ -n "$modules" ]; then
  python3 - "$modules" "$work/targets.txt" <<'TARGETS'
from pathlib import Path
import sys

source, out = map(Path, sys.argv[1:])
targets = [line.strip() for line in source.read_text().splitlines() if line.strip()]
if not targets or any(len(target.split()) != 1 for target in targets):
    raise SystemExit(f"{source}: expected one workspace target per line")
if len(set(targets)) != len(targets):
    raise SystemExit(f"{source}: duplicate workspace targets")
out.write_text("\n".join(targets) + "\n")
TARGETS
else
  printf 'Mathlib\n' > "$work/targets.txt"
fi
cp "$work/targets.txt" "$out/targets.txt"
case "$workspace" in
  '') reference=mathlib ;;
  projects/CompPoly) reference=comppoly ;;
  projects/CompStark) reference=compstark ;;
  aeneas-lib/backends/lean) reference=aeneas ;;
  projects/Clean) reference=clean ;;
  *) printf 'Unknown cold build workspace %s.\n' "$workspace" >&2; exit 1 ;;
esac

# Fetch tracked source files at each pinned commit through Git's local transport.
export GIT_ALLOW_PROTOCOL=file
if [ -z "$workspace" ]; then
  source_repo=$shared/ml-check
  project_root=$work/Mathlib
  project=$project_root
  revision=$mathlib
  packages=$shared/projects/CompPoly/.lake/packages
else
  source=$shared/$workspace
  source_repo=$(git -C "$source" rev-parse --show-toplevel)
  project_root=$work/project
  project=$(realpath -m "$project_root/$(realpath --relative-to="$source_repo" "$source")")
  revision=$(git -C "$source_repo" rev-parse HEAD)
  packages=$source/.lake/packages
fi
printf 'Leap %s\nMathlib %s\nGeneration %s\nToolchain %s\nWorkspace %s\nProject %s\n' \
  "$(git rev-parse HEAD)" "$mathlib" "$REMOTE_SHARED_GENERATION" "$key" "$reference" "$revision" |
  tee "$out/inputs.txt"
git init -q "$project_root"
git -C "$project_root" fetch -q --depth=1 "$source_repo" "$revision"
git -C "$project_root" checkout -q --detach FETCH_HEAD
git -C "$project_root" remote add origin "$(git -C "$source_repo" remote get-url origin)"
test "$(cat "$project/lean-toolchain")" = leanprover/lean4:v4.35.0
test ! -e "$project/.lake"
python3 - "$project" "$packages" <<'PACKAGES'
import json
from pathlib import Path
import subprocess
import sys

project, pinned = map(Path, sys.argv[1:])

def git(checkout, *args):
    subprocess.run(["git", "-C", checkout, *args], check=True)

manifest = json.loads((project / "lake-manifest.json").read_text())
packages = project / manifest["packagesDir"]
packages.mkdir(parents=True)
for package in manifest["packages"]:
    if package["type"] == "path":
        continue
    name = package["name"]
    # Lake renders escaped names in the manifest and uses the unescaped name for the directory.
    if name.startswith("«") and name.endswith("»"):
        name = name[1:-1]
    revision = package["rev"]
    source = (pinned / name).resolve()
    actual = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise SystemExit(f"{source}: expected pinned revision {revision}, found {actual}")
    checkout = packages / name
    git(packages, "init", "-q", checkout)
    git(checkout, "fetch", "-q", "--depth=1", source, revision)
    git(checkout, "checkout", "-q", "--detach", "FETCH_HEAD")
    git(checkout, "remote", "add", "origin", package["url"])
PACKAGES
mathlib_source=$project
if [ -n "$workspace" ]; then
  mathlib_source=$project/.lake/packages/mathlib
fi
if [ "$(git -C "$mathlib_source" rev-parse HEAD)" != "$mathlib" ]; then
  printf 'Expected Mathlib revision %s in %s.\n' "$mathlib" "$mathlib_source" >&2
  exit 1
fi
printf '%s\n' "$project" > "$out/workspace.txt"

mkdir -p "$work/cache/toolchains" "$work/empty" "$work/tmp" "$work/bin" "$work/elan/toolchains/$toolchain"
ln -s "$base" "$work/cache/toolchains/$toolchain"
cp --reflink=auto "$repo/elab/target/release/leap-elab" "$work/bin/"
ln -s leap-elab "$work/bin/leap"
# The toolchain's native library ships with leap, as stock's libleanshared ships with its toolchain: built for this
# binary from the toolchain set before the build, next to the binary, where the build loads it.
LEAP_TOOLCHAIN=$base "$repo/elab/native.sh" "$work/bin/leap-elab" > "$out/native.log" 2>&1
cache=$(readlink -m "$HOME/.cache/leap")
mkdir -p "$cache"
stock_elan=${ELAN_HOME:-$HOME/.elan}
uid=$(id -u)
gid=$(id -g)
printf 'Starting leap build on %s with an empty cache and stock roots hidden\n' "$(hostname)"

status=0
/usr/bin/time -f 'wall=%e user=%U sys=%S maxrss_kib=%M' -o "$out/time.txt" \
  sudo -n -E unshare --mount --net --propagation private bash -euc '
  work=$1
  cache=$2
  stock_elan=$3
  shared=$4
  uid=$5
  gid=$6
  project=$7
  mount --bind "$work/cache" "$cache"
  for root in "$stock_elan/toolchains" "$stock_elan/bin" \
      "$shared/ml-check" "$shared/projects" "$shared/aeneas-lib" \
      "$shared/parse" "$shared/term-elab" "$shared/verif-elab" "$shared/snap"; do
    if [ -d "$root" ]; then mount --bind "$work/empty" "$root"; fi
  done
  cd "$project"
  mapfile -t targets < "$work/targets.txt"
  exec setpriv --reuid "$uid" --regid "$gid" --init-groups --no-new-privs \
    env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT \
      -u LEAP_TOOLCHAIN -u LEAP_BUILD_CACHE -u LEAP_BUILD_LANES -u LAKE_OVERRIDE_LEAN \
      ELAN_HOME="$work/elan" ELAN= LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= \
      LEAP_BUILD_CACHE="$work/build-cache" TMPDIR="$work/tmp" \
      PATH="/home/agent/.cargo/bin:/usr/local/bin:/usr/bin:/bin" \
      "$work/bin/leap" build "${targets[@]}"
  ' _ "$work" "$cache" "$stock_elan" "$shared" "$uid" "$gid" "$project" > "$out/build.out" 2>&1 || status=$?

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
for part in dependencies build; do
  if [ -f "$state/$part/status.jsonl" ]; then
    kept=$out/.lake/leap/$part
    mkdir -p "$kept"
    cp "$state/$part/status.jsonl" "$kept/"
    find "$state/$part" -maxdepth 1 -type f -name '*.messages' -exec cp -t "$kept" {} +
  fi
done
if [ -d "$out/.lake/leap" ]; then
  python3 - "$mathlib_source" "$out" "$base/modules.txt" "${modules:+closure}" <<'PY'
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
import sys

project, out, base_manifest = map(Path, sys.argv[1:4])
scope = sys.argv[4] or "all"
plan = json.loads((out / "plan.json").read_text())
graph = {row["name"]: row for row in plan["modules"]}
base = {line.split()[0] for line in base_manifest.read_text().splitlines() if line.strip()}
requested = set((out / "targets.txt").read_text().splitlines())
resolved = {row["target"] for row in plan["targets"]}

def sources(names):
    files = (Path(graph[name]["file"]) for name in names)
    return {
        str(file.relative_to(project)) for file in files
        if file == project / "Mathlib.lean" or file.is_relative_to(project / "Mathlib")
    }

closure = set()
missing = set()
todo = [name for target in plan["targets"] for name in target["modules"]]
while todo:
    name = todo.pop()
    if name in closure:
        continue
    if name not in graph:
        missing.add(name)
        continue
    closure.add(name)
    todo.extend(
        imp["module"] for imp in graph[name]["imports"]
        if imp["module"] not in base or imp["module"] in graph
    )

tracked = subprocess.check_output(
    ["git", "-C", project, "ls-files", "-z", "--", "Mathlib.lean", "Mathlib"]
).decode().split("\0")
tracked_files = {name for name in tracked if name.endswith(".lean")}
planned_files = sources(graph)
expected_files = sources(closure) if scope == "closure" else tracked_files
rows = {}
message_files = {}
duplicate_rows = 0
for part in ("dependencies", "build"):
    directory = out / ".lake/leap" / part
    status = directory / "status.jsonl"
    if not status.is_file():
        continue
    part_rows = [json.loads(line) for line in status.read_text().splitlines()]
    by_module = {row["module"]: row for row in part_rows}
    duplicate_rows += len(part_rows) - len(by_module)
    rows.update(by_module)
    message_files.update({name: directory / f"{name}.messages" for name in by_module})
with (out / "status.jsonl").open("w") as status:
    for row in rows.values():
        print(json.dumps(row), file=status)
planned = set(graph)
coverage = dict(
    scope=scope,
    targets=len(requested),
    tracked_mathlib=len(tracked_files),
    expected_mathlib=len(expected_files),
    planned_mathlib=len(expected_files & planned_files),
    missing_mathlib=sorted(expected_files - planned_files),
    untracked_mathlib=sorted(planned_files - tracked_files),
    missing_targets=sorted(requested - resolved),
    extra_targets=sorted(resolved - requested),
    duplicate_targets=len(plan["targets"]) - len(resolved),
    empty_targets=sorted(target["target"] for target in plan["targets"] if not target["modules"]),
    missing_imports=sorted(missing),
    extra_plan_modules=sorted(planned - closure),
    planned=len(planned),
    duplicate_plan_rows=len(plan["modules"]) - len(planned),
    recorded=len(rows),
    missing_rows=sorted(planned - rows.keys()),
    extra_rows=sorted(rows.keys() - planned),
    duplicate_rows=duplicate_rows,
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
    messages = message_files.get(module)
    if messages is not None and messages.is_file():
        (out / "failures").mkdir(exist_ok=True)
        shutil.copyfile(messages, out / "failures" / messages.name)
summary = dict(coverage=coverage, counts=counts, cached=cached, standIns=stand_ins, roots=report)
(out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(dict(counts), "cached", cached)
print(f"plan covers {coverage['planned_mathlib']}/{coverage['expected_mathlib']} expected Mathlib sources,"
      f" {coverage['recorded']}/{coverage['planned']} unique status rows")
for row in report:
    print(row["blocks"], row["module"], row["stage"], (row["reason"] or "").splitlines()[:2])
errors = (
    "missing_mathlib", "untracked_mathlib", "missing_targets", "extra_targets", "duplicate_targets", "empty_targets",
    "missing_imports", "extra_plan_modules", "duplicate_plan_rows", "missing_rows", "extra_rows", "duplicate_rows",
)
if any(coverage[key] for key in errors):
    raise SystemExit("Mathlib targets, sources, plan and build status cover different modules")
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
