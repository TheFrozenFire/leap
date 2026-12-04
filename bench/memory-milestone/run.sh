#!/usr/bin/env bash
# remote-run bench/memory-milestone/run.sh leap|stock OUT: the memory milestone's measurement (WORKER-RULES: peak memory
# below stock's), on a whole xlarge: a cold build of all of Mathlib (a fresh checkout of the shared Mathlib pin,
# ml-check's, and its packages, from empty caches and a dropped page cache) on 8 cores, by leap (this checkout's
# measured build, REMOTE_BUILD=measure, in 8 lanes, over the artifact toolchain set its LeapMeta reads) or by stock's
# `lake build`. Sampled: the build cgroup's anonymous memory (bench/cgroup-anon-peak.py: its peak and that peak's parts),
# the process tree's total Pss (bench/memory-census/peak.py) and the wall time. OUT/result.json: side, revision (leap's)
# or Lean version (stock's), Mathlib pin, exit, wallSeconds, peakCgroup, peakCgroupPrivate, peakCgroupShmem,
# peakCgroupMapped, peakPss (bytes), the machine, and the VM's reclaim over the run (vmstat's pgsteal and
# workingset_refault_file, pages: load from outside the build shows there).
set -euo pipefail
side=$1 out=$(realpath -m "$2")
repo=$(pwd)
shared=$HOME/code/leap-scratch
mathlib=$(git -C "$shared/ml-check" rev-parse HEAD)
rm -rf "$out"
mkdir -p "$out" "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/memory-milestone.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

# A fresh checkout of Mathlib at the pin, with its packages at their pinned revisions (fetched from the shared
# checkouts) and the native inputs the build cannot fetch.
export GIT_ALLOW_PROTOCOL=file
project=$work/Mathlib
git init -q "$project"
git -C "$project" fetch -q --depth=1 "$shared/ml-check" "$mathlib"
git -C "$project" checkout -q --detach FETCH_HEAD
python3 - "$project" "$shared/projects/CompPoly/.lake/packages" <<'PACKAGES'
import json, subprocess, sys
from pathlib import Path
project, pinned = map(Path, sys.argv[1:])
manifest = json.loads((project / 'lake-manifest.json').read_text())
packages = project / manifest['packagesDir']
packages.mkdir(parents=True)
for package in manifest['packages']:
    if package['type'] == 'path':
        continue
    name = package['name'].strip('«»')
    checkout = packages / name
    subprocess.run(['git', 'init', '-q', checkout], check=True)
    subprocess.run(['git', '-C', checkout, 'fetch', '-q', '--depth=1', (pinned / name).resolve(), package['rev']], check=True)
    subprocess.run(['git', '-C', checkout, 'checkout', '-q', '--detach', 'FETCH_HEAD'], check=True)
    subprocess.run(['git', '-C', checkout, 'remote', 'add', 'origin', package['url']], check=True)
PACKAGES
while read -r ws package path; do
  case "$ws" in ""|"#"*) continue ;; esac
  [ -z "$ws" ] || continue
  mkdir -p "$(dirname "$project/.lake/packages/$package/$path")"
  cp -a "$shared/projects/CompPoly/.lake/packages/$package/$path" "$project/.lake/packages/$package/$path"
done < "$repo/bench/file-build/mathlib-cold/native-inputs.txt"

case $side in
  leap)
    revision=$(git -C "$repo" rev-parse HEAD)
    toolchain=leanprover--lean4---v$(sed 's/.*:v//' "$project/lean-toolchain")
    set_dir=$shared/deps/leap/$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir "$revision")
    mkdir -p "$work/bin" "$work/home/.cache/leap/toolchains" "$work/elan/toolchains/$toolchain" "$work/tmp"
    ln -s "$set_dir" "$work/home/.cache/leap/toolchains/$toolchain"
    cp "$repo/elab/target/measure/leap-elab" "$repo/elab/target/measure/leap-launch" "$work/bin/"
    ln -s leap-elab "$work/bin/leap"
    HOME="$work/home" LEAP_TOOLCHAIN="$set_dir" "$repo/elab/native.sh" "$work/bin/leap-elab" > "$out/native.log" 2>&1
    build=(env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT -u LEAP_TOOLCHAIN -u LEAP_BUILD_CACHE
      -u LAKE_OVERRIDE_LEAN HOME="$work/home" RUSTUP_HOME="$HOME/.rustup" CARGO_HOME="$HOME/.cargo" ELAN_HOME="$work/elan"
      ELAN= LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= TMPDIR="$work/tmp"
      PATH="$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin" "$work/bin/leap" build -j 8)
    ;;
  stock)
    revision=$(cat "$project/lean-toolchain")
    build=(env -u LEAN_PATH LEAN_NUM_THREADS=8 LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
      PATH="$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" "$HOME/.elan/bin/lake" --old --no-cache build)
    ;;
  *) echo "run.sh leap|stock OUT" >&2; exit 2 ;;
esac

counters() { grep -E '^(pgsteal_kswapd|pgsteal_direct|workingset_refault_file) ' /proc/vmstat; }
counters > "$work/before"
sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null
start=$(date +%s)
status=0
XDG_RUNTIME_DIR=/run/user/$(id -u) PEAK=$out/peak PSS=$out/pss.json SAMPLER=$repo/bench/cgroup-anon-peak.py \
  PEAKPY=$repo/bench/memory-census/peak.py LOG=$out/build.out DIR=$project \
  /usr/bin/systemd-run --user --scope -q --collect -p MemoryAccounting=yes bash -c '
    python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
    (cd "$DIR" && exec taskset -c 0-7 "$@") > "$LOG" 2>&1 & build=$!
    python3 -B "$PEAKPY" "$build" > "$PSS" & pss=$!
    wait "$build"; status=$?
    kill "$sampler"; wait "$sampler" "$pss" || true
    exit "$status"' _ "${build[@]}" || status=$?
wall=$(( $(date +%s) - start ))
counters > "$work/after"
python3 - "$out" "$side" "$revision" "$mathlib" "$status" "$wall" "$work/before" "$work/after" <<'RESULT'
import json, sys
from pathlib import Path
out, side, revision, mathlib, status, wall, before, after = sys.argv[1:]
out = Path(out)
peak = [int(x) for x in (out / 'peak').read_text().split()]
read = lambda p: {k: int(v) for k, v in (l.split() for l in Path(p).read_text().splitlines())}
a, b = read(before), read(after)
cpu = next((l.split(':', 1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')), '')
(out / 'result.json').write_text(json.dumps({
    'side': side, 'revision': revision, 'mathlib': mathlib, 'exit': int(status), 'wallSeconds': int(wall),
    'peakCgroup': peak[0], 'peakCgroupPrivate': peak[6], 'peakCgroupShmem': peak[7], 'peakCgroupMapped': peak[8],
    'peakPss': json.loads((out / 'pss.json').read_text())['peakPss'],
    'machine': {'cpu': cpu, 'cores': len([l for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('processor')])},
    'reclaimPages': {k: b[k] - a[k] for k in a},
}, indent=1) + '\n')
print((out / 'result.json').read_text())
RESULT
exit "$status"
