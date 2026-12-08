#!/usr/bin/env bash
# kernel-arena/elab-ab.sh OUT [ROUNDS] [BASE]: leap-side elaboration A/B for kernel changes that touch
# the term store, the evaluator, or the typed query path (declare/flush and whnfUnder/inferUnder/defEqUnder
# with locals). Runs on an exclusive pool VM from a checkout outside ~/kp-wt/:
#   REMOTE_EXCLUSIVE=1 bench/remote/remote-run submit -- bench/kernel-arena/elab-ab.sh OUT [ROUNDS] [BASE]
#
# Fixed workload: four CompPoly guard modules (from bench/file-build/guards.txt) with their import closures,
# built end-to-end by `leap-elab build` over the published dependency set, alternating `base` and `cand`
# over ROUNDS (default 3) rounds on the same VM with cold page cache, measuring user instructions
# (`perf stat -e instructions:u,task-clock`), cgroup peak anonymous memory (`bench/cgroup-anon-peak.py`),
# peak process RSS (`/usr/bin/time`), and wall time.
#
# Verdict (exits 0 on pass, 1 on fail): pass when every round builds cleanly with matching module counts,
# positive instructions:u and peakCgroup, median instructions:u rose at most 1.0%, and median peakCgroup
# rose at most 5.0% (matching bench/gate/verdict.py's peakCgroup gate on parallel file builds).
set -euo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
rounds=${2:-3}
tree=$(git rev-parse --show-toplevel)
base=$(git -C "$tree" rev-parse "${3:-$(git -C "$tree" merge-base HEAD origin/main)}")
cand=$(git -C "$tree" rev-parse HEAD)
s=${SCRATCH:-$HOME/code/leap-scratch}
image=$tree/elab/lean-meta/.lake/build/lib/lean

modules=(
  CompPoly.Univariate.Raw.Proofs
  CompPoly.Fields.Binary.Tower.Concrete.Field
  CompPoly.Data.ExtTreeMap.ExtTreeMap
  CompPoly.LinearAlgebra.Dense.KernelInPlaceCorrectness
)

echo "$base" > "$out/base"
echo "$cand" > "$out/cand"
printf '%s\n' "${modules[@]}" > "$out/modules.txt"
lscpu > "$out/lscpu.txt"

work=/var/tmp/elab-ab
rm -rf "$work"
mkdir -p "$work/bin" "$work/base-src" "$work/base-target"

# Build candidate (remote-run already built elab/target/release/leap-elab; ensure up-to-date)
(cd "$tree/elab" && cargo build --release -q) > "$out/build-cand.log" 2>&1
cp "$tree/elab/target/release/leap-elab" "$work/bin/cand"

# Build base from scratch with identical release profile in /var/tmp
git -C "$tree" archive "$base" | tar -x -C "$work/base-src"
(cd "$work/base-src/elab" && CARGO_TARGET_DIR="$work/base-target" cargo build --release -q) > "$out/build-base.log" 2>&1
cp "$work/base-target/release/leap-elab" "$work/bin/base"
rm -rf "$work/base-src" "$work/base-target"
sha256sum "$work/bin/base" "$work/bin/cand" > "$out/binaries.sha256"

# Resolve published CompPoly toolchain + dependency set (identical to bench/validate-builds.sh)
tc_name=$(python3 -B "$tree/bench/remote/leapmeta-key.py" dir "$cand")
[ -s "$s/deps/leap/$tc_name/format" ] || { echo "elab-ab: missing toolchain deps/leap/$tc_name" >&2; exit 1; }
deps=$(SCRATCH=$s "$tree/bench/project-set.sh" "$tree" comppoly)
lean_path="$(cat "$s/verif-elab/comppoly-env/lean-path.txt"):$image"
proj_checkout="$s/projects/CompPoly"
sampler="$tree/bench/cgroup-anon-peak.py"

# Build native lib & warm VM-local startup caches once per binary
for side in base cand; do
  LEAP_TOOLCHAIN="$s/deps/leap/$tc_name" "$tree/elab/native.sh" "$work/bin/$side" > "$out/native-$side.log" 2>&1
  warm="$work/warm-$side"
  rm -rf "$warm"
  LEAP_TOOLCHAIN="$s/deps/leap/$tc_name" LEAP_LEAN_PATH="$lean_path" \
    taskset -c 0-7 "$work/bin/$side" build "$proj_checkout" "$deps" \
      "$s/verif-elab/comppoly-env/modules" "$s/verif-elab/comppoly-env/meta" \
      "$s/parse/stock/comppoly/export.jsonl" "$warm" --startup-only "${modules[@]}" \
      > "$out/warm-$side.log" 2>&1
  rm -rf "$warm"
done

run_one() {
  local side=$1 r=$2
  local d="$work/run-${side}-${r}"
  rm -rf "$d"
  local perf_out="$out/${side}-${r}.perf"
  local time_out="$out/${side}-${r}.time"
  local peak_out="$out/${side}-${r}.peak"
  local log_out="$out/${side}-${r}.log"
  local status_out="$out/${side}-${r}.status.jsonl"

  sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null
  rm -f "$perf_out" "$time_out" "$peak_out" "$log_out" "$status_out"

  local rc=0
  PEAK="$peak_out" SAMPLER="$sampler" XDG_RUNTIME_DIR="/run/user/$(id -u)" \
    LEAP_TOOLCHAIN="$s/deps/leap/$tc_name" LEAP_LEAN_PATH="$lean_path" \
    taskset -c 0-7 /usr/bin/systemd-run --user --scope -q --collect -p MemoryAccounting=yes bash -c \
    'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
     perf stat -x, -e instructions:u,task-clock -o "$1" -- /usr/bin/time -f "TIME %e %M" -o "$2" "${@:3}"
     status=$?
     kill $sampler 2>/dev/null || true
     wait $sampler 2>/dev/null || true
     exit $status' _ "$perf_out" "$time_out" \
    "$work/bin/$side" build "$proj_checkout" "$deps" \
      "$s/verif-elab/comppoly-env/modules" "$s/verif-elab/comppoly-env/meta" \
      "$s/parse/stock/comppoly/export.jsonl" "$d" "${modules[@]}" \
      > "$log_out" 2>&1 || rc=$?

  echo "$rc" > "$out/${side}-${r}.exit"
  if [ -s "$d/status.jsonl" ]; then
    cp "$d/status.jsonl" "$status_out"
  else
    : > "$status_out"
  fi
  rm -rf "$d"
}

for r in $(seq 1 "$rounds"); do
  if [ $((r % 2)) -eq 1 ]; then pair="base cand"; else pair="cand base"; fi
  for side in $pair; do
    run_one "$side" "$r"
  done
done

rm -rf "$work"

python3 - "$out" "$rounds" <<'PY'
import json, re, statistics, sys
out, rounds = sys.argv[1], int(sys.argv[2])

def read_round(side, r):
    vals = {}
    for line in open(f'{out}/{side}-{r}.perf'):
        p = line.strip().split(',')
        if len(p) >= 3:
            try:
                vals[p[2]] = float(p[0])
            except ValueError:
                pass
    iu = vals.get('instructions:u')
    cpu = vals.get('task-clock', 0.0) / 1000.0
    m = re.search(r'TIME\s+([0-9.]+)\s+(\d+)', open(f'{out}/{side}-{r}.time').read())
    wall = float(m.group(1)) if m else -1.0
    rss_kib = int(m.group(2)) if m else 0
    peak_parts = open(f'{out}/{side}-{r}.peak').read().split() if open(f'{out}/{side}-{r}.peak').read().strip() else []
    peak_cgroup = int(peak_parts[0]) if len(peak_parts) >= 1 else 0
    peak_memory = int(peak_parts[2]) if len(peak_parts) >= 3 else 0
    log = open(f'{out}/{side}-{r}.log').read()
    ok = (
        int(open(f'{out}/{side}-{r}.exit').read().strip()) == 0
        and 'file build: ' in log
        and 'build failed: ' not in log
    )
    status_lines = [l for l in open(f'{out}/{side}-{r}.status.jsonl').read().splitlines() if l.strip()]
    return {
        'instructions:u': iu,
        'cpu': cpu,
        'wall': wall,
        'rss_kib': rss_kib,
        'peak_cgroup_bytes': peak_cgroup,
        'peak_memory_bytes': peak_memory,
        'ok': ok,
        'modules': len(status_lines),
    }

sides = {}
failures = []
for side in ('base', 'cand'):
    runs = [read_round(side, r) for r in range(1, rounds + 1)]
    if not all(x['ok'] for x in runs):
        failures.append(f'{side} failed a build round')
    if any(x['instructions:u'] is None or x['instructions:u'] <= 0 for x in runs):
        failures.append(f'{side} missing instructions:u')
    if any(x['peak_cgroup_bytes'] <= 0 for x in runs):
        failures.append(f'{side} missing peak_cgroup_bytes')
    mod_counts = {x['modules'] for x in runs}
    if len(mod_counts) != 1 or next(iter(mod_counts)) == 0:
        failures.append(f'{side} inconsistent/empty module counts: {sorted(mod_counts)}')
    sides[side] = {
        'runs': runs,
        'instructions:u': statistics.median(x['instructions:u'] or 0.0 for x in runs),
        'cpu': statistics.median(x['cpu'] for x in runs),
        'wall': statistics.median(x['wall'] for x in runs),
        'rss_kib': statistics.median(x['rss_kib'] for x in runs),
        'peak_cgroup_bytes': statistics.median(x['peak_cgroup_bytes'] for x in runs),
        'peak_memory_bytes': statistics.median(x['peak_memory_bytes'] for x in runs),
        'modules': runs[0]['modules'],
    }

if sides['base']['modules'] != sides['cand']['modules']:
    failures.append(f"module count mismatch (base {sides['base']['modules']}, cand {sides['cand']['modules']})")

delta = {}
for k in ('instructions:u', 'cpu', 'wall', 'rss_kib', 'peak_cgroup_bytes', 'peak_memory_bytes'):
    b, c = sides['base'][k], sides['cand'][k]
    delta[k] = (c / b - 1.0) if b > 0 else 0.0

if delta['instructions:u'] > 0.01:
    failures.append(f"instructions:u {delta['instructions:u']:+.2%}")
if delta['peak_cgroup_bytes'] > 0.05:
    failures.append(f"peak_cgroup {delta['peak_cgroup_bytes']:+.2%}")

summary = {
    'base': open(f'{out}/base').read().strip(),
    'cand': open(f'{out}/cand').read().strip(),
    'rounds': rounds,
    'modules': open(f'{out}/modules.txt').read().splitlines(),
    'sides': sides,
    'delta': delta,
    'verdict': 'pass' if not failures else 'fail',
    'failures': failures,
}
json.dump(summary, open(f'{out}/summary.json', 'w'), indent=1)

lines = [f"elab-ab base {summary['base'][:10]}  cand {summary['cand'][:10]}  {rounds} rounds, {sides['cand']['modules']} CompPoly modules"]
for side in ('base', 'cand'):
    x = sides[side]
    lines.append(
        f"{side}: instructions:u {x['instructions:u']/1e9:.2f} G  cpu {x['cpu']:.1f} s  wall {x['wall']:.1f} s  "
        f"peakCgroup {x['peak_cgroup_bytes']/2**20:.0f} MiB  RSS {x['rss_kib']/1024:.0f} MiB"
    )
lines.append(
    f"delta: instructions:u {delta['instructions:u']:+.2%}  cpu {delta['cpu']:+.2%}  wall {delta['wall']:+.2%}  "
    f"peakCgroup {delta['peak_cgroup_bytes']:+.2%}  rss_kib {delta['rss_kib']:+.2%}"
)
lines.append(f"verdict: {summary['verdict']}" + (f" ({'; '.join(failures)})" if failures else ''))
txt = '\n'.join(lines) + '\n'
open(f'{out}/summary.txt', 'w').write(txt)
print(txt, end='')
sys.exit(0 if not failures else 1)
PY
