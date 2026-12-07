#!/usr/bin/env bash
# kernel-arena/ab.sh OUT [ROUNDS]: the speed A/B every kernel change lands with, run on one VM from the candidate's
# checkout as `REMOTE_VM=ID bench/remote/remote-run bench/kernel-arena/ab.sh OUT`. The base is main where the candidate
# last merged it (`git merge-base HEAD origin/main`), the candidate the checkout as synced. Both are built in the same
# directory `/var/tmp/kernel-ab/work` (outside /home/agent, so nothing of it is copied back) with the arena's PGO recipe
# (`-Ctarget-cpu=native`, Init prelude profile), trained single-threaded (`KERNEL_THREADS=1`) so PGO profiles are
# deterministic across base and candidate. Then:
# - ROUNDS (3 by default) rounds of the arena's Mathlib test (run.sh's export, KERNEL_THREADS=4), base then candidate in
#   each, under perf stat (instructions:u, instructions, task-clock, wall) and GNU time (peak RSS):
#   OUT/{base,cand}-R.{perf,time,log};
# - the Lean Kernel Arena's test archive with both binaries, every good/ test to be accepted and every bad/ test
#   rejected: OUT/{base,cand}-tests.tsv (expected, exit, verdict, seconds, test) and OUT/tests.sha256;
# - the candidate's unit tests (`cargo test --release`) and the regression oracle (tests/regress.py) on both binaries:
#   OUT/test.txt, OUT/{base,cand}-regress.log, OUT/regress.txt;
# - OUT/summary.json and OUT/summary.txt: per side the median instructions, the fastest wall time and the largest peak
#   RSS, the candidate's changes in each, the test counts, every test whose verdict differs between the sides, and the
#   verdict: pass when the candidate accepted Mathlib in every round, its unit tests passed, the regression oracle has no
#   new failures over base, no arena test is wrong, user instructions rose at most 0.8% (PGO build-to-build noise
#   measured at ±0.67% across A/As), the fastest wall time at most 4% (A/A spread +1.70%/+2.65%) and peak RSS at most 2%.
set -uo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
rounds=${2:-3}
tree=$(git rev-parse --show-toplevel)
cache=$HOME/.cache/kernel-arena
in=$cache/mathlib.ndjson
want=$(cut -d' ' -f1 "$tree/bench/kernel-arena/mathlib.ndjson.sha256")
digest() { [ -s "$in" ] && sha256sum "$in" | cut -d' ' -f1; }
[ "$(digest)" = "$want" ] || "$tree/bench/kernel-arena/export.sh" "$cache" > "$out/export.log" 2>&1
[ "$(digest)" = "$want" ] || { echo "ab: the Mathlib export's sha256 is not $want (see $out/export.log)" >&2; exit 1; }
sudo sysctl -q kernel.perf_event_paranoid=1

git -C "$tree" fetch -q origin
base=$(git -C "$tree" merge-base HEAD origin/main)
echo "$base" > "$out/base"
git -C "$tree" rev-parse HEAD > "$out/cand"
bin=/var/tmp/kernel-ab/bin
work=/var/tmp/kernel-ab/work
target=/var/tmp/kernel-ab/target
mkdir -p "$bin"

host=$(rustc -vV | sed -n 's/^host: //p')
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
[ -x "$profdata" ] || { echo "ab: llvm-profdata not found" >&2; exit 1; }

build_pgo() {
  local src=$1 dest=$2 log=$3
  (
    set -euo pipefail
    cd "$src"
    local pwork
    pwork=$(mktemp -d)
    trap 'rm -rf "$pwork"' EXIT
    local profile=$pwork/profile
    cargo clean --release --package leap-kernel --target-dir "$target"
    RUSTFLAGS="-Ctarget-cpu=native -Cprofile-generate=$profile" cargo build --release --locked --target-dir "$target/pgo-generate"
    gzip -dc pgo/init-prelude.ndjson.gz > "$pwork/init-prelude.ndjson"
    KERNEL_THREADS=1 "$target/pgo-generate/release/leap-kernel" < "$pwork/init-prelude.ndjson" >/dev/null
    "$profdata" merge -o "$pwork/merged.profdata" "$profile"
    RUSTFLAGS="-Ctarget-cpu=native -Cprofile-use=$pwork/merged.profdata" cargo build --release --locked --target-dir "$target"
    cp "$target/release/leap-kernel" "$dest"
  ) > "$log" 2>&1
}

b=/var/tmp/kernel-ab/base-$base
if [ ! -x "$b/leap-kernel" ]; then
  rm -rf "$work" "$b"
  mkdir -p "$work" "$b"
  git -C "$tree" archive "$base" kernel | tar -x -C "$work"
  build_pgo "$work/kernel" "$b/leap-kernel" "$out/build-base.log" || { echo "ab: the base does not build" >&2; exit 1; }
fi
cp "$b/leap-kernel" "$bin/base"

rm -rf "$work"
mkdir -p "$work/kernel"
rsync -a --exclude target "$tree/kernel/" "$work/kernel/"
build_pgo "$work/kernel" "$bin/cand" "$out/build-cand.log" || { echo "ab: the candidate does not build" >&2; exit 1; }
rm -rf "$work"

for r in $(seq 1 "$rounds"); do
  for side in base cand; do
    KERNEL_THREADS=4 perf stat -j -o "$out/$side-$r.perf" -e duration_time,task-clock,instructions:u,instructions -- \
      /usr/bin/time -f '%e %M' -o "$out/$side-$r.time" "$bin/$side" < "$in" > "$out/$side-$r.log" 2>&1
    echo "$?" > "$out/$side-$r.exit"
  done
done

tests=$cache/tests
curl -sSfL -o "$cache/tests.tar.gz.tmp" https://arena.lean-lang.org/lean-arena-tests.tar.gz
sha=$(sha256sum "$cache/tests.tar.gz.tmp" | cut -d' ' -f1)
if [ "$(cat "$tests/sha256" 2>/dev/null)" != "$sha" ]; then
  rm -rf "$tests"
  mkdir -p "$tests"
  tar -xzf "$cache/tests.tar.gz.tmp" -C "$tests"
  echo "$sha" > "$tests/sha256"
fi
rm -f "$cache/tests.tar.gz.tmp"
echo "$sha" > "$out/tests.sha256"
for side in base cand; do
  : > "$out/$side-tests.tsv"
  (cd "$tests" && find good bad -name '*.ndjson' | sort) | while read -r f; do
    start=$(date +%s.%N)
    KERNEL_THREADS=4 timeout 600 "$bin/$side" < "$tests/$f" > /dev/null 2>&1
    code=$?
    secs=$(echo "$(date +%s.%N) - $start" | bc)
    expect=${f%%/*}
    case $code in 0) got=good ;; 1) got=bad ;; 2) got=declined ;; 124) got=timeout ;; *) got=error ;; esac
    if [ "$got" = "$expect" ]; then v=correct; elif [ "$got" = declined ]; then v=declined; else v=wrong; fi
    printf '%s\t%s\t%s\t%.2f\t%s\n' "$expect" "$code" "$v" "$secs" "$f" >> "$out/$side-tests.tsv"
  done
done

(cd "$tree/kernel" && cargo test --release 2>&1 | grep -E 'test result|FAILED|panicked|^error' | sort | uniq -c) \
  > "$out/test.txt"
for side in base cand; do
  (cd "$tree/kernel" && CHECKER=$bin/$side CONLECHE=/home/agent/code/con-leche python3 tests/regress.py > "$out/$side-regress.log" 2>&1;
    echo "exit $?" >> "$out/$side-regress.log")
done
tail -4 "$out/cand-regress.log" > "$out/regress.txt"

python3 - "$out" "$rounds" <<'PY'
import json, re, statistics, sys
out, rounds = sys.argv[1], int(sys.argv[2])
def counters(side, r):
    c = {}
    for line in open(f'{out}/{side}-{r}.perf'):
        if line.startswith('{'):
            e = json.loads(line)
            if e.get('counter-value') not in (None, '<not counted>', '<not supported>'):
                c[e['event']] = float(e['counter-value'])
    wall, rss = open(f'{out}/{side}-{r}.time').read().split()[-2:]
    return {'instructions:u': c['instructions:u'], 'instructions': c['instructions'], 'cpu': c['task-clock'] / 1e3,
            'wall': float(wall), 'rss_kib': int(rss), 'exit': int(open(f'{out}/{side}-{r}.exit').read())}
def tests(side):
    rows = [l.rstrip('\n').split('\t') for l in open(f'{out}/{side}-tests.tsv')]
    return {r[4]: r for r in rows}
def regress_fails(side):
    text = open(f'{out}/{side}-regress.log').read()
    fails = sorted(m.group(1) for m in re.finditer(r'^FAIL (\S+):', text, re.M))
    done = bool(re.search(r'^\d+/\d+ as expected$', text, re.M))
    return done, fails
s = {}
for side in ('base', 'cand'):
    runs = [counters(side, r) for r in range(1, rounds + 1)]
    t = tests(side)
    verdicts = [r[2] for r in t.values()]
    s[side] = {'runs': runs, 'instructions:u': statistics.median(r['instructions:u'] for r in runs),
               'instructions': statistics.median(r['instructions'] for r in runs),
               'wall': min(r['wall'] for r in runs), 'rss_kib': max(r['rss_kib'] for r in runs),
               'accepted': all(r['exit'] == 0 for r in runs),
               'tests': {v: verdicts.count(v) for v in sorted(set(verdicts))}, 'test_seconds': sum(float(r[3]) for r in t.values())}
bt, ct = tests('base'), tests('cand')
changed = [f'{k}: {bt[k][2]} -> {ct[k][2]}' for k in sorted(ct) if k in bt and bt[k][2] != ct[k][2]]
slower = [f'{k}: {bt[k][3]} s -> {ct[k][3]} s' for k in sorted(ct)
          if k in bt and float(ct[k][3]) > 1 and float(ct[k][3]) > 2 * float(bt[k][3])]
delta = {k: s['cand'][k] / s['base'][k] - 1 for k in ('instructions:u', 'instructions', 'wall', 'rss_kib')}
test_txt = open(f'{out}/test.txt').read()
base_reg_ok, base_reg_fails = regress_fails('base')
cand_reg_ok, cand_reg_fails = regress_fails('cand')
new_reg_fails = sorted(set(cand_reg_fails) - set(base_reg_fails))
failures = []
if not s['cand']['accepted']: failures.append('the candidate did not accept Mathlib in every round')
if 'FAILED' in test_txt or 'panicked' in test_txt or 'error' in test_txt or 'test result' not in test_txt: failures.append('unit tests')
if not cand_reg_ok or new_reg_fails:
    failures.append('regression oracle' + (f" ({len(new_reg_fails)} new: {', '.join(new_reg_fails[:5])})" if new_reg_fails else ' (did not complete)'))
if s['cand']['tests'].get('wrong'): failures.append(f"{s['cand']['tests']['wrong']} wrong arena tests")
if delta['instructions:u'] > 0.008: failures.append(f"instructions:u {delta['instructions:u']:+.3%}")
if delta['wall'] > 0.04: failures.append(f"wall {delta['wall']:+.2%}")
if delta['rss_kib'] > 0.02: failures.append(f"peak RSS {delta['rss_kib']:+.2%}")
summary = {'base': open(f'{out}/base').read().strip(), 'cand': open(f'{out}/cand').read().strip(), 'rounds': rounds,
           'sides': s, 'delta': delta, 'verdict_changes': changed, 'much_slower_tests': slower,
           'regress': {'base_fails': base_reg_fails, 'cand_fails': cand_reg_fails, 'new_fails': new_reg_fails},
           'verdict': 'pass' if not failures else 'fail', 'failures': failures}
json.dump(summary, open(f'{out}/summary.json', 'w'), indent=1)
lines = [f"base {summary['base'][:10]}  cand {summary['cand'][:10]}  {rounds} rounds, arena Mathlib, 4 threads"]
for side in ('base', 'cand'):
    x = s[side]
    lines.append(f"{side}: instructions:u {x['instructions:u']/1e9:.1f} G  instructions {x['instructions']/1e9:.1f} G  "
                 f"wall {x['wall']:.1f} s  RSS {x['rss_kib']/2**20:.2f} GiB  arena tests {x['tests']} in {x['test_seconds']:.0f} s")
lines.append('delta: ' + '  '.join(f'{k} {v:+.2%}' for k, v in delta.items()))
if new_reg_fails:
    lines.append(f"new regress failures: {', '.join(new_reg_fails)}")
lines += [f'verdict change: {c}' for c in changed] + [f'much slower: {c}' for c in slower]
lines.append(f"verdict: {summary['verdict']}" + (f" ({'; '.join(failures)})" if failures else ''))
open(f'{out}/summary.txt', 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
PY
