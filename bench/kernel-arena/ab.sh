#!/usr/bin/env bash
# kernel-arena/ab.sh OUT [ROUNDS]: the speed A/B every kernel change lands with, run on one VM from the candidate's
# checkout as `REMOTE_VM=ID bench/remote/remote-run bench/kernel-arena/ab.sh OUT`. The base is main where the candidate
# last merged it (`git merge-base HEAD origin/main`), the candidate the checkout as synced. Both are built as the arena
# builds leap-kernel (kernel/build.sh: PGO, native CPU), the base in /var/tmp/kernel-ab/SHA, outside /home/agent, so
# that nothing of it is copied back. Then:
# - ROUNDS (3 by default) rounds of the arena's Mathlib test (run.sh's export, KERNEL_THREADS=4), base then candidate in
#   each, under perf stat (instructions:u, instructions, task-clock, wall) and GNU time (peak RSS):
#   OUT/{base,cand}-R.{perf,time,log};
# - the Lean Kernel Arena's test archive with both binaries, every good/ test to be accepted and every bad/ test
#   rejected: OUT/{base,cand}-tests.tsv (expected, exit, verdict, seconds, test) and OUT/tests.sha256;
# - the candidate's unit tests (`cargo test --release`) and regression oracle (tests/regress.py): OUT/test.txt,
#   OUT/regress.txt;
# - OUT/summary.json and OUT/summary.txt: per side the median instructions, the fastest wall time and the largest peak
#   RSS, the candidate's changes in each, the test counts, every test whose verdict differs between the sides, and the
#   verdict: pass when the candidate accepted Mathlib in every round, its unit tests and oracle passed, no arena test is
#   wrong, user instructions rose at most 0.1%, the fastest wall time at most 2% and peak RSS at most 2%.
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
mkdir -p "$bin"
b=/var/tmp/kernel-ab/$base
if [ ! -x "$b/kernel/target/release/leap-kernel" ]; then
  rm -rf "$b"
  mkdir -p "$b"
  git -C "$tree" archive "$base" kernel | tar -x -C "$b"
  (cd "$b/kernel" && ./build.sh) > "$out/build-base.log" 2>&1 || { echo "ab: the base does not build" >&2; exit 1; }
fi
cp "$b/kernel/target/release/leap-kernel" "$bin/base"
(cd "$tree/kernel" && ./build.sh) > "$out/build-cand.log" 2>&1 || { echo "ab: the candidate does not build" >&2; exit 1; }
cp "$tree/kernel/target/release/leap-kernel" "$bin/cand"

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
(cd "$tree/kernel" && CHECKER=$bin/cand CONLECHE=/home/agent/code/con-leche python3 tests/regress.py > "$out/regress.log" 2>&1;
  echo "exit $?" >> "$out/regress.log")
tail -4 "$out/regress.log" > "$out/regress.txt"

python3 - "$out" "$rounds" <<'PY'
import json, statistics, sys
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
regress = open(f'{out}/regress.txt').read()
failures = []
if not s['cand']['accepted']: failures.append('the candidate did not accept Mathlib in every round')
if 'FAILED' in test_txt or 'panicked' in test_txt or 'error' in test_txt or 'test result' not in test_txt: failures.append('unit tests')
if 'exit 0' not in regress: failures.append('regression oracle')
if s['cand']['tests'].get('wrong'): failures.append(f"{s['cand']['tests']['wrong']} wrong arena tests")
if delta['instructions:u'] > 0.001: failures.append(f"instructions:u {delta['instructions:u']:+.3%}")
if delta['wall'] > 0.02: failures.append(f"wall {delta['wall']:+.2%}")
if delta['rss_kib'] > 0.02: failures.append(f"peak RSS {delta['rss_kib']:+.2%}")
summary = {'base': open(f'{out}/base').read().strip(), 'cand': open(f'{out}/cand').read().strip(), 'rounds': rounds,
           'sides': s, 'delta': delta, 'verdict_changes': changed, 'much_slower_tests': slower,
           'verdict': 'pass' if not failures else 'fail', 'failures': failures}
json.dump(summary, open(f'{out}/summary.json', 'w'), indent=1)
lines = [f"base {summary['base'][:10]}  cand {summary['cand'][:10]}  {rounds} rounds, arena Mathlib, 4 threads"]
for side in ('base', 'cand'):
    x = s[side]
    lines.append(f"{side}: instructions:u {x['instructions:u']/1e9:.1f} G  instructions {x['instructions']/1e9:.1f} G  "
                 f"wall {x['wall']:.1f} s  RSS {x['rss_kib']/2**20:.2f} GiB  arena tests {x['tests']} in {x['test_seconds']:.0f} s")
lines.append('delta: ' + '  '.join(f'{k} {v:+.2%}' for k, v in delta.items()))
lines += [f'verdict change: {c}' for c in changed] + [f'much slower: {c}' for c in slower]
lines.append(f"verdict: {summary['verdict']}" + (f" ({'; '.join(failures)})" if failures else ''))
open(f'{out}/summary.txt', 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
PY
