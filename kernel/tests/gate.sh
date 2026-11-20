#!/usr/bin/env bash
# Kernel change gate: tests, regress, and Init/Mathlib instruction deltas against origin/main.
# A perf run that exits nonzero fails the gate: its counts measure no complete check.
# Usage: gate.sh WORKTREE_KERNEL_DIR OUTPUT_DIR
set -uo pipefail
K=$1
O=$2
B=$O/base-worktree
T=/home/agent/bench/arena/_build/tests
CAP=(nice -n 10 systemd-run --user --scope -q --slice=kp.slice -p MemoryMax=12G -p MemorySwapMax=0)
mkdir -p "$O"
cd "$K" && "${CAP[@]}" cargo test --release 2>&1 | grep -E "test result|FAILED|panicked|^error" | sort | uniq -c > "$O/test.txt"
"${CAP[@]}" cargo build --release > /dev/null 2>&1 && cp target/release/leap-kernel "$O/new"
CONLECHE=/home/agent/kp-wt/pf-SEM3/kernel/verification/aeneas/lean/.lake/packages/con-leche nice -n 10 python3 tests/regress.py 2>&1 | tail -3 > "$O/regress.txt" || echo "REGRESS FAILED (exit $?)" >> "$O/regress.txt"
cd /home/agent/code/leap && git fetch -q origin && git worktree add -q --detach "$B" origin/main
cd "$B/kernel" && "${CAP[@]}" cargo build --release > /dev/null 2>&1 && cp target/release/leap-kernel "$O/base"
cd /home/agent/code/leap && git worktree remove --force "$B"
failed=0
for input in init mathlib; do
  for bin in base new; do
    threads=4; [ "$input" = init ] && threads=1  # Init single-threaded: deterministic counts
    KERNEL_THREADS=$threads "${CAP[@]}" perf stat -x, -e instructions:u -o "$O/perf-$input-$bin.csv" "$O/$bin" < "$T/$input.ndjson" > /dev/null 2> "$O/perf-$input-$bin.err"
    status=$?
    if [ "$status" -ne 0 ]; then
      echo "PERF RUN FAILED: $input $bin exit $status: $(tail -1 "$O/perf-$input-$bin.err")" >> "$O/perf.txt"
      failed=1
    fi
    echo "$input $bin $(grep instructions "$O/perf-$input-$bin.csv" | cut -d, -f1)" >> "$O/perf.txt"
  done
done
python3 - "$O/perf.txt" >> "$O/perf.txt" <<'EOF'
import sys
d={}
for l in open(sys.argv[1]):
    p=l.split()
    if len(p)==3: d[(p[0],p[1])]=int(p[2])
for i in ['init','mathlib']:
    b,n=d[(i,'base')],d[(i,'new')]; print(f'{i} delta {(n-b)/b*100:+.3f}%')
EOF
if [ "$failed" -ne 0 ]; then
  echo "FAILED" >> "$O/perf.txt"
  exit 1
fi
echo done >> "$O/perf.txt"
