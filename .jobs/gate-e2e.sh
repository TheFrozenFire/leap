#!/usr/bin/env bash
# The unit gate and the deferred tier end to end, on the checkout remote-run runs in: both crates' unit tests passing,
# then deferred-tier.sh.
set -uo pipefail
(cd leap/lean-meta && lake build) > /dev/null 2>&1 || { echo "lean-meta: lake build failed"; exit 1; }
out=$(mktemp -d)
bash bench/gate/unit-tests.sh "$out" > "$out/gate.log" 2>&1
python3 - "$out/result.jsonl" <<'PY' || exit 1
import json, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
crates = [(r["crate"], r["exit"]) for r in rows if "binaries" in r]
failed = [t for r in rows for t in r.get("failedTests", [])]
print("unit:", crates, failed)
sys.exit(0 if len(crates) == 2 and all(e == 0 for _, e in crates) else 1)
PY
bash bench/leap-build/deferred-tier.sh 2>&1 | grep -v "^cp: " | tail -12
