#!/usr/bin/env bash
# bench/gate/unit-tests.sh OUT: the elaborator's and lean-rt's unit tests (`cargo test --release --lib --bins`, every
# binary run whatever another's tests did), into OUT/unit.log and OUT/result.jsonl: a line per test binary with its
# tests' outcomes, and whether it reached libtest's summary. A binary that exits without one (a test that calls
# process::exit, a crash) did not complete: the tests after the one it stopped in never ran, so verdict.py fails it.
set -uo pipefail
out=$(realpath -m "$1")
repo=$(pwd)
rm -rf "$out"
mkdir -p "$out"
for manifest in elab/Cargo.toml elab/lean-rt/Cargo.toml; do
  (cd "$repo" && cargo test --release --no-fail-fast --manifest-path "$manifest" --lib --bins) >> "$out/unit.log" 2>&1
done
python3 - "$out/unit.log" > "$out/result.jsonl" <<'PY'
# cargo's output: `Running unittests SRC (PATH)` starts a binary; libtest prints `test NAME ... ok|FAILED|ignored` per
# test and `test result: ...` when the binary ends normally; cargo says `process didn't exit successfully` otherwise.
import json, re, sys
binaries, current = [], None
for line in open(sys.argv[1], errors='replace'):
    line = line.rstrip('\n')
    if m := re.match(r'\s*Running (?:unittests )?(\S+)', line):
        current = {'binary': m.group(1), 'passed': 0, 'failedTests': [], 'completed': False, 'detail': ''}
        binaries.append(current)
    elif current is None:
        continue
    elif m := re.fullmatch(r'test (\S+)(?: - should panic)? \.\.\. (ok|FAILED)', line):
        if m.group(2) == 'ok':
            current['passed'] += 1
        else:
            current['failedTests'].append(m.group(1))
    elif line.startswith('test result: '):
        current['completed'] = True
    elif "process didn't exit successfully" in line and not current['completed']:
        current['detail'] = line.strip()
for b in binaries:
    print(json.dumps(b))
PY
