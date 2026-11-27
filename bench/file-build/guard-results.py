#!/usr/bin/env python3
"""guard-results.py OUT: score a guard run (guard-run.sh) of a checkout. Every project guard module and every module of
its import closure, and every Lean core guard module and its closure, must be compatible on own imports, and every
sampled Lean test that passes on the reference (the main the checkout merged) must pass here. Speed and memory are
validation's to judge."""
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from performance import files, own

out = Path(sys.argv[1])
after = files(out)
want = {}
for line in (here / 'guards.txt').read_text().splitlines():
    if line.strip() and not line.startswith('#'):
        project, module = line.split()
        want.setdefault(project, set()).add(module)

bad = 0
for project, targets in want.items():
    rows = after.get(project, {})
    print(f'{project}: compatible {sum(own(row) for row in rows.values())}/{len(rows)} ({len(targets)} guards)')
    for module in sorted(targets - rows.keys()):
        print(f'  not built: {module}')
        bad += 1
    for module, row in sorted(rows.items()):
        if not own(row):
            reason = 'on stand-ins' if row['onStandIns'] else (row.get('reason') or row.get('firstDifference') or row['status'])
            print(f'  {module}: {row["status"]}, {str(reason)[:200]}')
            bad += 1


def lean_tests(directory):
    path = directory / 'lean-tests' / 'ours-0.jsonl'
    rows = [json.loads(line) for line in path.read_text().splitlines()] if path.is_file() else []
    return {f"{r['dir']}/{r['name']}": r for r in rows}


reference_tests, candidate_tests = lean_tests(out / 'reference'), lean_tests(out)
if not reference_tests or not candidate_tests:
    print(f'lean tests: no results on {"the reference" if not reference_tests else "the candidate"} (see lean-tests.log)')
    bad += 1
else:
    broken = sorted(t for t, r in reference_tests.items() if r['pass'] and not candidate_tests.get(t, {}).get('pass'))
    print(f'lean tests: {sum(r["pass"] for r in candidate_tests.values())}/{len(candidate_tests)} pass '
          f'({sum(r["pass"] for r in reference_tests.values())} on the reference)')
    for t in broken:
        row = candidate_tests.get(t, {})
        print(f'  {t}: passes on the reference, fails here: {str(row.get("reason") or row.get("status") or "not built")[:200]}')
    bad += len(broken)

for name, d in (('lean core', 'dependencies'), ('lean', 'dependencies-lean'), ('mathlib', 'dependencies-mathlib')):
    # The Mathlib step runs when the guard set has Mathlib modules (guard-run.sh's modules.txt).
    if d == 'dependencies-mathlib' and not (out / d / 'modules.txt').is_file():
        continue
    path = out / d / 'status.jsonl'
    core = [json.loads(line) for line in path.read_text().splitlines()] if path.is_file() else []
    if not core:
        print(f'{name}: no build (see {d}.log)')
        bad += 1
        continue
    print(f'{name}: {sum(own(r) for r in core)}/{len(core)} modules compatible on own imports')
    for r in core:
        if not own(r):
            print(f'  {r["module"]}: {r["status"]}, {str(r.get("reason") or r.get("firstDifference") or "")[:200]}')
            bad += 1
print('guards: pass' if not bad else f'guards: FAIL ({bad} issues), logs in {out}')
sys.exit(bool(bad))
