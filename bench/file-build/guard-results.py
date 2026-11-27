#!/usr/bin/env python3
"""guard-results.py OUT: score a guard run (guard-run.sh) of a checkout. Every project guard module and every module of
its import closure, and every Lean core guard module and its closure, must be compatible on own imports, and every
sampled Lean test must pass here unless it fails on the main the checkout merged too. The unit tests (tests.status)
are land's to judge against main. Speed and memory are validation's to judge."""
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


# The sample is of tests the latest daily Lean-test run passed: one failing here fails the guard unless it fails on the
# main the checkout merged too (guard-run.sh runs the failing ones there).
candidate_tests, reference_tests = lean_tests(out), lean_tests(out / 'reference')
if not candidate_tests:
    print('lean tests: no results (see lean-tests.log)')
    bad += 1
else:
    failing = sorted(t for t, r in candidate_tests.items() if not r['pass'])
    print(f'lean tests: {len(candidate_tests) - len(failing)}/{len(candidate_tests)} pass')
    for t in failing:
        row, base = candidate_tests[t], reference_tests.get(t)
        if base is not None and not base['pass']:
            print(f'  {t}: fails on main too')
            continue
        print(f'  {t}: {"passes on main" if base else "no result on main (see reference-tests.log)"}, fails here: '
              f'{str(row.get("reason") or row.get("status"))[:200]}')
        bad += 1

path = out / 'dependencies' / 'status.jsonl'
core = [json.loads(line) for line in path.read_text().splitlines()] if path.is_file() else []
if not core:
    print('lean core: no build (see dependencies.log)')
    bad += 1
else:
    print(f'lean core: {sum(own(r) for r in core)}/{len(core)} modules compatible on own imports')
    for r in core:
        if not own(r):
            print(f'  {r["module"]}: {r["status"]}, {str(r.get("reason") or r.get("firstDifference") or "")[:200]}')
            bad += 1
print('guards: pass' if not bad else f'guards: FAIL ({bad} issues), logs in {out}')
sys.exit(bool(bad))
