#!/usr/bin/env python3
"""Score compatibility and performance of a paired guard run."""
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from performance import (LIMITS, compare, files, gate_override, lanes, measured, memory_trade, own, peak, peak_module, project_changes,
                         regression, stock_allowance, stock_costs)

out = Path(sys.argv[1])
before, after = files(out / 'reference'), files(out)
costs = stock_costs(here.parent.parent, *sys.argv[2:])
# A landing approved to skip the span and memory thresholds; compatibility is checked as always.
override = gate_override(here.parent.parent, *sys.argv[2:])
if override:
    print(f'gate override: {override}')
want = {}
for line in (here / 'guards.txt').read_text().splitlines():
    if line.strip() and not line.startswith('#'):
        project, module = line.split()
        want.setdefault(project, set()).add(module)

scores = {c.item: c for c in project_changes(out / 'reference', out, want.keys(), costs)}
# Failures of compatibility (and of comparability) and of speed or memory alone.
bad = slow = 0
for project, targets in want.items():
    # Each module's work and the peak memory depend on the lanes; sides built with different numbers do not compare.
    if (a := lanes(out / 'reference', project)) != (b := lanes(out, project)):
        print(f'{project}: the reference built with {a} lanes and the candidate with {b}: not comparable')
        bad += 1
    rows = after.get(project, {})
    reference = before.get(project, {})
    print(f'{project}: compatible {sum(own(row) for row in rows.values())}/{len(rows)} ({len(targets)} guards)')
    for module in sorted((targets | reference.keys()) - rows.keys()):
        print(f'  not built: {module}')
        bad += 1
    for module in sorted(targets - reference.keys()):
        print(f'  missing from reference: {module}')
        bad += 1
    for module, row in sorted(rows.items()):
        if not own(row):
            reason = 'on stand-ins' if row['onStandIns'] else (row.get('reason') or row.get('firstDifference') or row['status'])
            print(f'  {module}: {row["status"]}, {str(reason)[:200]}')
            bad += 1

    for metric in LIMITS:
        change = scores.get(f'{metric} {project}')
        if change is None:
            # A reference without the metric (measured before it was recorded) says nothing about the candidate; a
            # candidate without it, where the reference has it, fails as a regression would.
            if not measured(out / 'reference' / 'files' / project, metric):
                print(f'  warning: {project}: the reference has no closure {metric}; not compared')
            else:
                print(f'  {"(overridden) " if override else ""}{project}: the candidate has no comparable closure {metric}')
                slow += not override
        else:
            failed = regression(change)
            print(f'  {"regression " if failed else ""}{"(overridden) " if failed and override else ""}{change.report()}')
            failed = failed and not override
            if metric == 'memory':
                print(f'    peak while building {peak_module(out / "files" / project)} '
                      f'(reference: {peak_module(out / "reference" / "files" / project)})')
                for key, process in [('peakElaborator', 'elaborator'), ('peakKernelWorker', 'kernel worker')]:
                    old, new = (peak(side / 'files' / project, key) for side in (out / 'reference', out))
                    if old and new:
                        print(f'    {process} own peak: {old:,} → {new:,} ({100 * (new - old) / old:+.2f}%)')
                if trade := costs.get(memory_trade(project)):
                    print(f'    memory trade: peak up to {trade[0]:,} bytes accepted. {trade[1]}')
            slow += failed

    deltas = list(compare(before, after, {project}))
    instructions = sorted((c for c in deltas if c.metric == 'instructions'), key=lambda c: c.increase)
    increases = [c for c in reversed(instructions) if c.increase > 0][:3]
    decreases = [c for c in instructions if c.increase < 0][:3]
    for change in increases + decreases:
        print(f'    {change.report()}')
    for change in deltas:
        if amount := stock_allowance(change, costs):
            _, reason = costs[change.item]
            print(f'    stock cost {change.report()} (up to {amount:,} justified). {reason}')

# The Lean-test sample (guard-run.sh): a test that passes on the reference and not on the candidate fails the guard.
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


def core_modules(directory):
    path = directory / 'dependencies' / 'status.jsonl'
    rows = [json.loads(line) for line in path.read_text().splitlines()] if path.is_file() else []
    return {r['module']: r['status'] == 'built' and r.get('compatible', False) and not r['onStandIns'] for r in rows}


reference_core, candidate_core = core_modules(out / 'reference'), core_modules(out)
if not reference_core or not candidate_core:
    print(f'lean core: no build on {"the reference" if not reference_core else "the candidate"} (see dependencies.log)')
    bad += 1
else:
    broken = sorted(m for m, ok in reference_core.items() if ok and not candidate_core.get(m))
    print(f'lean core: {sum(candidate_core.values())}/{len(candidate_core)} modules compatible on own imports '
          f'({sum(reference_core.values())} on the reference)')
    for m in broken:
        print(f'  {m}: compatible on the reference, not here (see dependencies/status.jsonl)')
    bad += len(broken)
print('guards: pass' if not bad + slow else f'guards: FAIL ({bad + slow} issues), logs in {out}')
if slow and not bad:
    print("Don't rerun. If this change can't affect the measured builds, or your own same-VM A/B contradicts these "
          "numbers, send the numbers and your evidence to the orchestrator (Leap main, thread "
          "5599ed93-b4a1-48b8-8747-8840d73bf56a) for a Gate-Override. Otherwise fix the regression.")
sys.exit(bool(bad + slow))
