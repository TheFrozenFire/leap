#!/usr/bin/env python3
"""Score compatibility and performance of a paired guard run."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from performance import compare, files, measurement, own, regression, stock_costs

out = Path(sys.argv[1])
before, after = files(out / 'reference'), files(out)
costs = stock_costs(here.parent.parent, *sys.argv[2:])
want = {}
for line in (here / 'guards.txt').read_text().splitlines():
    if line.strip() and not line.startswith('#'):
        project, module = line.split()
        want.setdefault(project, set()).add(module)

bad = 0
for project, targets in want.items():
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
        elif module in reference and own(reference[module]):
            for metric in ('instructions', 'memory'):
                if measurement(row, metric) is None or measurement(reference[module], metric) is None:
                    print(f'  {module}: missing {metric} measurement')
                    bad += 1

changes = [c for c in compare(before, after, want.keys()) if regression(c)]
for metric in ('instructions', 'memory'):
    ranked = sorted((c for c in changes if c.metric == metric), key=lambda c: -c.increase)
    failures = []
    for change in ranked:
        bound, reason = costs.get(change.item, (0, ''))
        if change.increase <= bound:
            print(f'  stock cost {change.report()}. {reason}')
        else:
            failures.append(change)
    for change in failures[:10]:
        print(f'  regression {change.report()}')
    if len(failures) > 10:
        print(f'  and {len(failures) - 10} more {metric} regressions')
    bad += len(failures)
print('guards: pass' if not bad else f'guards: FAIL ({bad} issues), logs in {out}')
sys.exit(bool(bad))
