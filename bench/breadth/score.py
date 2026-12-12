#!/usr/bin/env python3
"""score.py OUT PROJECT...: the breadth screen's rows (screen.sh), into OUT/screen.json and OUT/screen.md: per project the
walls in run order (A B B A), each arm's mean user instructions and cycles, the modules each build rebuilt, and the
verdict against the pairs' spread (faster when B's slower build beats A's faster one, slower in the reverse,
inconclusive otherwise; invalid when a build failed or the builds rebuilt different module counts); and the count of
projects faster. Stock's once-per-pin time (breadth/stock/PROJECT-PIN.json in the shared data) for context."""
import json, statistics, sys
from pathlib import Path

out, projects = Path(sys.argv[1]), sys.argv[2:]
stock_dir = Path.home() / 'code/leap-scratch/breadth/stock'
ORDER = [('a', 1), ('b', 1), ('b', 2), ('a', 2)]


def row(p):
    builds = {}
    for arm, n in ORDER:
        d = out / f'{arm}-{p}'
        w = json.loads((d / f'window-{n}.json').read_text()) if (d / f'window-{n}.json').exists() else None
        built = int((d / f'built-{n}').read_text().strip() or 0) if (d / f'built-{n}').exists() else 0
        builds[(arm, n)] = {'wall': w and w['wallSeconds'], 'exit': w and w['exit'], 'built': built,
                            'instructions': w and w['counters'].get('instructions:u', {}).get('count'),
                            'cycles': w and w['counters'].get('cycles:u', {}).get('count')}
    walls = {arm: [builds[(arm, n)]['wall'] for n in (1, 2)] for arm in 'ab'}
    valid = all(b['exit'] == 0 and b['wall'] for b in builds.values()) and len({b['built'] for b in builds.values()}) == 1
    if not valid:
        verdict = 'invalid'
    elif max(walls['b']) < min(walls['a']):
        verdict = 'faster'
    elif max(walls['a']) < min(walls['b']):
        verdict = 'slower'
    else:
        verdict = 'inconclusive'
    mean = lambda arm, k: statistics.mean(builds[(arm, n)][k] for n in (1, 2)) if all(builds[(arm, n)][k] for n in (1, 2)) else None
    inputs = (out / f'a-{p}' / 'inputs.txt')
    pin = next((l.split()[1] for l in inputs.read_text().splitlines() if l.startswith('Mathlib ')), 'none') if inputs.exists() else 'none'
    stock = stock_dir / f'{p}-{pin[:12]}.json'
    return {'project': p, 'order': ['A1', 'B1', 'B2', 'A2'], 'walls': [builds[k]['wall'] for k in ORDER],
            'built': builds[('a', 1)]['built'], 'verdict': verdict,
            'instructions': {arm: mean(arm, 'instructions') for arm in 'ab'}, 'cycles': {arm: mean(arm, 'cycles') for arm in 'ab'},
            'stock': json.loads(stock.read_text())['wall'] if stock.exists() else None}


rows = [row(p) for p in projects]
result = {'arms': (out / 'arms.txt').read_text().strip(), 'rows': rows, 'faster': sum(r['verdict'] == 'faster' for r in rows)}
(out / 'screen.json').write_text(json.dumps(result, indent=1) + '\n')
f = lambda x, d=0: '–' if x is None else f'{x:.{d}f}'
g = lambda x: '–' if x is None else f'{x / 1e9:.0f} G'
lines = [f'# Breadth screen: {result["arms"]}', '', f'{result["faster"]} of {len(rows)} projects faster.', '',
         '| project | modules | walls A1 B1 B2 A2 (s) | instructions A / B | cycles A / B | stock (context) | verdict |',
         '| --- | ---: | --- | --- | --- | ---: | --- |']
for r in rows:
    lines.append(f'| {r["project"]} | {r["built"]} | {" ".join(f(w, 1) for w in r["walls"])} | {g(r["instructions"]["a"])} / {g(r["instructions"]["b"])} '
                 f'| {g(r["cycles"]["a"])} / {g(r["cycles"]["b"])} | {f(r["stock"], 1)} | {r["verdict"]} |')
(out / 'screen.md').write_text('\n'.join(lines) + '\n')
print('\n'.join(lines))
