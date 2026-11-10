#!/usr/bin/env python3
"""board.py OUT BASELINE...: the file-build board of `leap-elab build` runs, one column per project (OUT/P/status.jsonl,
stock's per-module baseline from baseline.sh in BASELINE/P/baseline.jsonl).

Rows: modules built, of them equal to stock's exactly and equal only up to the renaming of hygienic names, modules that failed first (by the kind of their first blocker:
the parser, a command the elaborator does not build yet, the kernel check, or code of the project itself that would
have to run; by stage; and by the command kind or reason that stopped them: the list of what to build next), modules
blocked by an import that was not built, and the
user instructions of each stage over the built modules against stock's for the same modules, with the geometric mean
of stock's over ours, and Lean's own tactics that ran interpreted in the meta layer (`coreTactics`): the modules
that ran one, the runs, their instructions and their share of all modules' elaboration instructions."""
import collections, json, math, os, sys

out, baselines = sys.argv[1], sys.argv[2:]
projects = sorted(p for p in os.listdir(out) if os.path.exists(f'{out}/{p}/status.jsonl'))
stock = {}
for b in baselines:
    for p in os.listdir(b):
        f = f'{b}/{p}/baseline.jsonl'
        if os.path.exists(f):
            stock[p] = {r['module']: r for r in map(json.loads, open(f))}

rows = collections.defaultdict(collections.Counter)
order = []


def count(row, p, k=1):
    if row not in rows:
        order.append(row)
    rows[row][p] += k


STAGES = ('load', 'parse', 'elaborate', 'check', 'write')


def blocker(s):
    """The kind of a failed module's first blocker."""
    if s['stage'] == 'parse':
        return 'parse'
    if s['stage'] == 'check':
        return 'kernel check'
    if 'project IR' in s['reason']:
        return 'project code'
    return 'command elaboration'
for p in projects:
    logs = []
    elaborate, core = 0, 0
    for s in map(json.loads, open(f'{out}/{p}/status.jsonl')):
        count(('modules', 'all'), p)
        elaborate += s['instructions']['elaborate']
        ct = s.get('coreTactics') or {}
        if ct:
            count(('interpreted core tactics', 'modules'), p)
            count(('interpreted core tactics', 'runs'), p, sum(v[0] for v in ct.values()))
            core += sum(v[1] for v in ct.values())
        if s['status'] == 'built':
            count(('modules', 'built'), p)
            if s['equivalent']:
                count(('modules', 'built and equal to stock exactly' if s['renamed'] == 0 else 'built and equal to stock up to hygienic names'), p)
                ours = sum(s['instructions'][k] for k in STAGES)
                for k in STAGES:
                    count(('instructions of the equivalent modules (G)', k), p, s['instructions'][k])
                st = stock.get(p, {}).get(s['module'])
                if st and st['ok']:
                    count(('instructions of the equivalent modules (G)', 'stock'), p, st['instructions'])
                    logs.append(math.log(st['instructions'] / max(ours, 1)))
        elif s['status'] == 'failed':
            count(('modules', 'failed first'), p)
            count(('first blockers', blocker(s)), p)
            count(('first failures by stage', s['stage']), p)
            # The reason says what to build next; for a command the elaborator has no case for, its kind does.
            count(('first failures by command kind or reason', s['reason'].removeprefix('command not supported: ').split('\n')[0][:100]), p)
        else:
            count(('modules', 'blocked by an import that was not built'), p)
    if logs:
        count(('speed', 'geomean of stock over ours'), p, math.exp(sum(logs) / len(logs)))
    if core:
        count(('interpreted core tactics', 'instructions (G)'), p, core)
        count(('interpreted core tactics', 'share of elaboration (%)'), p, 100 * core / max(elaborate, 1))

print('| | ' + ' | '.join(projects) + ' |')
print('| --- |' + ' ---: |' * len(projects))
for section in dict.fromkeys(s for s, _ in order):
    print(f'| **{section}** |' + ' |' * len(projects))
    keys = [k for s, k in order if s == section]
    if section.startswith('first failures by command'):
        keys.sort(key=lambda k: -sum(rows[(section, k)].values()))
        keys = keys[:25]
    for k in keys:
        r = rows[(section, k)]
        fmt = (lambda v: f'{v / 1e9:.2f}') if section.startswith('instructions') or k.endswith('(G)') else (lambda v: f'{v:.1f}x' if section == 'speed' else f'{v:.1f}' if k.endswith('(%)') else str(v))
        print(f'| {k} | ' + ' | '.join(fmt(r[p]) for p in projects) + ' |')
