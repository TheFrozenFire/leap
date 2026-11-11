#!/usr/bin/env python3
"""board.py OUT BASELINE...: the file-build board of `leap-elab build` runs, one column per project (OUT/P/status.jsonl,
stock's per-module baseline from baseline.sh in BASELINE/P/baseline.jsonl).

Rows: the modules that are ours (no stock stand-in in their import closure): built, of them those whose public
interface is compatible with stock's, equal to stock's exactly and equal only up to the renaming of hygienic names,
failed, and the modules measured on stand-ins; the failed modules by the kind of their first blocker (the parser, a command the elaborator does not build yet, the kernel
check, or code of the project itself that would have to run) and by stage; the measurement on stand-ins, every
module's failure by its command kind or reason, the ranking of what to build next; and the user instructions of
each stage over our equal modules against stock's for the same modules, with the geometric mean of stock's over
ours; and Lean's own tactics that ran interpreted in the meta layer (`coreTactics`): the modules that ran one, the
runs, their instructions and their share of all modules' elaboration instructions."""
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
order = [('modules', k) for k in ('all', 'built on own imports', 'of those, public interface compatible with stock',
                                  'built and equal to stock exactly', 'built and equal to stock up to hygienic names', 'failed',
                                  "blocked by an import stock's export could not stand in for", 'measured on stand-ins (not ours)')]
for r in order:
    rows[r]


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
    if s['reason'].startswith('(deterministic) timeout'):
        return 'heartbeat timeout'
    if 'compiler session' in s['reason']:
        return 'project code'
    return 'command elaboration'
def reason(s):
    """What a failure says to build next: its reason, or for a command the elaborator has no case for, its kind."""
    return s['reason'].removeprefix('command not supported: ').split('\n')[0][:100]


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
        if s['status'] == 'failed':
            count(('on stand-ins: failures of all modules by command kind or reason', reason(s)), p)
        if s['onStandIns']:
            count(('modules', 'measured on stand-ins (not ours)'), p)
            count(('on stand-ins', s['status']), p)
            continue
        if s['status'] == 'built':
            count(('modules', 'built on own imports'), p)
            count(('modules', 'of those, public interface compatible with stock'), p, int(s['compatible']))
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
            count(('modules', 'failed'), p)
            count(('first blockers', blocker(s)), p)
            count(('failures by stage', s['stage']), p)
        else:
            count(('modules', "blocked by an import stock's export could not stand in for"), p)
    if logs:
        count(('speed', 'geomean of stock over ours'), p, math.exp(sum(logs) / len(logs)))
    if core:
        count(('interpreted core tactics', 'instructions (G)'), p, core)
        count(('interpreted core tactics', 'share of elaboration (%)'), p, 100 * core / max(elaborate, 1))

SECTIONS = ('modules', 'first blockers', 'failures by stage', 'on stand-ins', 'on stand-ins: failures of all modules by command kind or reason',
            'instructions of the equivalent modules (G)', 'speed', 'interpreted core tactics')
unplaced = [s for s in dict.fromkeys(s for s, _ in order) if s not in SECTIONS]
if unplaced:
    sys.exit(f'board.py: sections with no place in SECTIONS: {unplaced}')
print('| | ' + ' | '.join(projects) + ' |')
print('| --- |' + ' ---: |' * len(projects))
for section in sorted(dict.fromkeys(s for s, _ in order), key=SECTIONS.index):
    print(f'| **{section}** |' + ' |' * len(projects))
    keys = [k for s, k in order if s == section]
    if section.startswith('on stand-ins: failures'):
        keys.sort(key=lambda k: -sum(rows[(section, k)].values()))
        keys = keys[:25]
    for k in keys:
        r = rows[(section, k)]
        fmt = (lambda v: f'{v / 1e9:.2f}') if section.startswith('instructions') or k.endswith('(G)') else (lambda v: f'{v:.1f}x' if section == 'speed' else f'{v:.1f}' if k.endswith('(%)') else str(v))
        print(f'| {k} | ' + ' | '.join(fmt(r[p]) for p in projects) + ' |')
