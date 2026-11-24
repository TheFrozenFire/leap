#!/usr/bin/env python3
"""The verification scoreboard of verif.sh's output.

verif.py OUT BASELINE: reads OUT/{term,tac}/P/{elab,gate}.jsonl for each project P and the stock baseline, prints
one row per project and part and a total, and for tier 2 (corpus lines with "tier": 2) one row per project and
feature (a declaration counts in the row of each of its features). Every line of a part's corpus.jsonl counts. A
declaration passes when it elaborates and the gate accepts it; the rest fail elaboration, are rejected by the gate,
exceed the gate's per-declaration budget (timeouts), or have no elaboration result because the run died before them
(crashed). Instructions
are ours over every declaration and over the passing ones, stock's over the passing ones, and the geometric mean
of stock/ours over the passing ones. Lean core elaborators on the meta layer (`coreTactics`: the outermost runs of Lean's own
elaborators, tactics and commands, each with every instruction of its run, nested work included) are counted apart:
the declarations that ran one and their share of our instructions, and after the table the elaborators by
instructions."""
import json, math, os, sys

out, baseline = sys.argv[1], sys.argv[2]
stock = {'.'.join(map(str, j['name'])): j['instructions'] for j in map(json.loads, open(baseline))}


def row():
    return {'n': 0, 'pass': 0, 'elab': 0, 'gate': 0, 'timeout': 0, 'crashed': 0, 'ours': 0, 'ours_pass': 0, 'stock_pass': 0, 'log': 0.0, 'core': 0, 'core_ins': 0}


rows, parts, features = {}, {'term': row(), 'tac': row()}, {}
# Lean's own tactics run interpreted: kind -> [declarations, runs, instructions].
core_kinds = {}
for part in ('term', 'tac'):
    for p in sorted(os.listdir(f'{out}/{part}')):
        elab = {e['index']: e for e in map(json.loads, open(f'{out}/{part}/{p}/elab.jsonl'))}
        gate = {g['index']: g for g in map(json.loads, open(f'{out}/{part}/{p}/gate.jsonl'))}
        corpus = [json.loads(l) for l in open(f'{out}/{part}/{p}/corpus.jsonl')]
        for i, d in enumerate(corpus):
            e = elab.get(i)
            for k, (runs, ins) in ((e or {}).get('coreTactics') or {}).items():
                c = core_kinds.setdefault(k, [0, 0, 0])
                c[0] += 1
                c[1] += runs
                c[2] += ins
            rs = [rows.setdefault(p, row()), parts[part]]
            if d.get('tier') == 2:
                rs += [features.setdefault((p, f), row()) for f in d['features']]
            for r in rs:
                r['n'] += 1
                if e is None:
                    r['crashed'] += 1
                    continue
                g = gate.get(i)
                r['ours'] += e['instructions']
                core = e.get('coreTactics') or {}
                if core:
                    r['core'] += 1
                    r['core_ins'] += sum(v[1] for v in core.values())
                if e['ok'] and g and g['pass']:
                    st = stock[e['name'] if isinstance(e['name'], str) else '.'.join(map(str, e['name']))]
                    r['pass'] += 1
                    r['ours_pass'] += e['instructions']
                    r['stock_pass'] += st
                    r['log'] += math.log(st / max(e['instructions'], 1))
                elif not e['ok']:
                    r['elab'] += 1
                elif g and g['stage'] == 'timeout':
                    r['timeout'] += 1
                else:
                    r['gate'] += 1
total = row()
for r in rows.values():
    for k in total:
        total[k] += r[k]


def line(name, r):
    gm = math.exp(r['log'] / r['pass']) if r['pass'] else 0
    pct = 100 * r['pass'] / r['n'] if r['n'] else 0
    share = 100 * r['core_ins'] / r['ours'] if r['ours'] else 0
    print(f"| {name} | {r['pass']}/{r['n']} ({pct:.1f}%) | {r['elab']} | {r['gate']} | {r['timeout']} | {r['crashed']} | {r['ours'] / 1e9:.2f} G | {r['ours_pass'] / 1e9:.2f} G | {r['stock_pass'] / 1e9:.2f} G | {gm:.1f}x | {r['core']} ({share:.1f}%) |")


print('| | pass | elab fail | gate fail | gate timeout | crashed | ours (all) | ours (passing) | stock (passing) | geomean | Lean core elaborators on the meta layer, inclusive (decls, instructions) |')
print('| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |')
for p, r in rows.items():
    line(p, r)
    for (q, f), r in sorted(features.items()):
        if q == p:
            line(f'{p}: {f}', r)
for part, r in parts.items():
    line(f'{part} part', r)
line('total', total)
if core_kinds:
    print()
    print('| Lean core elaborator on the meta layer | declarations | runs | instructions (inclusive) |')
    print('| --- | ---: | ---: | ---: |')
    for k, (d, runs, ins) in sorted(core_kinds.items(), key=lambda x: -x[1][2]):
        print(f"| {k} | {d} | {runs} | {ins / 1e9:.2f} G |")
