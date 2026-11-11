# standin_causes.py OUT: why stock's export could not stand in for the board's failed modules (board.sh OUT), by the
# construct of the constant stock's export mentions that our build of an import does not make, weighted by the
# modules each such stand-in blocks (`blocked by` chains followed to their root). Measurement only.
import json, re, sys, collections

board = sys.argv[1]
projects = ['aeneas', 'comppoly', 'compstark']
status = {}
for p in projects:
    for s in map(json.loads, open(f'{board}/{p}/status.jsonl')):
        status[(p, s['module'])] = s

def root(p, m, seen=()):
    s = status.get((p, m))
    if s is None or s['status'] != 'blocked' or m in seen:
        return m
    return root(p, s['by'], seen + (m,))

blocked = collections.Counter()
for (p, m), s in status.items():
    if s['status'] == 'blocked':
        blocked[(p, root(p, m))] += 1

CATS = [
    (r'\._sparseCasesOn_\d+(?:\.|$)', 'sparse cases construction (_sparseCasesOn_N)'),
    (r'\.match_\d+\.(splitter|eq_\d+|_arg_pusher|congr_eq_\d+)$', 'matcher splitter or equation (realized)'),
    (r'\._sizeOf_(inst|\d+)$|\.sizeOf_spec$', 'sizeOf construction (_sizeOf_N, _sizeOf_inst, sizeOf_spec)'),
    (r'\.(mk\.)?injEq$|\.(mk\.)?inj$', 'injectivity theorem (inj, injEq)'),
    (r'\.match_\d+$', 'matcher (match_N)'),
    (r'\.(eq_\d+|eq_def|eq_unfold)$', 'equation lemma (eq_N, eq_def)'),
    (r'\._proof_\d+(_\d+)?$', 'abstracted nested proof (_proof_N)'),
    (r'\._simp_\d+(_\d+)?$', 'simp auxiliary lemma (_simp_N)'),
    (r'\.congr_simp$', 'congruence lemma (congr_simp)'),
    (r'\._unsafe_rec$', '_unsafe_rec'),
    (r'\.(below|brecOn|binductionOn|ibelow|recOn|casesOn|noConfusion\w*|ctorIdx)$', 'inductive construction (below, brecOn, noConfusion, …)'),
]

def category(x):
    for rx, c in CATS:
        if re.search(rx, x):
            return c
    return 'a declaration itself'

rows = collections.defaultdict(lambda: [0, 0, []])
for (p, m), s in status.items():
    r = s.get('standIn')
    if not isinstance(r, str):
        continue
    w = 1 + blocked[(p, m)]
    mo = re.search(r'unknown constant (\S+)', r)
    if mo:
        x = mo.group(1)
        cat = category(x)
        ex = f'{p}: {m} (blocks {blocked[(p, m)]}): stock {r.split(":")[0]} mentions {x}'
    else:
        cat = 'other: ' + r.split(': ', 1)[-1][:60]
        ex = f'{p}: {m} (blocks {blocked[(p, m)]}): {r[:140]}'
    rows[cat][0] += 1
    rows[cat][1] += w
    rows[cat][2].append((w, ex))

print('| construct | failed stand-ins | modules behind them |')
print('| --- | ---: | ---: |')
for cat, (n, w, _) in sorted(rows.items(), key=lambda kv: -kv[1][1]):
    print(f'| {cat} | {n} | {w} |')
print()
for cat, (n, w, exs) in sorted(rows.items(), key=lambda kv: -kv[1][1]):
    print(f'## {cat}')
    for w, ex in sorted(exs, reverse=True)[:6]:
        print(f'- {ex}')
