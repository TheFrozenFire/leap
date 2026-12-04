#!/usr/bin/env python3
"""report.py OUT: the nightly's heartbeat report (ideas/heartbeats.md's G2 and G3), a report rather than a gate, from the
nightly OUT's project shards (OUT/mathlib-NAME, whose cold leap build ran under LEAP_PROFILE_BUILD: build/heartbeats.tsv,
leap-rows.py's) against stock's rows of the same project (stock-rows.sh's, cached under
~/code/leap-scratch/hb-stock/NAME/KEY, KEY the stock side's inputs: key()). Run in the nightly's tree, after its shards.

Writes OUT/heartbeats/NAME.tsv per project, the joined rows (module, k, leap's line, stock's line, leap's and stock's
heartbeats and ends), OUT/heartbeats/report.md, and OUT/heartbeats/pending.txt: the projects whose stock rows for their
KEY are not made yet (NAME WORKSPACE TARGETS KEY), which the nightly starts stock-rows.sh for. The report lists, per
project: the rows where leap counts more than stock and both ended `ok`, by excess; the one-sided timeouts; the rows one
side has and the other lacks, per module; and the modules whose commands' lines differ between the sides (a parse
divergence, not joined). G3: the rows whose heartbeats differ between the duper shard (the default lanes) and the
heartbeat-lanes shard (the same build in one lane)."""
import hashlib
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

out = Path(sys.argv[1])
S = Path.home() / 'code/leap-scratch'
STOCK = S / 'hb-stock'
here = Path(__file__).resolve().parent
TIMEOUTS = ('timeout', 'tc-timeout')


def projects():
    """The nightly's project shards: NAME, workspace (relative to the shared data) and its targets file."""
    rows = [('compstark', 'projects/CompStark'), ('aeneas', 'aeneas-lib/backends/lean'), ('clean', 'projects/Clean')]
    rows += [tuple(l.split()[:2]) for l in Path('bench/gate/nightly-lake.txt').read_text().splitlines() if l.strip()]
    return [(name, ws, Path(f'bench/gate/nightly-{name}.txt')) for name, ws in rows]


def key(ws, targets):
    """The stock rows' inputs: the workspace's commit, manifest and toolchain, the targets, the options and the script."""
    w = S / ws
    head = subprocess.run(['git', '-C', str(w), 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    options = subprocess.run([sys.executable, '-B', str(here / 'options.py'), str(w)], capture_output=True, text=True,
                             check=True).stdout
    h = hashlib.sha256()
    for part in (head, (w / 'lake-manifest.json').read_bytes(), (w / 'lean-toolchain').read_bytes(), targets.read_bytes(),
                 options, (here / 'stock-heartbeats.lean').read_bytes(), (here / 'stock-rows.sh').read_bytes()):
        h.update(part if isinstance(part, bytes) else part.encode())
        h.update(b'\0')
    return h.hexdigest()[:16]


def leap_rows(path):
    rows = {}
    for line in path.read_text().splitlines():
        module, k, ln, beats, end = line.split('\t')
        rows[(module, int(k))] = (int(ln), int(beats), end)
    return rows


def stock_rows(path):
    rows = {}
    for line in path.read_text().splitlines():
        module, k, ln, kind, beats, end = line.split('\t')
        rows[(module, int(k))] = (int(ln), int(beats), end, kind)
    return rows


report = ['# Heartbeats: leap against stock, per command', '',
          'A report, not a gate (ideas/heartbeats.md, G2 and G3). Rows are keyed by module and command index; both sides '
          'count raw heartbeats.', '']
pending = []
(out / 'heartbeats').mkdir(exist_ok=True)
for name, ws, targets in projects():
    leap_file = out / f'mathlib-{name}' / 'build' / 'heartbeats.tsv'
    report += [f'## {name}', '']
    if not leap_file.is_file():
        report += ['No leap rows (the shard did not build, or ran without LEAP_PROFILE_BUILD).', '']
        continue
    k = key(ws, targets)
    stock_file = STOCK / name / k / 'rows.tsv'
    if not stock_file.is_file():
        pending.append(f'{name} {ws} {targets} {k}')
        report += [f'Stock rows for key {k} are being made; the next nightly reports this project.', '']
        continue
    leap, stock = leap_rows(leap_file), stock_rows(stock_file)
    modules = {m for m, _ in stock}
    leap = {key_: v for key_, v in leap.items() if key_[0] in modules}
    diverged = sorted({m for (m, i) in leap.keys() & stock.keys() if leap[(m, i)][0] != stock[(m, i)][0]})
    joined = sorted(k_ for k_ in leap.keys() & stock.keys() if k_[0] not in diverged)
    with open(out / 'heartbeats' / f'{name}.tsv', 'w') as f:
        f.write('module\tk\tleap_line\tstock_line\tkind\tleap\tstock\tleap_end\tstock_end\n')
        for m, i in joined:
            a, b = leap[(m, i)], stock[(m, i)]
            f.write(f'{m}\t{i}\t{a[0]}\t{b[0]}\t{b[3]}\t{a[1]}\t{b[1]}\t{a[2]}\t{b[2]}\n')
    over = sorted(((leap[k_][1] - stock[k_][1], k_) for k_ in joined
                   if leap[k_][2] == 'ok' and stock[k_][2] == 'ok' and leap[k_][1] > stock[k_][1]), reverse=True)
    one_sided = [k_ for k_ in joined if (leap[k_][2] in TIMEOUTS) != (stock[k_][2] in TIMEOUTS)]
    leap_only = Counter(m for m, _ in leap.keys() - stock.keys() if m not in diverged)
    stock_only = Counter(m for m, _ in stock.keys() - leap.keys() if m not in diverged)
    report += [f'{len(joined)} commands joined in {len({m for m, _ in joined})} modules; leap above stock in {len(over)} '
               f'(both ok); {len(one_sided)} one-sided timeouts; {len(diverged)} modules with a parse divergence; '
               f'{sum(leap_only.values())} rows leap only, {sum(stock_only.values())} stock only.', '']
    if over:
        report += ['| module | k | line | kind | leap | stock | excess |', '|---|---|---|---|---|---|---|']
        report += [f'| {m} | {i} | {leap[(m, i)][0]} | {stock[(m, i)][3]} | {leap[(m, i)][1]} | {stock[(m, i)][1]} | {e} |'
                   for e, (m, i) in over[:50]]
        if len(over) > 50:
            report.append(f'| … {len(over) - 50} more in heartbeats/{name}.tsv | | | | | | |')
        report.append('')
    if one_sided:
        report += ['One-sided timeouts:', ''] + [f'- {m} k={i} line {leap[(m, i)][0]}: leap {leap[(m, i)][2]} '
                                                f'({leap[(m, i)][1]}), stock {stock[(m, i)][2]} ({stock[(m, i)][1]})'
                                                for m, i in one_sided] + ['']
    if diverged:
        report += ['Parse divergences (not joined): ' + ', '.join(diverged), '']
    if leap_only or stock_only:
        report += ['Unmatched rows per module: ' + ', '.join(
            f'{m} (leap {leap_only[m]}, stock {stock_only[m]})' for m in sorted(set(leap_only) | set(stock_only))), '']

# G3: the same project's rows in the default lanes and in one lane.
report += ['## G3: one lane against the default lanes (duper)', '']
a, b = out / 'mathlib-duper/build/heartbeats.tsv', out / 'heartbeat-lanes/build/heartbeats.tsv'
if a.is_file() and b.is_file():
    x, y = leap_rows(a), leap_rows(b)
    differ = sorted(k_ for k_ in x.keys() & y.keys() if x[k_][1] != y[k_][1])
    report += [f'{len(x.keys() & y.keys())} commands in both; {len(differ)} with different heartbeats; '
               f'{len(x.keys() ^ y.keys())} in one run only.', '']
    report += [f'- {m} k={i}: {x[(m, i)][1]} (default lanes), {y[(m, i)][1]} (one lane)' for m, i in differ[:50]]
else:
    report.append('A run is missing.')
report.append('')
(out / 'heartbeats' / 'report.md').write_text('\n'.join(report))
(out / 'heartbeats' / 'pending.txt').write_text(''.join(p + '\n' for p in pending))
print('\n'.join(report[:3]))
