#!/usr/bin/env python3
"""summary.py DIR: the census (run.sh's DIR/census.jsonl) at its peak sample (the most Pss over the process tree): per
role and mapping group, Pss and private and shared dirty bytes; per lane, its own and inherited anonymous memory; and
the startup phases' resident memory (DIR/build.log)."""
import json, re, sys
from collections import defaultdict
from pathlib import Path

d = Path(sys.argv[1])
rows = [json.loads(l) for l in (d / 'census.jsonl').read_text().splitlines()]
pss = lambda r: sum(c['Pss'] for p in r['processes'] for c in p['classes'].values())
peak = max(rows, key=pss)
G = 1 << 30


def group(cls):
    if cls.startswith('anon'):
        return cls
    for pattern, name in ((r'kernelbase', 'kernel image (mapped)'), (r'/\.cache/leap/projects/', 'dependency set snapshot (mapped)'),
                          (r'/native/.*\.so', 'native code (mapped)'), (r'leap-elab$', 'leap-elab binary'),
                          (r'\.o?leap$|/artifacts/', 'module artifacts (mapped)'), (r'\.olean', 'olean files (mapped)'), (r'lean-meta', 'meta-layer build (mapped)'),
                          (r'\.cache/leap/prepared', 'prepared interpreter code (mapped)'), (r'\.cache/leap/startup', 'startup cache (mapped)'),
                          (r'term-index', 'term index (mapped)'), (r'\.so', 'shared libraries'), (r'deps/', 'build deps (mapped)')):
        if re.search(pattern, cls):
            return name
    return 'other files: ' + cls.rsplit('/', 1)[-1]


print(f'peak at {peak["t"]} s of {rows[-1]["t"]} s: {pss(peak) / G:.2f} GiB Pss over {len(peak["processes"])} processes')
print((d / 'machine.txt').read_text().strip() if (d / 'machine.txt').exists() else '')
table = defaultdict(lambda: defaultdict(int))
for p in peak['processes']:
    for cls, v in p['classes'].items():
        for k, x in v.items():
            table[(p['role'], group(cls))][k] += x
print(f'\n{"role":<14} {"mapping group":<38} {"Pss":>8} {"PrivDirty":>10} {"ShDirty":>9} {"ShClean":>9}  (GiB)')
for (r, g), v in sorted(table.items(), key=lambda kv: -kv[1]['Pss']):
    if v['Pss'] >= 16 << 20:
        print(f'{r:<14} {g:<38} {v["Pss"] / G:8.2f} {v["Private_Dirty"] / G:10.2f} {v["Shared_Dirty"] / G:9.2f} {v["Shared_Clean"] / G:9.2f}')
lanes = [p for p in peak['processes'] if p['role'] == 'lane']
if lanes:
    print(f'\n{len(lanes)} lanes at the peak; per lane (GiB): own anonymous, inherited anonymous copied (private dirty), inherited still shared')
    for p in lanes:
        own = p['classes'].get('anon own', {}).get('Private_Dirty', 0)
        inh = p['classes'].get('anon inherited', {})
        print(f'  lane {p["pid"]}: own {own / G:.2f}, inherited copied {inh.get("Private_Dirty", 0) / G:.2f}, inherited shared {(inh.get("Shared_Dirty", 0) + inh.get("Shared_Clean", 0)) / G:.2f}')
log = (d / 'build.log').read_text() if (d / 'build.log').exists() else ''
print('\nstartup phases (the forking process):')
for m in re.finditer(r'^startup (.*?): ([\d.]+) G instructions, (\d+) MiB anonymous and (\d+) MiB file-backed resident$', log, re.M):
    print(f'  {m.group(1):<32} {m.group(2):>8} G instr  anon {int(m.group(3)) / 1024:6.2f} GiB  file {int(m.group(4)) / 1024:6.2f} GiB')

cow = d / 'cow.jsonl'
if cow.exists() and cow.stat().st_size:
    rows = [json.loads(l) for l in cow.read_text().splitlines()]
    print('\nthe zygote\'s resident anonymous pages in its lanes (GiB; shared, copied by the lane, dropped), over time:')
    for r in rows[::max(1, len(rows) // 8)] + [rows[-1]]:
        z = sum(r['zygote_resident'].values())
        tot = {k: sum(l['pages'].get(c, {}).get(k, 0) for l in r['lanes'] for c in l['pages']) for k in ('shared', 'copied', 'dropped')}
        n = len(r['lanes'])
        print(f"  t {r['t']:4} s: zygote {z / G:.2f}, {n} lanes: shared {tot['shared'] / G / n:.2f}, copied {tot['copied'] / G / n:.2f}, dropped {tot['dropped'] / G / n:.2f} per lane")

# The mapped files at the peak, file by file (hashes collapsed): bytes mapped (the largest mapping of it in one process),
# resident in some process, Pss over all, and how many processes map it.
files = defaultdict(lambda: {'size': 0, 'rss': 0, 'pss': 0, 'procs': 0})
for p in peak['processes']:
    for cls, v in p['classes'].items():
        if cls.startswith('/'):
            f = files[cls]
            f['size'] = max(f['size'], v.get('Size', 0)); f['rss'] = max(f['rss'], v['Rss']); f['pss'] += v['Pss']; f['procs'] += 1
print(f'\nmapped files at the peak (GiB): largest mapping, most resident in one process, Pss over all, processes')
for cls, f in sorted(files.items(), key=lambda kv: -kv[1]['pss'])[:25]:
    if f['pss'] >= 8 << 20:
        print(f"  {f['size'] / G:6.2f} {f['rss'] / G:6.2f} {f['pss'] / G:6.2f} {f['procs']:3}  {group(cls)}: {cls[-90:]}")
