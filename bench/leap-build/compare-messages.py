#!/usr/bin/env python3
"""compare-messages.py STOCK LEAP OUT: each module of `leap build`'s builds in the workspace LEAP (the statuses of
.lake/leap/dependencies and .lake/leap/build, a module both have the second's) with its messages compared with stock's
build of it in the workspace STOCK, whose Lake trace files keep each module's log (`.lake/build/lib/lean/M.trace`, of
the workspace's or a package's build). Messages compare as Lake logs them: severity, line, column and text, in order;
leap's are the build's `M.messages`. OUT gets one row per module: {module, messagesCompatible,
firstMessageDifference}; a module stock has no trace of is not compatible."""
import json, re, sys
from pathlib import Path

stock, leap, out = map(Path, sys.argv[1:4])

def stock_log(module):
    rel = Path(*module.split('.')).with_suffix('.trace')
    for lib in [stock / '.lake/build/lib/lean', *sorted(stock.glob('.lake/packages/*/.lake/build/lib/lean'))]:
        if (lib / rel).is_file():
            log = json.loads((lib / rel).read_text()).get('log', [])
            msgs = []
            for e in log:
                if e['level'] not in ('info', 'warning', 'error'):
                    continue
                m = re.match(r'(?s)[^\n]*?\.lean:(\d+):(\d+): (.*)', e['message'])
                msgs.append((e['level'], int(m[1]), int(m[2]), m[3].strip()) if m else (e['level'], None, None, e['message'].strip()))
            return msgs
    return None

HEADER = re.compile(r'(\d+):(\d+)(?:-\d+:\d+)?: (info|warning|error)(?:\([^)]*\))?: ?(.*)')

def leap_log(path):
    msgs = []
    for line in (path.read_text() if path.is_file() else '').splitlines():
        m = HEADER.fullmatch(line)
        if m:
            msgs.append([m[3], int(m[1]), int(m[2]), m[4]])
        elif msgs:
            msgs[-1][3] += '\n' + line
        else:
            msgs.append(['info', None, None, line])
    return [(s, l, c, t.strip()) for s, l, c, t in msgs]

rows = {}
for build in ('dependencies', 'build'):
    status = leap / '.lake/leap' / build / 'status.jsonl'
    if status.is_file():
        for l in status.read_text().splitlines():
            r = json.loads(l)
            rows[r['module']] = (r, leap / '.lake/leap' / build / f'{r["module"]}.messages')

with open(out, 'w') as f:
    for module, (r, messages) in rows.items():
        if r['status'] != 'built':
            continue
        theirs, ours = stock_log(module), leap_log(messages)
        if theirs is None:
            diff = 'stock has no trace of the module'
        elif theirs == ours:
            diff = None
        else:
            i = next((i for i, (a, b) in enumerate(zip(theirs, ours)) if a != b), min(len(theirs), len(ours)))
            show = lambda m: None if m is None else f'{m[0]}: {m[1]}:{m[2]}: {m[3][:300]}'
            diff = {'index': i, 'stock': show(theirs[i] if i < len(theirs) else None), 'leap': show(ours[i] if i < len(ours) else None),
                    'counts': [len(theirs), len(ours)]}
        f.write(json.dumps({'module': module, 'messagesCompatible': diff is None, 'firstMessageDifference': diff}) + '\n')
