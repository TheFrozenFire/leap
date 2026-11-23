#!/usr/bin/env python3
"""wall-report.py OUT BASELINE: wall.py's ground truth in OUT against the 8-core span. Per project and side, the median
wall time of the runs, and the span's prediction of it: the span (ours from the median run's trace.jsonl, stock's from
its per-module baseline BASELINE/P/baseline.jsonl on the project's import graph) over the side's measured rate
(instructions per CPU second). A prediction far from the wall time is a fault of the span's model to fix. Writes
OUT/report.txt and prints it."""
import json
import os
from pathlib import Path
import statistics
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import span

out, baseline = Path(sys.argv[1]), Path(sys.argv[2])
scratch = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
rows = [json.loads(line) for line in (out / 'wall.jsonl').read_text().splitlines()]
lines = [f'| project | side | wall (s, median of {{n}}) | {span.CORES}-core span (G) | rate (G/CPU s) | predicted (s) | '
         'predicted / wall |', '| --- | --- | ---: | ---: | ---: | ---: | ---: |']
for project in dict.fromkeys(r['project'] for r in rows):
    for side in ('ours', 'stock'):
        runs = sorted((r for r in rows if r['project'] == project and r['side'] == side and r['status'] == 0),
                      key=lambda r: r['wall'])
        if not runs:
            lines.append(f'| {project} | {side} | failed | | | | |')
            continue
        median = runs[len(runs) // 2]
        rate = statistics.median(r['instructions'] / r['cpu'] for r in runs)
        if side == 'ours':
            trace = span.read(out / f'ours-{project}-{median["run"]}/files/{project}/trace.jsonl')
        else:
            trace = span.stock_trace(baseline / project / 'baseline.jsonl', scratch / f'verif-elab/{project}-env/modules')
        s = span.span(trace)
        predicted = s / rate
        lines.append(f'| {project} | {side} | {median["wall"]:.0f} ({len(runs)}) | {s / 1e9:,.0f} | {rate / 1e9:.2f} | '
                     f'{predicted:.0f} | {predicted / median["wall"]:.2f} |')
lines[0] = lines[0].format(n=3)
report = '\n'.join(lines) + '\n'
(out / 'report.txt').write_text(report)
print(report, end='')
