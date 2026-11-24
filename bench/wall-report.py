#!/usr/bin/env python3
"""wall-report.py OUT BASELINE: wall.py's ground truth in OUT against the 8-core span. For each run, the span's
prediction of its wall time is the span (ours from the run's own trace.jsonl, stock's from its per-module baseline
BASELINE/P/baseline.jsonl on the project's import graph) over the run's measured rate (instructions per CPU second).
Per project and side: the median wall time, the median prediction, and the range of the runs' prediction over wall
time. A ratio far from 1 is a fault of the span's model to fix. Writes OUT/report.txt and prints it."""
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
lines = [f'| project | side | runs | wall (s, median) | {span.CORES}-core span (G, median) | predicted (s, median) | '
         'predicted / wall |', '| --- | --- | ---: | ---: | ---: | ---: | ---: |']
for project in dict.fromkeys(r['project'] for r in rows):
    stock_span = span.span(span.stock_trace(baseline / project / 'baseline.jsonl',
                                            scratch / f'verif-elab/{project}-env/modules'))
    for side in ('ours', 'stock'):
        runs = [r for r in rows if r['project'] == project and r['side'] == side and r['status'] == 0]
        if not runs:
            lines.append(f'| {project} | {side} | 0 | | | | |')
            continue
        spans, predicted, ratios = [], [], []
        for r in runs:
            s = stock_span if side == 'stock' else \
                span.span(span.read(out / f'ours-{project}-{r["run"]}/files/{project}/trace.jsonl'))
            p = s / (r['instructions'] / r['cpu'])
            spans.append(s)
            predicted.append(p)
            ratios.append(p / r['wall'])
        lines.append(f'| {project} | {side} | {len(runs)} | {statistics.median(r["wall"] for r in runs):.0f} | '
                     f'{statistics.median(spans) / 1e9:,.0f} | {statistics.median(predicted):.0f} | '
                     f'{min(ratios):.2f}–{max(ratios):.2f} |')
report = '\n'.join(lines) + '\n'
(out / 'report.txt').write_text(report)
print(report, end='')
