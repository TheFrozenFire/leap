#!/usr/bin/env python3
"""wall-report.py OUT BASELINE: wall.py's ground truth in OUT against three models of the 8-core span:
- instructions: the span of user instructions, leap's speed number, over the run's user instructions per CPU second;
- instructions with kernel: the span of user and kernel instructions over their rate (ours: each unit's kernel CPU
  time at the run's kernel instructions per kernel second; stock's: each module's kernel instructions);
- CPU time: the span of user and kernel CPU time, which is the wall time it predicts (cycles at the processor's clock).
Ours come from each run's own trace.jsonl, stock's from its per-module baseline BASELINE/P/baseline.jsonl (with kernel
instructions and CPU time) on the project's import graph. Per project, side and model: the median wall time, the
median span and prediction, the range of the runs' prediction over wall time (a ratio far from 1 is a fault of the
model), and the span's spread across the runs (max - min over the median; stock's spans come from one baseline).
Writes OUT/report.txt and prints it."""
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


def records(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()]


def ours(run, trace, model):
    """(span, predicted wall seconds) of our run with its trace's records under `model`."""
    if model == 'instructions':
        s = span.span(span.trace(trace))
        return s, s * run['cpu'] / run['instructions']
    if model == 'instructions with kernel':
        per_kernel_ns = run['instructionsKernel'] / max(1, sum(r.get('cpuKernel', 0) for r in trace))
        s = span.span(span.trace(trace, lambda r: r['instructions'] + round(r['cpuKernel'] * per_kernel_ns)
                                 if 'cpuKernel' in r else None))
        return s, s * run['cpu'] / (run['instructions'] + run['instructionsKernel'])
    s = span.span(span.trace(trace, span.CPU_TIME))
    return s, s / 1e9


def stock(run, project, model):
    """(span, predicted wall seconds) of stock's run under `model`."""
    graph = scratch / f'verif-elab/{project}-env/modules'
    base = baseline / project / 'baseline.jsonl'
    if model == 'instructions':
        s = span.span(span.stock_trace(base, graph))
        return s, s * run['cpu'] / run['instructions']
    if model == 'instructions with kernel':
        s = span.span(span.stock_trace(base, graph, lambda r: r['instructions'] + r['instructionsKernel']))
        return s, s * run['cpu'] / (run['instructions'] + run['instructionsKernel'])
    s = span.span(span.stock_trace(base, graph, lambda r: r['cpu']))
    return s, s / 1e9


MODELS = ('instructions', 'instructions with kernel', 'CPU time')
lines = [f'| project | side | model | runs | wall (s) | {span.CORES}-core span | predicted (s) | predicted / wall | '
         'span spread |', '| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |']
for project in dict.fromkeys(r['project'] for r in rows):
    for side in ('ours', 'stock'):
        runs = [r for r in rows if r['project'] == project and r['side'] == side and r['status'] == 0]
        if not runs:
            lines.append(f'| {project} | {side} | | 0 | | | | | |')
            continue
        traces = {r['run']: records(out / f'ours-{project}-{r["run"]}/files/{project}/trace.jsonl')
                  for r in runs} if side == 'ours' else {}
        for model in MODELS:
            results = [ours(r, traces[r['run']], model) if side == 'ours' else stock(r, project, model) for r in runs]
            spans = [s for s, _ in results]
            ratios = [p / r['wall'] for (_, p), r in zip(results, runs)]
            unit = 's' if model == 'CPU time' else 'G'
            spread = (max(spans) - min(spans)) / statistics.median(spans)
            lines.append(f'| {project} | {side} | {model} | {len(runs)} | {statistics.median(r["wall"] for r in runs):.0f} | '
                         f'{statistics.median(spans) / 1e9:,.0f} {unit} | {statistics.median(p for _, p in results):.0f} | '
                         f'{min(ratios):.2f}–{max(ratios):.2f} | {100 * spread:.1f}% |')
report = '\n'.join(lines) + '\n'
(out / 'report.txt').write_text(report)
print(report, end='')
