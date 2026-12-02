#!/usr/bin/env python3
"""board.py OUT: the board of run.py's builds into OUT (OUT/ours-*.jsonl, with stock's results and the selection from
~/code/leap-scratch/lean-tests/inputs): OUT/board.md, the pass set OUT/passes.txt (`lean-tests PILE/FILE` per test
we pass) and, against the run of the closest earlier revision beside OUT that has passes.txt (OUT/revision,
OUT/previous), OUT/newly-failing.txt: its passes this run lacks, among the files both runs ran.

The board: per directory the files run, those stock passes (the baseline: only they count), ours among them, and ours
when end positions are ignored; our failures grouped by the command kind they stopped at (or `output differs`, with
the first line that differs) and by first error message, names and numbers left out, outside the expected deviations
(deviations.tsv: file and reason); the skipped files by reason and the directories not run; and our instructions
against stock's for the files both pass."""
import json, re, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path

from run import checkpoint_rows, shard_targets, test_file, test_rel
import lean_version  # noqa: E402 (run puts bench/ on the path)

out = Path(sys.argv[1]).resolve()
repo = Path(__file__).resolve().parent.parent.parent


def rows(p):
    return [json.loads(l) for l in p.read_text().splitlines()] if p.exists() else []


def publish(name, text):
    path = out / name
    tmp = path.with_name(path.name + '.tmp')
    tmp.write_text(text)
    tmp.replace(path)


def normal(text):
    text = str(text or '').strip().splitlines()[0] if str(text or '').strip() else ''
    return re.sub(r'\s+', ' ', re.sub(r'`[^`]*`|«[^»]*»|_private\S*|\S*[.]\S+|\d+', '…', text)).strip()[:90]


def first_difference(got, want):
    g, w = got.splitlines(), (want or '').splitlines()
    for i in range(max(len(g), len(w))):
        a, b = (g[i] if i < len(g) else None), (w[i] if i < len(w) else None)
        if a != b:
            if a is None:
                return f'missing: {normal(b)}'
            if b is None:
                return f'extra: {normal(a)}'
            return f'differs: {normal(b)}'
    return 'exit status'


scratch = Path.home() / 'code/leap-scratch'
generation = out / 'generation'
prep = out / 'inputs' if generation.is_file() else scratch / 'lean-tests/inputs'
shards = []
if generation.is_file():
    for k in range(2):
        count = len(shard_targets(prep, k, 2))
        path = out / f'ours-{k}.jsonl'
        if not (out / 'finished').is_file():
            results = checkpoint_rows(out / f'checkpoints-{k}', count)
            publish(path.name, ''.join(json.dumps(results[i]) + '\n' for i in sorted(results)))
        shards.append((len(rows(path)), count))
items = [json.loads(l) for l in (prep / 'items.jsonl').read_text().splitlines()]
stock = {(r['dir'], r['name']): r for r in map(json.loads, (prep / 'stock.jsonl').read_text().splitlines())}
def build_rows(run):
    return [r for f in sorted(run.glob('ours-*.jsonl')) for r in rows(f)]


def compared(rows):
    return {f'lean-tests {test_rel(r["dir"], r["name"])}' for r in rows if r['status'] != 'resource exhausted'}


ours = build_rows(out)
lines = [f'# Lean {lean_version.VERSION} test suite through leap', '']
complete = all(n == count for n, count in shards)
if shards:
    for k, (n, count) in enumerate(shards):
        state = 'complete' if n == count else 'incomplete' if n else 'missing'
        lines.append(f'Shard {k}: {n} / {count} ({state})')
    lines.append('')
lines += ['| directory | files | skipped | run | stock passes | ours pass | ours, ignoring end positions |', '| --- | ---: | ---: | ---: | ---: | ---: | ---: |']
for d in sorted({i['dir'] for i in items}):
    n = sum(i['dir'] == d for i in items)
    sk = sum(i['dir'] == d and bool(i['skipped']) for i in items)
    st = [r for k, r in stock.items() if k[0] == d]
    o = [r for r in ours if r['dir'] == d]
    lines.append(f'| {d} | {n} | {sk} | {len(st)} | {sum(r["pass"] for r in st)} | {sum(r["pass"] for r in o)} / {len(o)} | '
                 f'{sum(r["passIgnoringEndPos"] for r in o)} / {len(o)} |')
deviations = dict(l.split('\t', 1) for l in (Path(__file__).parent / 'deviations.tsv').read_text().splitlines())
fails = [r for r in ours if not r['pass'] and test_rel(r["dir"], r["name"]) not in deviations]
by_kind, by_msg, example = Counter(), Counter(), {}
for r in fails:
    want = Path(f'{test_file(r["dir"], r["name"])}.out.expected')
    want = want.read_text() if want.exists() else ''
    if r['status'] == 'failed':
        kind = f'{r["stage"]}: {r["kind"]}'
        msg = normal(r['reason'])
    elif r['status'] in ('not built', 'timed out', 'no header', 'resource exhausted'):
        kind, msg = r['status'], r['reason'] or ''
    else:
        kind, msg = 'output differs', first_difference(r['output'], want)
    by_kind[kind] += 1
    by_msg[(kind, msg)] += 1
    example.setdefault((kind, msg), test_rel(r["dir"], r["name"]))
lines += ['', f'## Our failures ({len(fails)}), by where they stopped', '', '| stage: command kind | files |', '| --- | ---: |']
lines += [f'| {k} | {n} |' for k, n in by_kind.most_common(25)]
lines += ['', '## By first error message', '', '| stage: command kind | message | files | e.g. |', '| --- | --- | ---: | --- |']
lines += [f'| {k} | {m.replace("|", "∣")} | {n} | {example[(k, m)]} |' for (k, m), n in by_msg.most_common(40)]
passing = {test_rel(r["dir"], r["name"]) for r in ours if r['pass']}
lines += ['', '## Expected deviations', '', '| file | reason | ours pass |', '| --- | --- | --- |']
lines += [f'| {f} | {why} | {"yes" if f in passing else "no"} |' for f, why in sorted(deviations.items())]
skips = Counter(i['skipped'] for i in items if i['skipped'])
lines += ['', '## Skipped', '', '| reason | files |', '| --- | ---: |'] + [f'| {w} | {n} |' for w, n in skips.most_common()]
dirs = json.loads((prep / 'skipped-dirs.json').read_text())
lines += ['', 'Directories not run: ' + '; '.join(f'{d} ({w})' for d, w in sorted(dirs.items()))]
both = [r for r in ours if r['pass'] and r.get('instructions') and stock.get((r['dir'], r['name']), {}).get('instructions')]
if both:
    a, b = sum(r['instructions'] for r in both), sum(stock[(r['dir'], r['name'])]['instructions'] for r in both)
    lines += ['', f'Instructions for the {len(both)} files both pass: ours {a / 1e9:.1f} G, stock {b / 1e9:.1f} G ({a / b:.2f}×; ours '
              'counts the module build, stock the whole `lean` process).']
passes = sorted(f'lean-tests {test_rel(r["dir"], r["name"])}' for r in ours if r['pass'])
publish('passes.txt', ''.join(p + '\n' for p in passes))
rev = (out / 'revision').read_text().strip() if (out / 'revision').exists() else None


def git(*a):
    return subprocess.run(['git', '-C', str(repo), *a], capture_output=True, text=True)


if rev and complete:
    runs = []
    for p in out.parent.iterdir():
        if p != out and (p / 'passes.txt').exists() and (p / 'revision').exists():
            if (p / 'generation').is_file():
                if not (p / 'finished').is_file():
                    continue
            elif any(not f.is_file() or not f.stat().st_size for f in
                     (p / 'ours-0.jsonl', p / 'ours-1.jsonl')):
                continue
            r = (p / 'revision').read_text().strip()
            if git('merge-base', '--is-ancestor', r, rev).returncode == 0:
                runs.append((int(git('rev-list', '--count', r).stdout), p))
    if runs:
        prev = max(runs)[1]
        ran = compared(ours) & compared(build_rows(prev))
        before = set((prev / 'passes.txt').read_text().splitlines()) & ran
        after = set(passes) & ran
        lost = sorted(before - after)
        publish('previous', prev.name + '\n')
        publish('newly-failing.txt', ''.join(x + '\n' for x in lost))
        lines += ['', f'Against {prev.name}: {len(lost)} newly failing, {len(after - before)} newly passing.']
publish('board.md', '\n'.join(lines) + '\n')
print('\n'.join(lines))

if '--require-complete' in sys.argv[2:] and not complete:
    sys.exit('Lean test suite has incomplete shards')
