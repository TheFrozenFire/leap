#!/usr/bin/env python3
"""Compare the source tactic nodes recorded by stock and native InfoTrees."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SCRATCH = Path.home() / 'code/leap-scratch'
LEAN = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean'
PROJECTS = {'comppoly': SCRATCH / 'projects/CompPoly',
            'compstark': SCRATCH / 'projects/CompStark',
            'aeneas': SCRATCH / 'aeneas-lib/backends/lean'}


def read_rows(path):
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def steps(rows):
    """Retain the outer source tactic for duplicate macro ranges, in completion order."""
    result = {}
    for row in rows:
        kind = row['kind']
        if kind == 'null' or 'tacticSeq' in kind or kind.endswith('byTactic'):
            continue
        result[row['start'], row['end']] = row
    return result


def normalized(row):
    # Metavariable identities are private to each elaborator. Preserve repeated identities across both states.
    names = {}
    def rename(match):
        return names.setdefault(match[0], f'?goal{len(names)}')
    text = row['before'] + '\0' + row['after']
    text = re.sub(r'\?(?:m[._]?\d+|_uniq\.\d+|_leap_info_mvar(?:\.\d+)+)', rename, text)
    return re.sub(r'\s+', ' ', text).strip()


def compare(stock, native):
    stock, native = steps(stock), steps(native)
    rows = []
    for key in sorted(stock.keys() | native.keys(), key=lambda k: (k[1], -k[0])):
        a, b = stock.get(key), native.get(key)
        state = ('recording gap' if a is None or b is None else
                 'different' if normalized(a) != normalized(b) else 'equal')
        rows.append({'status': state, 'stock': a, 'native': b})
    # Missing nodes can be macro instrumentation differences; never call them a goal divergence.
    first = next((r for r in rows if r['status'] == 'different'), None)
    return rows, first


def render_step(row):
    step = row['stock'] or row['native']
    lines = [f"L{step['line']} {step['tactic'].strip()} [{row['status']}]"]
    for side in ('stock', 'native'):
        node = row[side]
        lines.append(f'{side} after:\n' + (node['after'] if node else '(no recorded node)'))
    return '\n'.join(lines)


def detail(row):
    step = row['stock'] or row['native']
    lines = [f"First goal divergence: L{step['line']} {step['tactic'].strip()}"]
    for side in ('stock', 'native'):
        node = row[side]
        lines.extend([f'{side} before:\n{node["before"]}', f'{side} after:\n{node["after"]}'])
        if node.get('error'):
            lines.append(f'{side} error: {node["error"]}')
    return '\n\n'.join(lines)


def run(args):
    project = PROJECTS[args.project]
    source = project / (args.module.replace('.', '/') + '.lean')
    if not source.is_file():
        raise RuntimeError(f'no pinned module source: {source}')
    binary = args.bin.resolve()
    if not binary.is_file():
        raise RuntimeError(f'build the elaborator first: cargo build --release --manifest-path {ROOT}/elab/Cargo.toml')
    # The selected binary and its Lean image must come from the same checkout.
    image = binary.parent.parent.parent / 'lean-meta/.lake/build/lib/lean'
    if not (image / 'LeapMeta.olean').is_file():
        raise RuntimeError(f'build the matching Lean image first: cd {image.parents[4]}; lake build')
    out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix='diverge-', dir=SCRATCH))
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise RuntimeError(f'output directory must be empty: {out}')
    envdir = SCRATCH / f'verif-elab/{args.project}-env'
    env = os.environ.copy()
    env['LEAN_PATH'] = (envdir / 'lean-path.txt').read_text().strip()
    env['LEAP_LEAN_PATH'] = env['LEAN_PATH'] + ':' + str(image)
    with (out / 'stock.log').open('w') as log:
        subprocess.run([str(LEAN), '--run', str(HERE / 'TacticDump.lean'), args.module,
                        str(source), args.selector, str(out)], cwd=project, env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    command = json.loads((out / 'command.json').read_text())
    native = out / 'native'
    with (out / 'native.log').open('w') as log:
        result = subprocess.run([str(binary), 'tactic-dump', str(project), str(envdir / 'modules'),
                                 str(envdir / 'meta'), str(SCRATCH / f'parse/stock/{args.project}/export.jsonl'),
                                 str(native), args.module, str(command['start']), str(command['end'])],
                                cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f'native probe exited {result.returncode}; see {out}/native.log')
    if not (native / 'tactics.jsonl').is_file():
        raise RuntimeError(f'binary does not support tactic-dump; see {out}/native.log')
    status = read_rows(native / 'status.jsonl')
    stock = read_rows(out / 'stock.jsonl')
    ours = read_rows(native / 'tactics.jsonl')
    rows, first = compare(stock, ours)
    complete = bool(status and status[-1]['status'] == 'probed')
    gaps = sum(r['status'] == 'recording gap' for r in rows)
    if first:
        summary = detail(first)
    elif not rows:
        summary = 'No tactic states recorded in the selected command.'
    elif not complete:
        summary = 'No goal divergence in the recorded steps; native elaboration stopped before completing the declaration.'
    elif gaps:
        summary = 'No goal divergence in aligned steps; recording gaps prevent a complete comparison.'
    else:
        summary = 'All recorded tactic states agree.'
    report = {'project': args.project, 'module': args.module, 'command': command,
              'nativeStatus': status, 'complete': complete, 'recordingGaps': gaps,
              'firstDifference': first, 'steps': rows}
    (out / 'report.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
    messages = []
    for label, path in [('stock', out / 'stock.messages'), ('native', native / f'{args.module}.messages')]:
        if path.is_file() and path.read_text().strip():
            messages.append(f'{label} messages and traces:\n{path.read_text()}')
    text = summary + '\n\n' + '\n\n'.join(render_step(r) for r in rows)
    if status and not complete:
        text += '\n\nNative stopped:\n' + json.dumps(status[-1], ensure_ascii=False)
    if messages:
        text += '\n\n' + '\n\n'.join(messages)
    (out / 'report.txt').write_text(text + '\n')
    # Retain the diagnostic artifacts; the content-addressed shared snapshot has its own retention policy.
    shutil.rmtree(native / 'deps', ignore_errors=True)
    print(summary)
    if status and not complete:
        print('Native stopped:', status[-1].get('reason', status[-1]['status']))
    print(f'{len(rows)} source steps; {gaps} recording gaps. Report: {out}/report.txt')
    return 1 if first or not complete or gaps or not rows else 0


def main():
    parser = argparse.ArgumentParser(description='Find the first printed tactic-goal divergence on identical stock imports. Runs through diverge.sh in leap.slice.')
    parser.add_argument('project', choices=PROJECTS)
    parser.add_argument('module')
    parser.add_argument('selector', help='declaration name (full or suffix), or source line')
    parser.add_argument('--bin', type=Path, default=ROOT / 'elab/target/release/leap-elab', help='instrumented leap-elab binary, with its matching checkout Lean image')
    parser.add_argument('--out', type=Path, help='empty output directory (default: scratch/diverge-*)')
    args = parser.parse_args()
    try:
        return run(args)
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f'diverge: {error}', file=sys.stderr)
        if args.out:
            print(f'Logs: {args.out.resolve()}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
