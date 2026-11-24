#!/usr/bin/env python3
"""wall.py TREE OUT: the ground truth of the 8-core span (span.py): full builds of each project, ours (validate-part.sh's
files-P with TREE's build) and stock's (a cold `lake build` against the pinned project's built dependencies, as
stock-memory.sh does it), three each, alternating, on CPUs 0-7 of the machine. Each run's wall time, and its
user and kernel instructions and CPU time (perf stat over the build's processes; two hardware events, since the
build's own instruction counters use most of the processor's), go to OUT/wall.jsonl; of our runs' outputs,
OUT/ours-P-N/files/P keeps the trace, statuses and memory. Runs on a pool VM through remote-run, which has it to itself."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

RUNS = 3
CPUS = '0-7'
here = Path(__file__).resolve().parent
tree, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
scratch = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
projects = {'comppoly': scratch / 'projects/CompPoly', 'compstark': scratch / 'projects/CompStark',
            'aeneas': scratch / 'aeneas-lib/backends/lean'}


def measured(command, cwd, env, log):
    """Run COMMAND on CPUS under perf stat: its exit status, wall and CPU seconds, and instructions."""
    stat = log.with_suffix('.perf')
    start = time.monotonic()
    with open(log, 'w') as f:
        status = subprocess.run(['taskset', '-c', CPUS, 'perf', 'stat', '-x,', '-e', 'instructions:u,instructions:k,task-clock',
                                 '-o', str(stat), *command], cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT).returncode
    wall = time.monotonic() - start
    counts = {}
    for line in stat.read_text().splitlines():
        fields = line.split(',')
        if len(fields) > 2 and fields[0].replace('.', '').isdigit():
            counts[fields[2]] = float(fields[0])
    return dict(status=status, wall=wall, cpu=counts['task-clock'] / 1000, instructions=int(counts['instructions:u']),
                instructionsKernel=int(counts['instructions:k']))


def ours(p, n):
    d = out / f'ours-{p}-{n}'
    shutil.rmtree(d, ignore_errors=True)
    # The build's own lane rule: on the 8 CPUs it runs on, 8 lanes.
    result = measured(['bash', str(here / 'validate-part.sh'), str(tree), str(d), f'files-{p}'], tree, dict(os.environ), d.with_suffix('.log'))
    files = d / 'files' / p
    # validate-part.sh's file build exits 0 when the build fails, saying so in its log.
    if any(line.startswith('build failed: ') for line in (d / 'files' / f'{p}.log').read_text(errors='replace').splitlines()):
        result['status'] = 1
    for f in files.iterdir():
        if f.name not in ('trace.jsonl', 'status.jsonl', 'memory.json'):
            shutil.rmtree(f) if f.is_dir() and not f.is_symlink() else f.unlink()
    return result


def stock(p, n):
    project = projects[p]
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        subprocess.run(['rsync', '-a', '--exclude=/.git', '--exclude=/.lake', f'{project}/', f'{tmp}/'], check=True)
        os.mkdir(f'{tmp}/.lake')
        os.symlink(project / '.lake/packages', f'{tmp}/.lake/packages')
        env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_NUM_THREADS')}
        env.update(LAKE_ARTIFACT_CACHE='false', LAKE_RESTORE_ARTIFACTS='false', LAKE_NO_CACHE='true')
        return measured([str(Path.home() / '.elan/bin/lake'), '--old', '--no-cache', 'build'], tmp, env,
                        out / f'stock-{p}-{n}.log')


out.mkdir(parents=True, exist_ok=True)
with open(out / 'wall.jsonl', 'w') as rows:
    for p in projects:
        for n in range(RUNS):
            for side, run in (('ours', ours), ('stock', stock)):
                row = dict(project=p, side=side, run=n, **run(p, n))
                rows.write(json.dumps(row) + '\n')
                rows.flush()
                print(json.dumps(row), flush=True)
