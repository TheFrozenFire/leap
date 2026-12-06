#!/usr/bin/env python3
"""leap-prune.py list|prune: the complete artifact toolchain sets (deps/leap/DIR in the shared data's working copy) that
nothing reads any more, one DIR per line; with `prune`, also their removal, run under shared-write, which publishes the
generation without them, so that the pool's VMs, whose copy mirrors a generation, drop them at their next sync.
A set is kept when it is
- the set of a head of main in the last KEEP_MAIN (origin/main's first-parent history, from its head at the window's
  start; workers' checkouts are based on one of them),
- the toolchain a published dependency set was built over (deps/P/toolchain: a published set, or a lane run's set,
  whose leapmeta-revision names its DIR),
- the set of a remote-run job that has not ended (jobs/ID/sha, resolved in the job's own repository), or
- published in the last KEEP_NEW (a landing's candidate set, which its guard reads after the publish)."""
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
SCRATCH = Path.home() / 'code/leap-scratch'
SETS = SCRATCH / 'deps/leap'
JOBS = SCRATCH / 'remote/jobs'
KEEP_MAIN = '3 days'
KEEP_NEW = 24 * 3600
ENDED = {'done', 'failed', 'cancelled'}
# The inputs of a set's name (leapmeta-key.py dir): LeapMeta's sources, the artifact format and the set layout.
NAME_INPUTS = ['elab/lean-meta/LeapMeta.lean', 'elab/lean-meta/LeapMeta', 'elab/src/artifact.rs', 'bench/remote/cadical.sh']
NAME = re.compile(r'[0-9a-f]{64}')


def git(*a):
    return subprocess.run(['git', '-C', str(REPO), *a], capture_output=True, text=True, check=True).stdout.split()


def set_name(script, rev):
    r = subprocess.run([sys.executable, '-B', str(script), 'dir', rev], capture_output=True, text=True)
    name = r.stdout.strip()
    return name if r.returncode == 0 and NAME.fullmatch(name) else None


def main_sets():
    base = git('rev-list', '-1', '--first-parent', f'--before={KEEP_MAIN}', 'origin/main')
    revs = git('rev-list', '--first-parent', f'--since={KEEP_MAIN}', 'origin/main', '--', *NAME_INPUTS)
    names = {set_name(HERE / 'leapmeta-key.py', r) for r in base + revs + git('rev-parse', 'origin/main')}
    if None in names:
        sys.exit('leap-prune.py: a main head\'s set name could not be computed')
    return names


def toolchain_sets():
    names = set()
    for f in (SCRATCH / 'deps').glob('*/toolchain'):
        t = Path(f.read_text().strip())
        if t.parent == SETS:
            names.add(t.name)
        elif (t / 'leapmeta-revision').is_file():
            name = set_name(HERE / 'leapmeta-key.py', (t / 'leapmeta-revision').read_text().strip())
            if name is None:
                sys.exit(f'leap-prune.py: the set {t} that deps/{f.parent.name} was built over has no name')
            names.add(name)
    return names


def job_sets():
    names = set()
    for j in JOBS.iterdir():
        state = j / 'state'
        if not (j / 'sha').is_file() or (state.is_file() and state.read_text().strip() in ENDED):
            continue
        script = j / 'remote/leapmeta-key.py'
        name = set_name(script if script.is_file() else HERE / 'leapmeta-key.py', (j / 'sha').read_text().strip())
        if name is None:
            sys.exit(f'leap-prune.py: the set of job {j.name} could not be computed')
        names.add(name)
    return names


def unread():
    keep = main_sets() | toolchain_sets() | job_sets()
    now = time.time()
    return sorted(d.name for d in SETS.iterdir()
                  if d.is_dir() and NAME.fullmatch(d.name) and d.name not in keep and now - d.stat().st_mtime > KEEP_NEW)


match sys.argv[1:]:
    case ['list']:
        print('\n'.join(unread()))
    case ['prune']:
        for name in unread():
            shutil.rmtree(SETS / name)
            print(f'deps/leap/{name}: removed')
    case _:
        sys.exit('usage: leap-prune.py list|prune')
