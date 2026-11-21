#!/usr/bin/env bash
# host-disk.sh: the host's disk guard (watch-main.sh runs it every ten minutes). Below 350 GB free on /home, removes
# the pool's rebuildable data on the host, least recently used first, until 400 GB are free: entries of the
# verification environment cache (env-cache) and of the file-build cache (build-cache), guards.sh's outputs, lane and bisection worktrees left in /tmp, files of leap-elab's cache (~/.cache/leap; its native objects last), and kernel base files of older kernel ABIs (each export's newest stays). An entry changed in the last six hours,
# held by a process or locked (env-cache's .lock) stays.
set -euo pipefail
python3 - <<'PY'
import os, shutil, subprocess, time
from pathlib import Path
home = Path.home(); s = home/'code/leap-scratch'
LOW, HIGH, RECENT = 350, 400, 6 * 3600
def free():
    st = os.statvfs(home); return st.f_bavail * st.f_frsize / 2**30
if free() >= LOW:
    raise SystemExit
def newest(p):
    t = p.lstat().st_mtime
    for root, dirs, files in os.walk(p):
        for n in dirs + files:
            try: t = max(t, os.lstat(os.path.join(root, n)).st_mtime)
            except OSError: pass
    return t
cands = [p for d in ('env-cache', 'build-cache') if (s/d).is_dir() for p in (s/d).iterdir() if p.is_dir()]
cands += [p for p in (s/'guards').glob('*') if p.is_dir()]
cands += [p for p in Path('/tmp').glob('lane.*')] + [p for p in Path('/tmp').glob('bisect.*')]
# (Its lock files stay: removing one a process holds would let a second take the lock.)
cands += [Path(r)/f for r, _, fs in os.walk(home/'.cache/leap') for f in fs if not f.endswith('.lock')]
# Kernel base files (FILE.kernelbase-ABI, beside the export FILE they were made from) other than each export's newest:
# those of older kernel ABIs, which a gate makes again when it needs one.
found = subprocess.run(['find', str(s), '-xdev', '(', '-path', str(s/'generations'), '-o', '-name', '.lake', '-o', '-name', '.git',
                        '-o', '-name', 'target', '-o', '-path', str(s/'env-cache'), '-o', '-path', str(s/'build-cache'), ')', '-prune',
                        '-o', '-name', '*.kernelbase*', '-type', 'f', '-print'], capture_output=True, text=True).stdout.split()
bases = {}
for f in map(Path, found):
    bases.setdefault(str(f).split('.kernelbase')[0], []).append(f)
cands += [f for fs in bases.values() for f in sorted(fs, key=lambda f: f.stat().st_mtime)[:-1]]
def busy(p):
    lock = Path(str(p) + '.lock')
    if lock.exists() and subprocess.run(['flock', '-n', str(lock), 'true']).returncode != 0:
        return True
    # A file goes even while open (its reader keeps the inode); a directory in use stays.
    return p.is_dir() and subprocess.run(['lsof', '+D', str(p)], capture_output=True).stdout.strip() != b''
before, removed = free(), []
# The native objects last: VMs fetch them from here (lib.sh's native_objects_get), and each takes minutes to compile.
objects = home/'.cache/leap/native/objects'
for _, t, p in sorted((objects in p.parents, newest(p), p) for p in cands):
    if free() >= HIGH:
        break
    if time.time() - t < RECENT:
        continue
    if busy(p):
        continue
    if p.parent == Path('/tmp'):
        subprocess.run(['git', '-C', str(home/'code/leap'), 'worktree', 'remove', '--force', str(p)], capture_output=True)
    if p.is_dir() and not p.is_symlink():
        shutil.rmtree(p, ignore_errors=True)
    else:
        p.unlink(missing_ok=True)
    Path(str(p) + '.lock').unlink(missing_ok=True)
    removed.append(p.name)
subprocess.run(['git', '-C', str(home/'code/leap'), 'worktree', 'prune'])
print(f'host disk: {before:.0f} GB free; removed {len(removed)} entries ({", ".join(removed[:6])}{" …" if len(removed) > 6 else ""}); {free():.0f} GB free')
PY
