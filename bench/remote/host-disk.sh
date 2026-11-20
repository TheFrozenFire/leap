#!/usr/bin/env bash
# host-disk.sh: the host's disk guard (watch-main.sh runs it every ten minutes). Below 350 GB free on /home, removes
# the pool's rebuildable data on the host, least recently used first, until 400 GB are free: entries of the
# verification environment cache (env-cache) and of the file-build cache (build-cache), the host probes' cargo
# targets, guards.sh's outputs, lane and bisection worktrees left in /tmp, and files of leap-elab's cache (~/.cache/leap). An entry changed in the last six hours,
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
cands += [p for p in (s/'validate-host').glob('target-probe-*')] + [p for p in (s/'guards').glob('*') if p.is_dir()]
cands += [p for p in Path('/tmp').glob('lane.*')] + [p for p in Path('/tmp').glob('bisect.*')]
cands += [Path(r)/f for r, _, fs in os.walk(home/'.cache/leap') for f in fs]
def busy(p):
    lock = Path(str(p) + '.lock')
    if lock.exists() and subprocess.run(['flock', '-n', str(lock), 'true']).returncode != 0:
        return True
    return subprocess.run(['lsof', '+D', str(p)], capture_output=True).stdout.strip() != b''
before, removed = free(), []
for t, p in sorted((newest(p), p) for p in cands):
    if free() >= HIGH or time.time() - t < RECENT:
        break
    if busy(p):
        continue
    if p.parent == Path('/tmp'):
        subprocess.run(['git', '-C', str(home/'code/leap'), 'worktree', 'remove', '--force', str(p)], capture_output=True)
    shutil.rmtree(p, ignore_errors=True)
    Path(str(p) + '.lock').unlink(missing_ok=True)
    removed.append(p.name)
subprocess.run(['git', '-C', str(home/'code/leap'), 'worktree', 'prune'])
print(f'host disk: {before:.0f} GB free; removed {len(removed)} entries ({", ".join(removed[:6])}{" …" if len(removed) > 6 else ""}); {free():.0f} GB free')
PY
