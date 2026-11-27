#!/usr/bin/env python3
"""deps-prune.py [--dry-run]: remove the dependency validation's old built data (~/code/leap-scratch/validate-deps).
Every run keeps its board, logs and per-module statuses (the dashboard reads its board.txt); a part's dependency set
(PART/set) and the run's module checkpoints (checkpoints/) stay only in the two latest runs of that part, of the
lane's runs (MMDD-HHMM-SHA) and of the selfhost runs apart, and in the runs still pending (remote/deps-pending).
deps-run.sh runs it when a run finishes."""
import re, shutil, sys
from pathlib import Path

D = Path.home() / 'code/leap-scratch/validate-deps'
R = Path.home() / 'code/leap-scratch/remote'
KEEP = 2


def kind(run):
    if re.fullmatch(r'[0-9]{4}-[0-9]{4}-[0-9a-f]{9}', run.name):
        return 'lane'
    if run.name.startswith('selfhost-'):
        return 'selfhost'
    return None


def main():
    dry = '--dry-run' in sys.argv
    pending = {Path(f.read_text().strip()) for f in (R / 'deps-pending').glob('*')}
    runs = sorted((r for r in D.iterdir() if r.is_dir() and kind(r)), key=lambda r: r.stat().st_mtime, reverse=True)
    keep, freed = set(), 0
    latest = {}
    for run in runs:
        for part in (p.parent.name for p in run.glob('*/set')):
            n = latest.setdefault((kind(run), part), 0)
            if n < KEEP or run in pending:
                keep.add((run, part))
            latest[(kind(run), part)] = n + 1
    for run in runs:
        heavy = [p for p in run.glob('*/set') if (run, p.parent.name) not in keep]
        if run not in pending and not any((run, p.parent.name) in keep for p in run.glob('*/set')):
            heavy += [run / 'checkpoints'] if (run / 'checkpoints').exists() else []
        for p in heavy:
            size = sum(f.stat().st_size for f in p.rglob('*') if f.is_file() and not f.is_symlink())
            freed += size
            print(f'{"would remove" if dry else "removing"} {p} ({size / 2**30:.1f} GiB)')
            if not dry:
                shutil.rmtree(p)
    print(f'{"would free" if dry else "freed"} {freed / 2**30:.1f} GiB')


if __name__ == '__main__':
    main()
