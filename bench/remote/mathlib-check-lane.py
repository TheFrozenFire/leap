#!/usr/bin/env python3
"""mathlib-check-lane.py SHA: the Mathlib check of main's commit SHA: bench/file-build/mathlib-check.txt's modules with
their import closures on own imports (mathlib-check.sh, on the deps VM) into ~/code/leap-scratch/mathlib-check/
MMDD-HHMM-SHORT (build/: statuses). Against the previous check of an ancestor of SHA, a module whose own build is not
ours now (built and compatible with stock) and was ours there is a regression; the landing on main's first-parent
line that made it is found by checking the regressed modules at the landings between (a bisection, one probe per
step for all of them, OUT/bisect/SHORT). OUT/culprits.txt names each culprit landing, its branch and its regressed
modules, the way a validation's bisection does; OUT/finished marks the end. watch-main.sh runs it for the newest main
head when the previous check has finished."""
import json, os, subprocess, sys, tempfile, time
from pathlib import Path

REPO = Path.home() / 'code/leap'
REMOTE = REPO / 'bench/remote'
BASE = Path.home() / 'code/leap-scratch/mathlib-check'


def git(*a):
    return subprocess.run(['git', '-C', str(REPO), *a], capture_output=True, text=True, check=True).stdout.strip()


def check(sha, modules, out):
    """Statuses (module: row) of MODULES' build at SHA, in OUT."""
    with tempfile.TemporaryDirectory(prefix='mathlib-check.') as wt:
        subprocess.run(['git', '-C', str(REPO), 'worktree', 'add', '-q', '--detach', wt, sha], check=True)
        try:
            subprocess.run([str(Path(wt) / 'bench/remote/remote-run'), 'bench/remote/mathlib-check.sh', str(out), *modules],
                           cwd=wt, env=dict(os.environ, REMOTE_TYPE='xlarge'), stdout=subprocess.DEVNULL)
        finally:
            subprocess.run(['git', '-C', str(REPO), 'worktree', 'remove', '--force', wt])
    path = out / 'status.jsonl'
    return {r['module']: r for r in map(json.loads, path.read_text().splitlines())} if path.is_file() else {}


def ours(row):
    return row is not None and row['status'] == 'built' and row.get('compatible') is True


def previous(sha, out):
    """The closest earlier finished check of an ancestor of SHA."""
    runs = []
    for d in BASE.iterdir() if BASE.is_dir() else []:
        r = d / 'revision'
        if d == out or not (d / 'finished').exists() or not r.exists():
            continue
        rev = r.read_text().strip()
        if subprocess.run(['git', '-C', str(REPO), 'merge-base', '--is-ancestor', rev, sha]).returncode == 0:
            runs.append((int(git('rev-list', '--count', rev)), d))
    return max(runs)[1] if runs else None


def main():
    sha = git('rev-parse', '--verify', sys.argv[1] + '^{commit}')
    out = BASE / f"{time.strftime('%m%d-%H%M')}-{sha[:9]}"
    out.mkdir(parents=True)
    (out / 'revision').write_text(sha + '\n')
    modules = [l.strip() for l in (REPO / 'bench/file-build/mathlib-check.txt').read_text().splitlines()
               if l.strip() and not l.startswith('#')]
    now = check(sha, modules, out / 'build')
    lines = []
    prev = previous(sha, out)
    if not now:
        lines.append(f'the check did not build (see {out}/build/log)')
    elif prev is None:
        lines.append('no earlier check to compare with')
    else:
        before = {r['module']: r for r in map(json.loads, (prev / 'build/status.jsonl').read_text().splitlines())}
        base = (prev / 'revision').read_text().strip()
        regressed = sorted(m for m, r in now.items() if not ours(r) and ours(before.get(m)))
        lines.append(f'against {prev.name}: {sum(map(ours, now.values()))}/{len(now)} ours, {len(regressed)} regressed')
        landings = git('rev-list', '--first-parent', '--reverse', f'{base}..{sha}').split()
        # Per regressed module, the landings between the last that has it ours (lo) and the first that does not (hi).
        span = {m: (-1, len(landings) - 1) for m in regressed}
        unbuilt = None
        while (open_ := [m for m, (lo, hi) in span.items() if hi - lo > 1]) and unbuilt is None:
            lo, hi = span[open_[0]]
            mid = (lo + hi) // 2
            probe = [m for m in open_ if span[m][0] < mid < span[m][1]]
            rows = check(landings[mid], probe, out / 'bisect' / landings[mid][:12])
            if not rows:
                # A landing that does not build says nothing: the ranges stay open.
                unbuilt = landings[mid]
                break
            for m in probe:
                lo, hi = span[m]
                span[m] = (lo, mid) if not ours(rows.get(m)) else (mid, hi)
        culprits, unresolved = {}, []
        for m, (lo, hi) in span.items():
            if hi - lo > 1:
                unresolved.append(f'  {m}: one of {", ".join(c[:12] for c in landings[lo + 1:hi + 1])}')
            else:
                culprits.setdefault(landings[hi], []).append(m)
        if unresolved:
            lines.append(f'unresolved: {unbuilt[:12]} did not build in the bisection')
            lines += unresolved
        for c, ms in culprits.items():
            subject = git('log', '-1', '--format=%s', c)
            branch = subject.split(' into ')[-1] if ' into ' in subject else 'main'
            lines.append(f'{c[:12]} {subject[:100]} (branch {branch})')
            for m in ms:
                r = now[m]
                lines.append(f"  {m}: {r['status']}, {str(r.get('reason') or r.get('firstDifference') or '')[:200]}")
    (out / 'culprits.txt').write_text('\n'.join(lines) + '\n')
    (out / 'finished').touch()
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
