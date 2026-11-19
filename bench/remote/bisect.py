#!/usr/bin/env python3
"""bisect.py OUT: the commits that made the items of a validation's newly-failing.txt fail.

OUT is a validate.sh output with newly-failing.txt and previous (validate-board.sh). The candidates are main's
first-parent commits after the previous run's revision up to OUT's; an item passes at the previous revision and fails
at OUT's. Each round runs probe.sh at the midpoint of every open range, all ranges in parallel on validation VMs, with
only the parts the range's items need (the term corpus, a project's verification corpus, a project's file build
restricted to the item modules, the rc-check part), and splits the range's items by whether they pass there. Writes OUT/culprits.txt
(each culprit commit with its items, then the items that passed at OUT's revision in a focused run and so were not
bisected) and prints one line per culprit. Probe outputs go to OUT/bisect/."""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(here.parent))
from passes import passes

out = Path(sys.argv[1]).resolve()
repo = here.parent.parent
s = Path.home() / 'code/leap-scratch'


def git(*a):
    return subprocess.run(['git', '-C', str(repo), *a], capture_output=True, text=True, check=True).stdout.strip()


# (An rc-check item's report follows it, indented.)
items = [l for l in (out / 'newly-failing.txt').read_text().splitlines() if l and not l[0].isspace()]
prev = (s / 'validate' / (out / 'previous').read_text().strip() / 'revision').read_text().strip()
head = (out / 'revision').read_text().strip()
commits = git('rev-list', '--first-parent', '--reverse', f'{prev}..{head}').split()


def spec(group):
    """probe.sh's part arguments for the items."""
    parts, modules = set(), {}
    for item in group:
        kind, rest = item.split(' ', 1)
        if kind == 'term':
            parts.add('term')
        elif kind == 'verification':
            parts.add(f'verification-{rest.split(" ", 1)[0]}')
        elif kind == 'rc-check':
            parts.add('rc-check')
        else:
            p, m = rest.split(' ', 1)
            modules.setdefault(p, set()).add(m)
    return sorted(parts) + [f'files-{p}:{",".join(sorted(ms))}' for p, ms in sorted(modules.items())]


def probe(commit, group):
    """The items of group that fail at commit, and whether commit built."""
    d = out / 'bisect' / commit[:12]
    r = subprocess.run([str(here / 'probe.sh'), commit, str(d), *spec(group)], capture_output=True, text=True)
    if r.returncode == 3:
        return set(group), False
    if r.returncode != 0:
        raise RuntimeError(f'probe.sh {commit[:12]} failed: {r.stderr[-2000:]}')
    ok = passes(d)[0]
    return {i for i in group if i not in ok}, True


def run_round(jobs):
    """jobs: (commit, items) pairs, one probe per commit (items merged)."""
    merged = {}
    for c, g in jobs:
        merged.setdefault(c, set()).update(g)
    with ThreadPoolExecutor(max_workers=len(merged)) as ex:
        results = dict(zip(merged, ex.map(lambda c: probe(c, merged[c]), merged)))
    return results


culprits, unreproduced, broken = {}, [], set()
if len(commits) == 1:
    culprits[commits[0]] = items
elif commits:
    # The items fail at OUT's revision in a focused run too; the others are not bisected.
    failing, _ = run_round([(commits[-1], items)])[commits[-1]]
    unreproduced = sorted(set(items) - failing)
    ranges = [(-1, len(commits) - 1, sorted(failing))] if failing else []
    while any(hi - lo > 1 for lo, hi, _ in ranges):
        done = [r for r in ranges if r[1] - r[0] <= 1]
        open_ = [r for r in ranges if r[1] - r[0] > 1]
        results = run_round([(commits[(lo + hi) // 2], g) for lo, hi, g in open_])
        ranges = done
        for lo, hi, g in open_:
            mid = (lo + hi) // 2
            f, built = results[commits[mid]]
            if not built:
                broken.add(commits[mid])
            fail = sorted(set(g) & f)
            ok = sorted(set(g) - f)
            if fail:
                ranges.append((lo, mid, fail))
            if ok:
                ranges.append((mid, hi, ok))
    for lo, hi, g in ranges:
        culprits.setdefault(commits[hi], []).extend(g)

lines = []
for c in commits:
    if c in culprits:
        subject = git('log', '-1', '--format=%s', c)
        note = ' (does not build)' if c in broken else ''
        parents = git('log', '-1', '--format=%P', c).split()
        if len(parents) > 1:
            note += f' (merge of {parents[1][:12]} into {parents[0][:12]}; {parents[0][:12]} passes)'
        lines.append(f'{c[:12]} {subject[:100]}{note}')
        lines += [f'  {i}' for i in sorted(culprits[c])]
        print(f'culprit {c[:12]} for {len(culprits[c])} newly failing items in {out.name}: {subject[:100]}{note}')
if unreproduced:
    lines.append(f'passing at {head[:12]} in a focused run, not bisected:')
    lines += [f'  {i}' for i in unreproduced]
    print(f'{len(unreproduced)} newly failing items of {out.name} pass in a focused run')
# The probes read the shared data of their generation; a regeneration since the validation can account for a change.
import os, re
validated = re.search(r'^shared data generation (\S+)', (out / 'timing.txt').read_text(), re.M)
probed = os.environ.get('REMOTE_SHARED_GENERATION')
if validated and probed and validated.group(1) != probed:
    lines.append(f'the shared data changed since the validation (generation {validated.group(1)} there, {probed} in the probes): '
                 'a culprit may be the data, not the commit')
(out / 'culprits.txt').write_text(''.join(f'{l}\n' for l in lines))
