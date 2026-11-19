#!/usr/bin/env python3
"""bisect.py OUT: the commits that made the items of a validation's newly-failing.txt fail.

OUT is a validate.sh output with newly-failing.txt and previous (validate-board.sh). The candidates are main's
first-parent commits after the previous run's revision up to OUT's; an item passes at the previous revision and fails
at OUT's. Each round runs probe.sh at the midpoint of every open range, all ranges in parallel on validation slots,
with only the parts the range's items need (the term corpus, a project's verification corpus, a project's file build
restricted to the item modules, the rc-check part), and splits the range's items by whether they pass there. A culprit
that is a merge (a landing) is followed into the parent where its items fail, bisecting that parent's first-parent
commits since the merge base, until the culprits are commits that are not merges, or a merge whose parents pass on
their own. Writes OUT/culprits.txt (each culprit commit with the branch it landed from and its items, then the items
that passed at OUT's revision in a focused run and so were not bisected) and prints one line per culprit. Probe
outputs go to OUT/bisect/."""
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


known = {}  # commit: ({item: whether it fails there}, whether it built)


def run_round(jobs):
    """jobs: (commit, items) pairs, one probe per commit (items merged), only for items not probed there before."""
    merged = {}
    for c, g in jobs:
        merged.setdefault(c, set()).update(i for i in g if i not in known.get(c, ({}, True))[0])
    todo = [c for c in merged if merged[c]]
    if todo:
        with ThreadPoolExecutor(max_workers=len(todo)) as ex:
            for c, (f, built) in zip(todo, ex.map(lambda c: probe(c, merged[c]), todo)):
                seen, _ = known.setdefault(c, ({}, built))
                seen.update({i: i in f for i in merged[c]})
                known[c] = (seen, known[c][1] and built)
    return {c: ({i for i, bad in known[c][0].items() if bad}, known[c][1]) for c in merged}


def search(chain, group):
    """The culprits in chain (first-parent commits; group passes before chain[0] and fails at chain[-1]): each commit
    whose items fail there and pass at its first parent, with those items."""
    ranges = [(-1, len(chain) - 1, sorted(group))]
    while any(hi - lo > 1 for lo, hi, _ in ranges):
        done = [r for r in ranges if r[1] - r[0] <= 1]
        open_ = [r for r in ranges if r[1] - r[0] > 1]
        results = run_round([(chain[(lo + hi) // 2], g) for lo, hi, g in open_])
        ranges = done
        for lo, hi, g in open_:
            mid = (lo + hi) // 2
            f, built = results[chain[mid]]
            if not built:
                broken.add(chain[mid])
            fail = sorted(set(g) & f)
            ok = sorted(set(g) - f)
            if fail:
                ranges.append((lo, mid, fail))
            if ok:
                ranges.append((mid, hi, ok))
    found = {}
    for lo, hi, g in ranges:
        found.setdefault(chain[hi], []).extend(g)
    return found


def resolve(c, group):
    """A culprit that is a merge (main's history is landing merges: a landing's first parent is the lander's branch,
    main's previous head its second) stands for the commits that brought the failure in: each parent where items fail
    is bisected along its first-parent commits since the merge base, down to commits that are not merges; items that
    fail at neither parent are the merge's own (the two sides only fail together)."""
    parents = git('log', '-1', '--format=%P', c).split()
    if len(parents) < 2:
        return {c: group}
    results = run_round([(p, group) for p in parents])
    base = git('merge-base', *parents)
    found, rest = {}, set(group)
    for p in parents:
        f, built = results[p]
        if not built:
            broken.add(p)
        g = sorted(set(group) & f)
        if not g:
            continue
        rest -= set(g)
        chain = git('rev-list', '--first-parent', '--reverse', f'{base}..{p}').split()
        for c2, g2 in (search(chain, g) if chain else {c: g}).items():
            for c3, g3 in (resolve(c2, g2) if c2 != c else {c: g2}).items():
                found.setdefault(c3, []).extend(g3)
                if c3 != c:
                    via.setdefault(c3, c)
    if rest:
        found.setdefault(c, []).extend(sorted(rest))
        own_merge.add(c)
    return found


def branch(c):
    """The branch c landed from: the subject of the first merge since c that has c on its first parent's side."""
    for m in git('rev-list', '--ancestry-path', '--merges', '--reverse', f'{c}..{head}').split():
        first = git('rev-parse', f'{m}^1')
        if first == c or c in git('rev-list', '--first-parent', first).split():
            subject = git('log', '-1', '--format=%s', m)
            if ' into ' in subject and not subject.endswith(' into HEAD'):
                return subject.rsplit(' into ', 1)[1]
            return f'landed by {m[:12]}'
    return 'main'


culprits, unreproduced, broken, via, own_merge = {}, [], set(), {}, set()
if len(commits) == 1:
    culprits[commits[0]] = items
elif commits:
    # The items fail at OUT's revision in a focused run too; the others are not bisected.
    failing, _ = run_round([(commits[-1], items)])[commits[-1]]
    unreproduced = sorted(set(items) - failing)
    if failing:
        culprits = search(commits, failing)
resolved = {}
for c, g in culprits.items():
    for c2, g2 in resolve(c, g).items():
        resolved.setdefault(c2, []).extend(g2)
culprits = resolved

lines = []
order = git('rev-list', '--reverse', '--topo-order', f'{prev}..{head}').split()
for c in sorted(culprits, key=lambda c: order.index(c) if c in order else -1):
    subject = git('log', '-1', '--format=%s', c)
    note = f' (branch {branch(c)}, by {git("log", "-1", "--format=%an", c)})'
    if c in broken:
        note += ' (does not build)'
    if c in via:
        note += f' (came in through merge {via[c][:12]})'
    if c in own_merge:
        parents = git('log', '-1', '--format=%P', c).split()
        note += f' (merge of {" and ".join(p[:12] for p in parents)}, which pass on their own)'
    lines.append(f'{c[:12]} {subject[:100]}{note}')
    lines += [f'  {i}' for i in sorted(set(culprits[c]))]
    print(f'culprit {c[:12]} for {len(set(culprits[c]))} newly failing items in {out.name}: {subject[:100]}{note}')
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
