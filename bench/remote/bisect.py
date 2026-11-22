#!/usr/bin/env python3
"""bisect.py OUT: the commits that made the items of a validation's newly-failing.txt fail.

OUT is a validate.sh output with newly-failing.txt and previous (validate-board.sh). The candidates are main's
first-parent commits after the previous run's revision up to OUT's. Both endpoints are probed first, on the shared
data the probes read: an item is bisected when it fails at OUT's revision and passes at the previous one; one that
fails at both fails through the data (or another input that changed), not a commit. Each round runs probe.sh at SPLIT
points of every open range, all at once on the workers' VMs, with only the parts the range's items need (the term
corpus, a project's verification corpus, a project's file build restricted to the item modules, a paired
full-project build for peak PSS, the rc-check part), and narrows each item to the part between the last point it
passes at and the first it fails at. A culprit that is a merge (a landing) is followed into the parent where its items
fail, bisecting that parent's first-parent commits since the merge base, until the culprits are commits that are not
merges, or a merge whose parents pass on their own. Writes OUT/culprits.txt (each culprit commit with the branch it
landed from and its items, then the items that fail at the previous revision too, and those that passed at OUT's
revision in a focused run, neither bisected) and prints one line per culprit. Probe outputs go to OUT/bisect/."""
import json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(here.parent))
from passes import passes
from performance import (PERFORMANCE_ITEMS, PROJECT_MEMORY, comparable_projects, full_memory_changes,
                         full_projects, project_changes, regression, stock_costs)

out = Path(sys.argv[1]).resolve()
repo = here.parent.parent


def git(*a):
    return subprocess.run(['git', '-C', str(repo), *a], capture_output=True, text=True, check=True).stdout.strip()


# (An rc-check, rc-check-interp or interp item's report follows it, indented.)
items = [l for l in (out / 'newly-failing.txt').read_text().splitlines() if l and not l[0].isspace()]
previous = out.parent / (out / 'previous').read_text().strip()
prev = (previous / 'revision').read_text().strip()
prior_performance = previous / 'performance'
head = (out / 'revision').read_text().strip()
commits = git('rev-list', '--first-parent', '--reverse', f'{prev}..{head}').split()
# No round starts after this; the ranges still open are reported unresolved.
deadline = time.time() + 90 * 60


def lines_of(p):
    return [json.loads(l) for l in p.read_text().splitlines()] if p.exists() else []


def normal(reason):
    """A failure reason without the names and numbers that vary between items failing the same way."""
    return re.sub(r'\s+', ' ', re.sub(r'[{(\[].*|_private\S*|\S*[.]\S+|\d+|«[^»]*»|`[^`]*`', '', str(reason))).strip()[:80]


def signatures(items):
    """Each item's failure signature at OUT's revision, or None for a module built on a stand-in (it fails through the
    modules it stands on, whose items have signatures of their own)."""
    sig, files, gates = {}, {}, {}
    for item in items:
        kind, rest = item.split(' ', 1)
        if kind in ('built', 'compatible'):
            p, m = rest.split(' ', 1)
            if p not in files:
                files[p] = {r['module']: r for r in lines_of(out / 'files' / p / 'status.jsonl')}
            r = files[p].get(m)
            if r and r.get('onStandIns'):
                sig[item] = None
            else:
                sig[item] = ('files', p, r and r['status'], normal(r and (r.get('reason') or r.get('firstDifference'))))
        elif kind in ('term', 'verification'):
            p, name = ('term', rest) if kind == 'term' else rest.split(' ', 1)
            if p not in gates:
                dirs = [out / 'term'] if kind == 'term' else [out / 'verification' / x / p for x in ('term', 'tac')]
                gates[p] = {r['name']: r for d in dirs for r in lines_of(d / 'gate.jsonl')}
            r = gates[p].get(name, {})
            sig[item] = (kind, p, r.get('stage'), normal(r.get('reason')))
        else:
            sig[item] = (kind, rest)
    return sig


def passing_again():
    """A validation of a later revision, beside OUT, whose passes include every item: the bisection is moot."""
    for d in out.parent.iterdir():
        r = d / 'revision'
        if d == out or not (d / 'passes.txt').exists() or not r.exists():
            continue
        rev = r.read_text().strip()
        if rev != head and subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor', head, rev]).returncode == 0:
            ok = set((d / 'passes.txt').read_text().splitlines())
            if any(i.split(' ', 1)[0] in PERFORMANCE_ITEMS for i in reps):
                costs = stock_costs(repo, prev, rev)
                ok.update(c.item for c in project_changes(prior_performance, d / 'performance',
                                                          comparable_projects(previous, d), costs) if not regression(c))
                same_cpu = {p for p, matches in full_projects(previous, d).items() if matches}
                ok.update(c.item for c in full_memory_changes(previous, d, same_cpu, costs) if not regression(c))
            if all(i in ok for i in reps):
                return d.name
    return None


# One item per failure signature is bisected; the others with its signature go with its culprit, and items on stand-ins
# go with the culprits of the modules they stand on.
sig = signatures(items)
behind = sorted(i for i in items if sig[i] is None)
reps, same = [], {}
for i in items:
    if sig[i] is None:
        continue
    first = next((r for r in reps if sig[r] == sig[i]), None)
    if first is None:
        reps.append(i)
    else:
        same.setdefault(first, []).append(i)
stopped = None


def spec(group):
    """probe.sh's part arguments for the items."""
    parts, modules, measurements, full = set(), {}, set(), set()
    for item in group:
        kind, rest = item.split(' ', 1)
        if kind == 'term':
            parts.add('term')
        elif kind == 'verification':
            parts.add(f'verification-{rest.split(" ", 1)[0]}')
        elif kind in ('rc-check', 'rc-check-interp', 'interp'):
            parts.add(kind)
        elif kind == PROJECT_MEMORY:
            full.add(rest)
            measurements.add(f'full-pss-{rest}')
        elif kind in PERFORMANCE_ITEMS:
            measurements.add(f'perf-{rest}')
        else:
            p, m = rest.split(' ', 1)
            modules.setdefault(p, set()).add(m)
    options = ['--performance-base', prev, ','.join(sorted(measurements))] if measurements else []
    return options + sorted(parts | measurements) + [
        f'files-{p}:{",".join(sorted(ms))}' for p, ms in sorted(modules.items()) if p not in full
    ]


def probe(commit, group, slot):
    """The items of group that fail at commit, and whether commit built, from a probe in round position SLOT."""
    d = out / 'bisect' / commit[:12]
    r = subprocess.run([str(here / 'probe.sh'), commit, str(d), *spec(group)], capture_output=True, text=True,
                       env=dict(os.environ, PROBE_SLOT=str(slot)))
    performance = {i for i in group if i.split(' ', 1)[0] in PERFORMANCE_ITEMS}
    if r.returncode in (3, 4):
        if r.returncode == 4:
            refused.add(commit)
        return set(group) - performance, False, performance
    if r.returncode != 0:
        raise RuntimeError(f'probe.sh {commit[:12]} failed: {r.stderr[-2000:]}')
    ok = passes(d)[0]
    bad = {i for i in group if i not in performance and i not in ok}
    changes = {}
    if performance:
        costs = stock_costs(repo, prev, commit)
        full = {i.split()[1] for i in performance if i.startswith(f'{PROJECT_MEMORY} ')}
        guards = {i.split()[1] for i in performance if not i.startswith(f'{PROJECT_MEMORY} ')}
        changes = {c.item: c for c in project_changes(d / 'reference' / 'performance', d / 'performance', guards, costs)}
        changes.update((c.item, c) for c in full_memory_changes(d / 'reference', d, full, costs))
        bad.update(i for i in performance & changes.keys() if regression(changes[i]))
    return bad, True, performance - changes.keys()


known = {}  # commit: ({item: True for failure, False for pass, None without a measurement}, whether it built)
refused = set()  # commits whose exporter writes another format than the probed generation has (probe.sh's exit 4)


def run_round(jobs):
    """jobs: (commit, items) pairs, one probe per commit (items merged), only for items not probed there before."""
    merged = {}
    for c, g in jobs:
        merged.setdefault(c, set()).update(i for i in g if i not in known.get(c, ({}, True))[0])
    todo = [c for c in merged if merged[c]]
    if todo:
        with ThreadPoolExecutor(max_workers=len(todo)) as ex:
            for c, (f, built, unknown) in zip(todo, ex.map(lambda k: probe(todo[k], merged[todo[k]], k), range(len(todo)))):
                seen, _ = known.setdefault(c, ({}, built))
                seen.update({i: None if i in unknown else i in f for i in merged[c]})
                known[c] = (seen, known[c][1] and built)
    return {c: ({i for i, bad in known[c][0].items() if bad}, known[c][1],
                {i for i, bad in known[c][0].items() if bad is None}) for c in merged}


# Probes per open range and round: SPLIT commits cut it into SPLIT + 1 parts, all probed at once, so a range of n
# commits takes about log(n) / log(SPLIT + 1) rounds of one probe's time each.
SPLIT = 3


def search(chain, group):
    """The culprits in chain (first-parent commits; group passes before chain[0] and fails at chain[-1]): each commit
    whose items fail there and pass at its first parent, with those items."""
    global stopped
    ranges = [(-1, len(chain) - 1, sorted(group))]
    while any(hi - lo > 1 for lo, hi, _ in ranges):
        if time.time() > deadline:
            stopped = 'its 90 minutes ran out'
        elif (newer := passing_again()):
            stopped = f'{newer} shows the items passing again'
        if stopped:
            break
        done = [r for r in ranges if r[1] - r[0] <= 1]
        open_ = [r for r in ranges if r[1] - r[0] > 1]
        # The points: SPLIT evenly spaced commits inside the range among those not known to fail to build (a commit
        # that does not build, such as a work-in-progress commit of a landed branch, says nothing about the items).
        points = []
        for lo, hi, _ in open_:
            inner = [i for i in range(lo + 1, hi) if chain[i] not in broken]
            points.append(sorted({inner[len(inner) * j // (SPLIT + 1)] for j in range(1, SPLIT + 1)}) if inner else [])
        for (lo, hi, g), ps in zip(open_, points):
            if not ps:
                unbuildable.append((chain[lo] if lo >= 0 else None, chain[hi], g))
        results = run_round([(chain[p], g) for (lo, hi, g), ps in zip(open_, points) for p in ps])
        ranges = done
        for (lo, hi, g), ps in zip(open_, points):
            if not ps:
                continue
            # Each item narrows to the part between the last probe it passes at and the first it fails at.
            rest, prev = set(g), lo
            for p in ps:
                f, built, unknown = results[chain[p]]
                if not built:
                    broken.add(chain[p])
                    continue
                if missing := rest & unknown:
                    unresolved.append((chain[prev] if prev >= 0 else None, chain[hi], sorted(missing)))
                    rest -= missing
                if fail := rest & f:
                    ranges.append((prev, p, sorted(fail)))
                    rest -= fail
                prev = p
            if rest:
                ranges.append((prev, hi, sorted(rest)))
    found = {}
    for lo, hi, g in ranges:
        if hi - lo > 1:
            unresolved.append((chain[lo] if lo >= 0 else None, chain[hi], g))
        else:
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
    missing = set(group) & set().union(*(results[p][2] for p in parents))
    if missing:
        unresolved.append((base, c, sorted(missing)))
    found, rest = {}, set(group) - missing
    for p in parents:
        f, built, _ = results[p]
        if not built:
            broken.add(p)
        g = sorted((set(group) - missing) & f)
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


culprits, unreproduced, broken, via, own_merge, unresolved, unbuildable = {}, [], set(), {}, set(), [], []
data, prev_broken = [], False
if (newer := passing_again()):
    stopped = f'{newer} shows the items passing again'
elif commits and reps:
    # Both endpoints on the shared data the probes read: the items fail at OUT's revision in a focused run (the others
    # are not bisected) and pass at the previous run's; those that fail there too fail through the data (or another
    # input that changed since the previous run), not through a commit, and are not bisected.
    ends = run_round([(commits[-1], reps), (prev, reps)])
    failing = ends[commits[-1]][0]
    missing = ends[commits[-1]][2] | ends[prev][2]
    if missing:
        unresolved.append((prev, head, sorted(missing)))
    unreproduced = sorted(set(reps) - failing - missing)
    failing -= missing
    prev_failing, prev_broken = ends[prev][0], not ends[prev][1]
    if not prev_broken:
        data = sorted(failing & prev_failing)
        failing -= prev_failing
    if failing:
        culprits = search(commits, failing) if len(commits) > 1 else {commits[0]: sorted(failing)}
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
    if c in refused:
        note += ' (its exporter writes another export format than the probed generation has: not probed)'
    elif c in broken:
        note += ' (does not build)'
    if c in via:
        note += f' (came in through merge {via[c][:12]})'
    if c in own_merge:
        parents = git('log', '-1', '--format=%P', c).split()
        note += f' (merge of {" and ".join(p[:12] for p in parents)}, which pass on their own)'
    lines.append(f'{c[:12]} {subject[:100]}{note}')
    for i in sorted(set(culprits[c])):
        lines.append(f'  {i}')
        if same.get(i):
            lines.append(f'    and {len(same[i])} more failing the same way: {", ".join(same[i][:5])}{" …" if len(same[i]) > 5 else ""}')
    print(f'culprit {c[:12]} for {len(set(culprits[c]))} newly failing items in {out.name}: {subject[:100]}{note}')
if data:
    lines.append(f'failing at the previous run\'s revision {prev[:12]} too on the shared data the probes read (generation '
                 f'{os.environ.get("REMOTE_SHARED_GENERATION")}): input data changed, not a commit (not bisected):')
    for i in data:
        lines.append(f'  {i}')
        if same.get(i):
            lines.append(f'    and {len(same[i])} more failing the same way: {", ".join(same[i][:5])}{" …" if len(same[i]) > 5 else ""}')
    print(f'{len(data)} newly failing items of {out.name} fail at the previous revision too: input data changed')
if prev_broken:
    why = 'its exporter writes another export format than the probed generation has' if prev in refused else 'it did not build in a focused run'
    lines.append(f'the previous run\'s revision {prev[:12]} was not probed ({why}): the culprits are not checked against it')
for lo, hi, g in unbuildable:
    lines.append(f'between {lo[:12] if lo else "the previous revision"} and {hi[:12]}, whose commits in between do not build:')
    lines += [f'  {i}' for i in g]
for lo, hi, g in unresolved:
    lines.append(f'unresolved between {lo[:12] if lo else "the previous revision"} and {hi[:12]}:')
    lines += [f'  {i}' for i in g]
if stopped:
    lines.append(f'the bisection stopped early: {stopped}')
    print(f'the bisection of {out.name} stopped early: {stopped}')
if behind:
    lines.append(f'{len(behind)} items on stand-ins, behind the failures above (not bisected)')
if unreproduced:
    lines.append(f'passing at {head[:12]} in a focused run, not bisected:')
    lines += [f'  {i}' for i in unreproduced]
    print(f'{len(unreproduced)} newly failing items of {out.name} pass in a focused run')
# The probes read the shared data of their generation; a regeneration since the validation can account for a change.
validated = re.search(r'^shared data generation (\S+)', (out / 'timing.txt').read_text(), re.M)
probed = os.environ.get('REMOTE_SHARED_GENERATION')
if validated and probed and validated.group(1) != probed:
    lines.append(f'the shared data changed since the validation (generation {validated.group(1)} there, {probed} in the probes): '
                 'a culprit may be the data, not the commit')
(out / 'culprits.txt').write_text(''.join(f'{l}\n' for l in lines))
