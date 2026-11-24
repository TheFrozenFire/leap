#!/usr/bin/env python3
"""collect.py: the progress dashboard's collector. Scans the finished runs of the validation lane
(~/code/leap-scratch/validate), the dependency lane (validate-deps), the Lean test suite (lean-tests/runs) and the
8-CPU wall-time ground truth (ground-truth), appends one record per run not yet collected to the append-only history
~/sites/leap/data/history.ndjson, and regenerates the page from the whole history into the web root
~/sites/leap/current (index.html beside this script, and data.json). Every lane runs it at its end; a first run
backfills every finished run on disk. Reads nothing but those four directories' boards and outputs."""
import fcntl, json, re, statistics, subprocess, sys, time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import span

HOME = Path.home()
SCRATCH = HOME / 'code/leap-scratch'
REPO = HOME / 'code/leap'
SITE = HOME / 'sites/leap'
HISTORY = SITE / 'data/history.ndjson'
WEBROOT = SITE / 'current'
PROJECTS = ('aeneas', 'comppoly', 'compstark')
STAGES = ('load', 'parse', 'elaborate', 'compile', 'check', 'write')
RUN = re.compile(r'^\d{4}-\d{4}-[0-9a-f]{7,}$')
# A daily run whose board has not changed for longer than its service may run is over.
DAILY_DONE = 26 * 3600


def iso(path):
    return datetime.fromtimestamp(path.stat().st_mtime, timezone.utc).isoformat(timespec='seconds')


def text(path):
    return path.read_text() if path.is_file() else ''


def git(*args):
    return subprocess.run(['git', '-C', str(REPO), *args], capture_output=True, text=True, check=True).stdout.strip()


def commit_time(sha):
    r = subprocess.run(['git', '-C', str(REPO), 'show', '-s', '--format=%cI', sha], capture_output=True, text=True)
    return r.stdout.strip() or None


def number(cell):
    m = re.match(r'^-?[0-9][0-9,]*(\.[0-9]+)?', cell.strip())
    return float(m.group(0).replace(',', '')) if m else None


def fraction(cell):
    m = re.search(r'([0-9]+)\s*/\s*([0-9]+)', cell)
    return [int(m.group(1)), int(m.group(2))] if m else None


def table(md):
    """A markdown board with one column per project: {section: {label: {project: cell}}}."""
    rows, header, section = {}, None, ''
    for line in md.splitlines():
        if not line.startswith('|'):
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if header is None:
            header = cells[1:]
            continue
        if cells[0].startswith('---'):
            continue
        if cells[0].startswith('**'):
            section = cells[0].strip('*')
            continue
        rows.setdefault(section, {})[cells[0]] = dict(zip(header, cells[1:]))
    return rows


def files_board(out):
    rows = table(text(out / 'file-board.md'))
    modules, memory, speed = rows.get('modules', {}), rows.get('memory (GiB)', {}), rows.get('speed', {})
    compatible = next((v for k, v in modules.items() if k.startswith('of those')), {})
    result = {}
    for p in modules.get('all', {}):
        r = {
            'all': number(modules['all'][p]),
            'built': number(modules.get('built on own imports', {}).get(p, '')),
            'compatible': number(compatible.get(p, '')),
            'failed': number(modules.get('failed', {}).get(p, '')),
            'standIns': number(modules.get('measured on stand-ins (not ours)', {}).get(p, '')),
            'geomean': number(speed.get('geomean of stock over ours', {}).get(p, '')),
            'span': number(speed.get('8-core span (G)', {}).get(p, '')),
            'stockSpan': number(speed.get('stock 8-core span (G)', {}).get(p, '')),
            'peakPss': number(memory.get('leap peak PSS', {}).get(p, '')),
            'stockPeakPss': number(memory.get('stock lake build peak PSS', {}).get(p, '')),
        }
        result[p] = {k: v for k, v in r.items() if v is not None}
    return result


def term_board(out):
    t = text(out / 'term-board.txt')
    m = re.search(r'^pass ([0-9]+)/([0-9]+)', t, re.M)
    i = re.search(r'^instructions ([0-9.]+) G .*stock Lean ([0-9.]+) G', t, re.M)
    r = {}
    if m:
        r['pass'] = [int(m.group(1)), int(m.group(2))]
    if i:
        r['instructions'], r['stock'] = float(i.group(1)), float(i.group(2))
    return r


def verif_board(out):
    r = {}
    for line in text(out / 'verif-board.txt').splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if line.startswith('| ') and len(cells) >= 10 and fraction(cells[1]):
            r[cells[0]] = {'pass': fraction(cells[1]), 'geomean': number(cells[9])}
    return r


def guards(out, sha):
    """The guard modules' instructions (perf parts, ours over compatible modules on own imports) against stock's
    baseline, and each guard closure's peak memory and 8-core span."""
    listing = subprocess.run(['git', '-C', str(REPO), 'show', f'{sha}:bench/file-build/guards.txt'],
                             capture_output=True, text=True).stdout
    targets = {}
    for line in listing.splitlines():
        if line and not line.startswith('#'):
            p, m = line.split()[:2]
            targets.setdefault(p, set()).add(m)
    complete = set(text(out / 'complete.txt').split())
    result = {}
    for p in PROJECTS:
        d = out / 'performance/files' / p
        if f'perf-{p}' not in complete or not (d / 'status.jsonl').is_file():
            continue
        stock = {}
        baseline = SCRATCH / 'baseline-run/out' / p / 'baseline.jsonl'
        for line in text(baseline).splitlines():
            row = json.loads(line)
            if row['ok']:
                stock[row['module']] = row['instructions']
        modules = {}
        for line in (d / 'status.jsonl').read_text().splitlines():
            row = json.loads(line)
            m = row['module']
            if m in targets.get(p, ()) and row['status'] == 'built' and row.get('compatible') and not row['onStandIns'] \
                    and m in stock:
                modules[m] = [sum(row['instructions'][k] for k in STAGES), stock[m]]
        r = {'modules': modules}
        memory = json.loads(text(d / 'memory.json') or '{}')
        for k in ('peakCgroup', 'peakPss'):
            if type(memory.get(k)) is int:
                r[k] = memory[k]
        if (d / 'trace.jsonl').is_file():
            r['span'] = span.span(span.read(d / 'trace.jsonl'))
        stock_memory = json.loads(text(SCRATCH / 'baseline-run/guard-memory' / f'{p}.json') or '{}')
        if sorted(stock_memory.get('targets', [])) == sorted(targets.get(p, ())):
            r.update((f'stock{k[0].upper()}{k[1:]}', stock_memory[k]) for k in ('peakCgroup', 'peakPss') if k in stock_memory)
        result[p] = r
    return result


def validation(out):
    sha = text(out / 'revision').strip()
    complete = set(text(out / 'complete.txt').split())
    parts = set(text(out / 'parts.txt').split())
    return {
        'source': 'validate', 'run': out.name, 'time': iso(out / 'passes.txt'), 'revision': sha,
        'commitTime': commit_time(sha), 'incomplete': sorted(parts - complete) if parts and complete else [],
        'files': files_board(out), 'term': term_board(out), 'verification': verif_board(out), 'guards': guards(out, sha),
    }


def deps(out):
    sha = text(out / 'revision').strip()
    parts, part = {}, None
    for line in text(out / 'board.txt').splitlines():
        m = re.match(r'^([a-z-]+): ([0-9]+)/([0-9]+) compatible on own imports, (complete|INCOMPLETE)', line)
        if m:
            part = m.group(1) if m.group(4) == 'complete' else None
            if part:
                parts[part] = {'compatible': int(m.group(2)), 'expected': int(m.group(3)), 'packages': {}}
            continue
        m = re.match(r'^  ([A-Za-z0-9_-]+): ([0-9]+)/([0-9]+) compatible, ([0-9]+) built on own imports', line)
        if m and part:
            parts[part]['packages'][m.group(1)] = [int(m.group(2)), int(m.group(3))]
        elif not line.startswith('  '):
            part = None
    return {'source': 'deps', 'run': out.name, 'time': iso(out / 'board.txt'), 'revision': sha,
            'commitTime': commit_time(sha), 'parts': parts}


def lean_tests(out):
    sha = text(out / 'revision').strip()
    rows = table(text(out / 'board.md')).get('', {})
    dirs = {}
    for d, cells in rows.items():
        ours, stock = fraction(cells.get('ours pass', '')), number(cells.get('stock passes', ''))
        if ours and ours[1]:
            dirs[d] = {'pass': ours, 'run': number(cells.get('run', '')), 'stock': stock}
    return {'source': 'tests', 'run': out.name, 'time': iso(out / 'board.md'), 'revision': sha,
            'commitTime': commit_time(sha), 'dirs': dirs}


def ground_truth(out):
    sha_short = out.name.split('-')[1]
    sha = subprocess.run(['git', '-C', str(REPO), 'rev-parse', '--verify', '-q', f'{sha_short}^{{commit}}'],
                         capture_output=True, text=True).stdout.strip() or sha_short
    rows = [json.loads(l) for l in text(out / 'wall.jsonl').splitlines()]
    spans = {}
    for line in text(out / 'report.txt').splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) >= 5 and cells[1] in ('ours', 'stock') and number(cells[4]) is not None:
            spans[(cells[0], cells[1])] = number(cells[4])
    projects = {}
    for p in dict.fromkeys(r['project'] for r in rows):
        r = {}
        for side in ('ours', 'stock'):
            walls = [x['wall'] for x in rows if x['project'] == p and x['side'] == side and x['status'] == 0]
            if walls:
                r[f'{side}Wall'] = statistics.median(walls)
            if (p, side) in spans:
                r[f'{side}Span'] = spans[(p, side)]
        projects[p] = r
    return {'source': 'wall', 'run': out.name, 'time': iso(out / 'report.txt'), 'revision': sha,
            'commitTime': commit_time(sha), 'projects': projects}


def statuses(path):
    return {r['module']: r for line in text(path).splitlines() for r in (json.loads(line),)}


# The dependency lane's parts that build packages of Aeneas's closure: core (Init and Std), lean (Init, Std, Lean),
# mathlib (Mathlib's import closure of the projects and the packages it imports, core from stock's) and small (all of
# Batteries and the other packages below Mathlib). A part counts once it completed (done, its summary complete), in
# a lane run or in a run of the same layout made by hand (OUT/revision, OUT/PART from deps-part.sh, OUT/PART.done).
E2E_PARTS = ('core', 'lean', 'mathlib', 'small')


def completed_parts(d):
    """(time, run, part, revision) of dependency run D's completed E2E_PARTS."""
    done = set(text(d / 'complete.txt').split()) | {p.stem for p in d.glob('*.done')}
    revision = text(d / 'revision').strip()
    return [(iso(d / p / 'summary.json'), d.name, p, revision) for p in E2E_PARTS
            if p in done and revision and json.loads(text(d / p / 'summary.json') or '{}').get('complete')]


def part_modules(run, part):
    """Module -> (package, status row) of one completed part."""
    d = SCRATCH / 'validate-deps' / run / part
    owners = json.loads(text(d / 'owners.json') or '{}')
    rows = {}
    for package in set(owners.values()):
        rows.update(statuses(d / 'packages' / package / 'status.jsonl'))
    return {m: (package, rows.get(m)) for m, package in owners.items()}


def aeneas_e2e(v, parts, cache):
    """Aeneas end to end at validation record V and the completed dependency PARTS ((time, run, part, revision)):
    each module of Aeneas's import closure (the import graph of verif-elab/aeneas-env) takes its own build from the
    validation for Aeneas's modules, and for the dependencies' from the most recently completed part that built it. It
    is ours when that build is built and compatible with stock, and ours end to end when every module of its import
    closure is ours too. Per package: the closure's modules, those built on own imports, compatible on own imports, and
    ours end to end, and the sources its modules came from; and the blocking roots: the modules that are not ours, by
    the number of closure modules whose closure holds them (themselves included); a root is ready when everything it
    imports is ours end to end."""
    graph = SCRATCH / 'verif-elab/aeneas-env/modules'
    names = text(graph / 'modules.txt').splitlines()
    imports = [[names[int(t.rstrip('pam'))] for t in line.split()] for line in text(graph / 'imports.txt').splitlines()]
    validation = SCRATCH / 'validate' / v['run']
    sources = {f'validate/{v["run"]}': {'revision': v['revision'], 'time': v['time']}}
    module = {m: ('aeneas', r, f'validate/{v["run"]}') for m, r in statuses(validation / 'files/aeneas/status.jsonl').items()}
    for time_, run, part, revision in sorted(parts, reverse=True):
        key = f'{run}/{part}'
        if key not in cache:
            cache[key] = part_modules(run, part)
        for m, (package, r) in cache[key].items():
            if m not in module:
                module[m] = (package, r, key)
                sources.setdefault(key, {'revision': revision, 'time': time_})
    module = {m: module.get(m) or (m.split('.')[0], None, None) for m in names}
    ok = {m: bool(r and r['status'] == 'built' and r.get('compatible')) for m, (_, r, _) in module.items()}
    e2e = {}
    for m, imported in zip(names, imports):  # modules.txt lists every module after its imports
        e2e[m] = ok[m] and all(e2e[i] for i in imported)
    packages = {}
    for m, (package, r, source) in module.items():
        c = packages.setdefault(package, {'total': 0, 'built': 0, 'compatible': 0, 'e2e': 0, 'sources': {}})
        built = bool(r and r['status'] == 'built' and not r['onStandIns'])
        c['total'] += 1
        c['built'] += built
        c['compatible'] += built and ok[m]
        c['e2e'] += e2e[m]
        if source:
            c['sources'][source] = c['sources'].get(source, 0) + 1
    importers = {m: [] for m in names}
    for m, imported in zip(names, imports):
        for i in imported:
            importers[i].append(m)
    roots = []
    for root in (m for m in names if not ok[m]):
        seen, stack = {root}, [root]
        while stack:
            for n in importers[stack.pop()]:
                if n not in seen:
                    seen.add(n)
                    stack.append(n)
        package, r, source = module[root]
        imported = imports[names.index(root)]
        status = 'not built by any lane' if r is None else 'incompatible' if r['status'] == 'built' else r['status']
        reason = r and (r.get('firstDifference') if status == 'incompatible' else r.get('reason'))
        roots.append({'module': root, 'package': package, 'blocks': len(seen), 'ready': all(e2e[i] for i in imported),
                      'status': status, 'stage': r and r.get('stage'), 'reason': (reason or '').split('\n')[0][:200] or None,
                      'source': source})
    roots.sort(key=lambda x: (-x['blocks'], x['module']))
    return packages, sources, roots


def finished_runs():
    """(source, directory, reader) of every finished run on disk."""
    now = time.time()
    for d in sorted((SCRATCH / 'validate').iterdir()):
        if RUN.match(d.name) and (d / 'passes.txt').is_file() and (d / 'revision').is_file():
            yield 'validate', d, validation
    pending = text(SCRATCH / 'remote/deps-pending').strip()
    for d in sorted((SCRATCH / 'validate-deps').iterdir()):
        board = d / 'board.txt'
        if RUN.match(d.name) and board.is_file() and \
                ((d / 'finished').exists() or (str(d) != pending and now - board.stat().st_mtime > DAILY_DONE)):
            yield 'deps', d, deps
    for d in sorted((SCRATCH / 'lean-tests/runs').iterdir()):
        board = d / 'board.md'
        if RUN.match(d.name) and board.is_file() and \
                ((d / 'finished').exists() or now - board.stat().st_mtime > DAILY_DONE):
            yield 'tests', d, lean_tests
    for d in sorted((SCRATCH / 'ground-truth').iterdir()):
        if re.match(r'^\d{4}-[0-9a-f]{9}$', d.name) and (d / 'report.txt').is_file():
            yield 'wall', d, ground_truth


def atomic_write(path, content):
    tmp = path.with_name(f'.{path.name}.tmp')
    tmp.write_text(content)
    tmp.replace(path)


def main():
    HISTORY.parent.mkdir(parents=True, exist_ok=True)
    WEBROOT.mkdir(parents=True, exist_ok=True)
    with open(HISTORY.parent / '.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        records = [json.loads(l) for l in text(HISTORY).splitlines() if l.strip()]
        seen = {(r['source'], r['run']) for r in records}
        with open(HISTORY, 'a') as history:
            for source, d, read in finished_runs():
                if (source, d.name) in seen:
                    continue
                record = read(d)
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
                print(f'collected {source} {d.name}')
        records.sort(key=lambda r: (r['time'], r['source'], r['run']))
        # Aeneas end to end at the latest validation and the dependency parts completed so far, again as each validation
        # or completed part arrives.
        seen = {(r['source'], r['run']) for r in records}
        events = [(r['time'], 'validate', r) for r in records if r['source'] == 'validate']
        for d in (SCRATCH / 'validate-deps').iterdir():
            if RUN.match(d.name):
                events += [(c[0], 'part', c) for c in completed_parts(d)]
        events.sort(key=lambda e: (e[0], e[1], e[2]['run'] if e[1] == 'validate' else e[2][1:3]))
        cache, v, parts, latest = {}, None, [], None
        with open(HISTORY, 'a') as history:
            for when, kind, e in events:
                if kind == 'validate':
                    v, last = e, f'validate/{e["run"]}'
                else:
                    parts = [p for p in parts if p[1:3] != e[1:3]] + [e]
                    last = f'{e[1]}/{e[2]}'
                if v is None or not parts:
                    continue
                latest = (v, list(parts))
                run = f'{v["run"]}+{last}'
                if ('e2e', run) in seen:
                    continue
                packages, sources, _ = aeneas_e2e(v, parts, cache)
                record = {'source': 'e2e', 'run': run, 'time': when, 'validation': v['run'], 'revision': v['revision'],
                          'packages': packages, 'sources': sources}
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
                seen.add(('e2e', run))
                print(f'collected e2e {run}')
        if latest:
            v, parts = latest
            _, sources, roots = aeneas_e2e(v, parts, cache)
            atomic_write(WEBROOT / 'aeneas-e2e.json', json.dumps(
                {'validation': v['run'], 'revision': v['revision'], 'sources': sources, 'roots': roots}, indent=1) + '\n')
        records.sort(key=lambda r: (r['time'], r['source'], r['run']))
        data = {s: [r for r in records if r['source'] == s] for s in ('validate', 'deps', 'tests', 'wall', 'e2e')}
        # How far each source of the latest Aeneas end to end is behind main, so that a source that predates fixes on
        # main reads as such.
        head = git('rev-parse', 'origin/main')
        data['main'] = {'revision': head, 'commitTime': commit_time(head)}
        data['behind'] = {s['revision']: int(git('rev-list', '--count', f'{s["revision"]}..{head}'))
                          for r in data['e2e'][-1:] for s in r['sources'].values()}
        atomic_write(WEBROOT / 'data.json', json.dumps(data, sort_keys=True, separators=(',', ':')))
        atomic_write(WEBROOT / 'index.html', (HERE / 'index.html').read_text())


if __name__ == '__main__':
    main()
