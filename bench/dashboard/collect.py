#!/usr/bin/env python3
"""collect.py: the progress dashboard's collector. Scans the finished runs of the validation lane
(~/code/leap-scratch/validate, with its full builds' wall times against stock's in stock-wall), the dependency lane
(validate-deps), the Lean test suite (lean-tests/runs) and the 8-CPU wall-time ground truth (ground-truth), appends one record per run not yet collected to the append-only history
~/sites/leap/data/history.ndjson, and regenerates the page from the whole history into the web root
~/sites/leap/current (index.html beside this script, and data.json). Every lane runs it at its end; a first run
backfills every finished run on disk. Reads nothing but those directories' boards and outputs."""
import fcntl, json, re, statistics, subprocess, sys, time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import span
closure_board = __import__('closure-board')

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
    cycles(out, result)
    return result


def cycles(out, files):
    """Each project's 8-core span in cycles (user plus kernel), leap's build in lanes from its trace.jsonl and stock's
    from its baseline rows, into FILES[P]['spanCycles'] and ['stockSpanCycles'] (G), each where every unit has cycles
    and, for leap, the build's counters were not time-shared (memory.json's countersTimeShared)."""
    for p in PROJECTS:
        d = out / 'files' / p
        records = [json.loads(line) for line in text(d / 'trace.jsonl').splitlines() if line.strip()]
        if records and all(span.CYCLES(r) is not None for r in records) \
                and not json.loads(text(d / 'memory.json') or '{}').get('countersTimeShared'):
            files.setdefault(p, {})['spanCycles'] = span.span(span.in_lanes(span.trace(records, span.CYCLES))) / 1e9
        baseline = SCRATCH / 'baseline-run/out' / p / 'baseline.jsonl'
        rows = [json.loads(line) for line in text(baseline).splitlines()]
        if rows and all(span.CYCLES(r) is not None for r in rows):
            files.setdefault(p, {})['stockSpanCycles'] = span.span(span.stock_trace(
                baseline, SCRATCH / f'verif-elab/{p}-env/modules', span.CYCLES)) / 1e9


def kernel_check(out):
    """Per project, our kernel check (the check stage) against stock's kernel replaying the same module
    (file-build/stock-kernel.sh in baseline-run/kernel), summed over the modules built on own imports and compatible
    whose replay stock's kernel accepted."""
    result = {}
    for p in PROJECTS:
        stock = {r['module']: r['instructions'] for line in text(SCRATCH / 'baseline-run/kernel' / f'{p}.jsonl').splitlines()
                 for r in (json.loads(line),) if r['ok']}
        ours = [(r['instructions']['check'], stock[r['module']]) for line in text(out / 'files' / p / 'status.jsonl').splitlines()
                for r in (json.loads(line),) if r['status'] == 'built' and r.get('compatible') and not r['onStandIns']
                and r['module'] in stock]
        if ours:
            result[p] = {'ours': sum(o for o, _ in ours), 'stock': sum(s for _, s in ours), 'modules': len(ours)}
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
        'files': files_board(out), 'kernel': kernel_check(out), 'term': term_board(out), 'verification': verif_board(out), 'guards': guards(out, sha),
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


def validation_wall(out):
    """A validation's full-project builds on 8 CPUs (files-P's wall.json, with its lanes, machine and the native code it
    compiled), against
    stock's wall time on the same CPU model and VM type (stock-wall/MACHINE/P.json), with both 8-core spans."""
    sha = text(out / 'revision').strip()
    board = files_board(out)
    projects = {}
    for p in PROJECTS:
        wall = text(out / 'files' / p / 'wall.json')
        if not wall:
            continue
        w = json.loads(wall)
        r = {'oursWall': w['wall'], 'lanes': w['lanes'], 'nativeCompiledG': w['nativeCompiledG'], 'machine': w.get('machine')}
        stock = text(SCRATCH / 'stock-wall' / str(w.get('machine')) / f'{p}.json')
        if stock:
            r['stockWall'] = json.loads(stock)['wall']
        for key, field in (('oursSpan', 'span'), ('stockSpan', 'stockSpan')):
            if field in board.get(p, {}):
                r[key] = board[p][field]
        projects[p] = r
    return {'source': 'wall', 'run': out.name, 'time': iso(out / 'passes.txt'), 'revision': sha,
            'commitTime': commit_time(sha), 'projects': projects}


KERNEL_PROOF = 'origin/kernel-proof'
OPEN_INPUTS = 'kernel/verification/notes/OPEN-INPUTS.md'
PROOF = 'kernel/verification/aeneas/lean/Proof/'
GENERATED = ('kernel/verification/aeneas/lean/Kernel/Funs.lean', 'kernel/verification/aeneas/lean/Kernel/Types.lean')


class Blobs:
    """Blob contents from one `git cat-file --batch`, each blob's line count computed once."""
    def __init__(self):
        self.proc = subprocess.Popen(['git', '-C', str(REPO), 'cat-file', '--batch'], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE)
        self.lines = {}

    def read(self, sha):
        self.proc.stdin.write(sha.encode() + b'\n')
        self.proc.stdin.flush()
        size = int(self.proc.stdout.readline().split()[2])
        data = self.proc.stdout.read(size)
        self.proc.stdout.read(1)
        return data

    def count(self, sha):
        if sha not in self.lines:
            self.lines[sha] = self.read(sha).count(b'\n')
        return self.lines[sha]


def open_premises(text_):
    """The open premises of OPEN-INPUTS.md: the non-empty lines of its ```text blocks."""
    count, inside = 0, False
    for line in text_.splitlines():
        if line.startswith('```text'):
            inside = True
        elif line.startswith('```'):
            inside = False
        elif inside and line.strip():
            count += 1
    return count


def kernel_proof_records(seen):
    """One record per first-parent commit of the kernel proof's branch not in SEEN: its open premises, and the lines of
    its Lean proof (Proof/**/*.lean) and of the generated Kernel/Funs.lean and Kernel/Types.lean."""
    log = subprocess.run(['git', '-C', str(REPO), 'log', '--first-parent', '--reverse', '--format=%H %cI', KERNEL_PROOF],
                         capture_output=True, text=True, check=True).stdout.split('\n')
    blobs = None
    for line in filter(None, log):
        sha, when = line.split()
        if ('kernel', sha) in seen:
            continue
        blobs = blobs or Blobs()
        tree = subprocess.run(['git', '-C', str(REPO), 'ls-tree', '-r', sha, '--', 'kernel/verification'],
                              capture_output=True, text=True, check=True).stdout.splitlines()
        files = {path: blob for entry in tree for meta, path in (entry.split('\t', 1),) for blob in (meta.split()[2],)}
        yield {'source': 'kernel', 'run': sha, 'time': datetime.fromisoformat(when).astimezone(timezone.utc).isoformat(),
               'revision': sha,
               'openPremises': open_premises(blobs.read(files[OPEN_INPUTS]).decode()) if OPEN_INPUTS in files else None,
               'proofLines': sum(blobs.count(b) for f, b in files.items() if f.startswith(PROOF) and f.endswith('.lean')),
               'generatedLines': sum(blobs.count(files[f]) for f in GENERATED if f in files)}


def finished_runs():
    """(source, directory, reader) of every finished run on disk."""
    now = time.time()
    for d in sorted((SCRATCH / 'validate').iterdir()):
        if RUN.match(d.name) and (d / 'passes.txt').is_file() and (d / 'revision').is_file():
            yield 'validate', d, validation
            if any((d / 'files').glob('*/wall.json')):
                yield 'wall', d, validation_wall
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
            for record in kernel_proof_records(seen):
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
        records.sort(key=lambda r: (r['time'], r['source'], r['run']))
        # Aeneas end to end (closure-board.py) at the newest validation and dependency parts on disk, again as each
        # validation or completed part arrives.
        seen = {(r['source'], r['run']) for r in records}
        events = sorted([(v[0], 'validate', v) for v in closure_board.validations('aeneas')] +
                        [(p[0], 'part', p) for p in closure_board.completed_parts()])
        cache, validation, parts, latest = {}, None, [], None
        with open(HISTORY, 'a') as history:
            for when, kind, e in events:
                if kind == 'validate':
                    validation, last = e, f'validate/{e[1]}'
                else:
                    parts = [p for p in parts if p[1:3] != e[1:3]] + [e]
                    last = f'{e[1]}/{e[2]}'
                if validation is None or not parts:
                    continue
                latest = (validation, list(parts))
                run = f'{validation[1]}+{last}'
                if ('e2e', run) in seen:
                    continue
                c = closure_board.closure('aeneas', validation, parts, cache)
                record = {'source': 'e2e', 'run': run, 'time': when, 'validation': c['validation'],
                          'revision': c['revision'], 'packages': c['packages'], 'sources': c['sources']}
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
                seen.add(('e2e', run))
                print(f'collected e2e {run}')
        if latest:
            c = closure_board.closure('aeneas', *latest, cache)
            atomic_write(WEBROOT / 'aeneas-e2e.json', json.dumps(
                {k: c[k] for k in ('validation', 'revision', 'sources', 'roots')}, indent=1) + '\n')
        records.sort(key=lambda r: (r['time'], r['source'], r['run']))
        data = {s: [r for r in records if r['source'] == s] for s in ('validate', 'deps', 'tests', 'wall', 'e2e', 'kernel')}
        atomic_write(WEBROOT / 'data.json', json.dumps(data, sort_keys=True, separators=(',', ':')))
        atomic_write(WEBROOT / 'index.html', (HERE / 'index.html').read_text())


if __name__ == '__main__':
    main()
