#!/usr/bin/env python3
"""Lean 4.35's own tests (the piles README.md lists, of the pinned source ~/code/leap-scratch/lean4-src) through stock
Lean and through leap-elab.

`run.py prepare` makes the shared inputs, ~/code/leap-scratch/lean-tests/inputs (PREP): stock's results (each file once
under `perf stat`: exit, output, pass, instructions), and for the files stock passes, each file's import header built
by stock (stock's reference for the module: stock writes no .olean for a file with errors, and only our messages and
status are read) and stock's exports of Init, Std, Lean and those headers. They depend on the toolchain, the pinned
tests and the exporter (PREP/key.json), not on the commit; run it under shared-write. `run.py exports` makes only the
exports again, from the headers already in PREP (what `land` runs, under the same shared-write as the projects'
re-export, when the export identity changes).

`run.py build OUT K/N [PILE/NAME.lean...]` builds shard K of N of those files (of the files named, if any) with this
checkout's leap-elab into OUT/ours-K.jsonl: each file a project module `PILE.NAME` of a checkout of links to the test
files, in a `leap-elab build` of its own (Lean runs each file in a process of its own; tests declare the same names). Our output is Lean's rendering of our messages (an
info message's text alone, a warning or error as `printMessageEndPos` prints it, `FILE:LINE:COL[-LINE:COL]:
SEVERITY[(ERROR NAME)]: TEXT`), our exit status 1 when the build
failed the module or logged an error.

A test passes as Lean's test runner has it (the pile's run_test.sh): its output, with `?m.N` suffixes, reference URLs
and measurements normalized, equals FILE.out.expected (or is empty without one, or is not checked with
FILE.out.ignored), and the exit status is the pile's. Lean runs as the runner runs it, in the pile's directory, with
the runner's options; with `--root=..` for the piles in tests/, so the file is module `PILE.NAME` (private names follow
it). Ours is also scored ignoring end positions."""
import errno, json, os, re, shutil, signal, subprocess, sys, tempfile
from threading import Lock
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SCRATCH = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
SRC = SCRATCH / 'lean4-src'
TOOLCHAIN = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0'
LEAN, LIB = TOOLCHAIN / 'bin/lean', TOOLCHAIN / 'lib/lean'
# The test piles, as Lean's test suite registers them (tests/CMakeLists.txt's `add_test_pile`) and their run_test.sh
# runs them: each pile's directory in the source, the exit status its files expect, the options the runner gives them
# (stock gets them as `-D` flags, our build as the test checkout's Lake options, lakefile.toml), and whether the runner
# passes `--root=..`.
COMMON = {'printMessageEndPos': True, 'linter.all': False, 'Elab.inServer': True}
ELAB = {**COMMON, 'compiler.postponeCompile': False}
PILES = {
    'elab': ('tests/elab', 0, ELAB, True),
    'elab_fail': ('tests/elab_fail', 1, COMMON, True),
    'elab_bench': ('tests/elab_bench', 0, ELAB, True),
    # Run without `--root`: stock's module is the file's stem, ours `doc_examples.NAME`; their outputs show neither.
    'doc_examples': ('doc/examples', 0, {'linter.all': False}, False),
}
DIRS = {d: exit_ for d, (_, exit_, _, _) in PILES.items()}


def pile_dir(d):
    return SRC / PILES[d][0]


def flags(d):
    return [f'-D{k}={str(v).lower()}' for k, v in PILES[d][2].items()]


def lakefile():
    """The test checkout's lakefile.toml: a library per pile, with the runner's options for its files."""
    out = ['name = "leanTests"']
    for d, (_, _, opts, _) in PILES.items():
        # Bare dotted keys: Lake reads `linter.all` as the option's hierarchical name (a quoted key is one component).
        table = ', '.join(f'{k} = {str(v).lower()}' for k, v in opts.items())
        out += ['', '[[lean_lib]]', f'name = "{d}"', f'globs = ["{d}.+"]', f'leanOptions = {{{table}}}']
    return '\n'.join(out) + '\n'
# The directories of tests/ the lane leaves out, with the reason (README.md).
SKIPPED_DIRS = {
    'compile': 'runs each file\'s `main`, which the lane does not run yet',
    'compile_bench': 'runs each file\'s `main`, which the lane does not run yet',
    'docparse': 'runs a Lean program on each case, which the lane does not run yet',
    'pkg': 'Lake packages, which the lane does not build yet',
    'server': 'the language server', 'server_interactive': 'the language server',
    'lake': 'Lake\'s own test suite', 'misc': 'the `lean` executable\'s command line',
    'misc_dir': 'a native plugin, a C program on lean.h and the language server',
    'bench': 'benchmarks', 'lake_bench': 'benchmarks', 'misc_bench': 'benchmarks',
    'elabissues': 'not part of the test suite', 'ir': 'not part of the test suite', 'lean': 'not part of the test suite',
    'playground': 'not part of the test suite', 'simpperf': 'not part of the test suite',
}
BUILDS = 6
HEADER = re.compile(r'\s*(--.*)?$|\s*(module|prelude)\s*$|\s*(public\s+)?(meta\s+)?import\s')


def normalize(out):
    out = re.sub(r'(\?(\w|_\w+))\.[0-9]+', r'\1', out)
    out = re.sub(r'https://lean-lang\.org/doc/reference/(v?[0-9.]+(-rc[0-9]+)?|latest)', 'REFERENCE', out)
    out = re.sub(r'^measurement: (\S+) \S+( \S+)?$', r'measurement: \1 ...', out, flags=re.M)
    return out.replace('\r\n', '\n')


def expected(path):
    if Path(f'{path}.out.ignored').exists():
        return None
    p = Path(f'{path}.out.expected')
    return p.read_text().replace('\r\n', '\n') if p.exists() else ''


GUARD_FAILED = '❌️ Docstring on `#guard_msgs` does not match generated message:'


def without_kernel_diagnostics(text):
    """Guard text (messages joined by `---`) without the `[kernel] …` section of `set_option diagnostics` output, and
    without a `[diag] Diagnostics` message left empty by that."""
    # Our kernel checks by normalization by evaluation with memoized evaluation, so it cannot reproduce Lean's lazy-delta
    # unfold counts: this section is a deliberate deviation (the kernel's goal allows it); everything else is compared.
    kept = []
    for m in text.split('\n---\n'):
        lines = [l for l in m.split('\n') if not re.match(r'\s*\[kernel\] ', l)]
        if not (len(lines) == 2 and lines[0].endswith('[diag] Diagnostics') and 'diagnostics.threshold' in lines[1]):
            kept.append('\n'.join(lines))
    return '\n---\n'.join(kept).strip()


def kernel_only_guard_failure(body):
    """The messages a `#guard_msgs` failure (its message body, with Lean's line diff) re-logged, `severity: text` each,
    when expected and generated messages agree but for the kernel's diagnostics; None otherwise."""
    if not body.startswith(GUARD_FAILED):
        return None
    diff = body[len(GUARD_FAILED):].strip('\n').split('\n')
    if not all(l[:2] in ('- ', '+ ', '  ') or l in ('-', '+', '') for l in diff):
        return None
    want = '\n'.join(l[2:] for l in diff if l[:1] in ('-', ' '))
    got = '\n'.join(l[2:] for l in diff if l[:1] in ('+', ' '))
    if without_kernel_diagnostics(want) != without_kernel_diagnostics(got):
        return None
    return [m.strip() for m in got.split('\n---\n') if m.strip()]


def rendered(name, msgs):
    """Lean's console rendering of a module's messages (an info message's text alone, a warning or error as
    `FILE:LINE:COL[-ELINE:ECOL]: SEVERITY[(NAME)]: TEXT`), normalized; whether an error remains; and the number of
    `#guard_msgs` failures dropped (kernel_only_guard_failure)."""
    # Messages: a header line `LINE:COL[-ELINE:ECOL]: SEVERITY[(NAME)]: TEXT` and the lines up to the next header;
    # lines before any header (what the module printed) stay as they are.
    parsed = []
    for line in msgs:
        mm = re.match(r'(\d+):(\d+)((?:-\d+:\d+)?): (info|warning|error)((?:\([^)]*\))?): (.*)$', line, re.S)
        if mm:
            parsed.append(list(mm.groups()))
        elif parsed:
            parsed[-1][5] += '\n' + line
        else:
            parsed.append([None, None, None, None, None, line])
    # A `#guard_msgs` that fails only on the kernel's diagnostics passes: its failure and the messages it re-logged go.
    relogged, guards = [], 0
    for p in parsed:
        if p[3] == 'error' and (r := kernel_only_guard_failure(p[5])) is not None:
            relogged += r
            p[3], guards = 'dropped', guards + 1
    text, error = [], False
    for ln, col, end, sev, kind, body in parsed:
        if sev == 'dropped':
            continue
        # In a guard's text a message is `SEVERITY: TEXT`, a trace `trace: TEXT` (an info message here).
        key = next((k for k in (f'{sev}: {body.strip()}', f'trace: {body.strip()}' if sev == 'info' else None) if k in relogged), None)
        if key:
            relogged.remove(key)
            continue
        if sev is None:
            text.append(body + '\n')
            continue
        error |= sev == 'error'
        message = body if sev == 'info' else f'{name}.lean:{ln}:{col}{end}: {sev}{kind}: {body}'
        text.append(message if message.endswith('\n') else message + '\n')
    return normalize(''.join(text)), error, guards


def without_end_positions(out):
    return re.sub(r'^(\S+?:\d+:\d+)-\d+:\d+:', r'\1:', out, flags=re.M)


def selection(files):
    """(dir, name, skip reason or None) for each test file."""
    items = []
    for d in PILES:
        for f in sorted(pile_dir(d).glob('*.lean')):
            rel = f'{d}/{f.name}'
            if files and rel not in files:
                continue
            why = None
            if any(Path(f'{f}{x}').exists() for x in ('.no_test', '.before.sh', '.init.sh', '.after.sh')):
                why = 'needs a setup script of its own (or is excluded from testing)'
            elif '.' in f.stem:
                why = 'its name is no module name'
            else:
                imports = re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)$', f.read_text(errors='replace'), re.M)
                roots = {m.split('.')[0] for line in imports for m in line.split() if not m.startswith('--')}
                if roots - {'Init', 'Std', 'Lean'}:
                    why = 'imports modules outside Init, Std and Lean'
            items.append((d, f.stem, why))
    return items


def run_stock(item):
    d, name, _ = item
    stat = f'/tmp/lean-tests-stat-{d}-{name}'
    root = ['--root=..'] if PILES[d][3] else []
    r = subprocess.run(['perf', 'stat', '-e', 'instructions:u', '-x,', '-o', stat, str(LEAN), *root, *flags(d), f'{name}.lean'],
                       cwd=pile_dir(d), capture_output=True, timeout=900)
    out = normalize((r.stdout + r.stderr).decode(errors='replace'))
    instr = None
    try:
        for line in open(stat):
            if 'instructions' in line:
                instr = int(line.split(',')[0])
        os.remove(stat)
    except (OSError, ValueError):
        pass
    want = expected(pile_dir(d) / f'{name}.lean')
    ok = r.returncode == DIRS[d] and (want is None or out == want)
    return {'dir': d, 'name': name, 'exit': r.returncode, 'pass': ok, 'instructions': instr, 'output': out[:4000]}


def header(path):
    lines, block = [], False
    for line in path.read_text(errors='replace').splitlines():
        if block:
            lines.append(line)
            block = '-/' not in line
            continue
        if line.lstrip().startswith('/-') and not line.lstrip().startswith(('/--', '/-!')):
            lines.append(line)
            block = '-/' not in line
            continue
        if not HEADER.match(line):
            break
        lines.append(line)
    return '\n'.join(lines) + '\n'


def run(args, env, **kw):
    print('+', ' '.join(map(str, args[:6])), '…' if len(args) > 6 else '', flush=True)
    return subprocess.run(list(map(str, args)), env=env, check=True, **kw)


PREP = SCRATCH / 'lean-tests/inputs'


def prepare():
    """The shared inputs (PREP): the selection, stock's results, each stock-passing test's import header built by
    stock (stock's reference for the module: stock writes no .olean for a file with errors), one module importing them
    all (the exports are made of it; the tests' names like `1058` are no identifiers, so they are quoted), and the
    exports leap-elab builds on. They depend on the toolchain, the pinned tests and the exporter, not on the commit."""
    tmp = PREP.with_name('inputs.new')
    shutil.rmtree(tmp, ignore_errors=True)
    tmp.mkdir(parents=True)
    items = selection(set())
    (tmp / 'items.jsonl').write_text(''.join(json.dumps({'dir': d, 'name': n, 'skipped': w}) + '\n' for d, n, w in items))
    (tmp / 'skipped-dirs.json').write_text(json.dumps(SKIPPED_DIRS) + '\n')
    todo = [i for i in items if i[2] is None]
    print(f'{len(todo)} tests to run, {len(items) - len(todo)} skipped', flush=True)
    with ThreadPoolExecutor(os.cpu_count()) as ex:
        stock = list(ex.map(run_stock, todo))
    (tmp / 'stock.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in stock))
    passing = [(r['dir'], r['name']) for r in stock if r['pass']]
    print(f'stock passes {len(passing)} of {len(stock)}', flush=True)
    ph, phb, inputs = tmp / 'header', tmp / 'header-build', tmp / 'inputs'
    for d, name in passing:
        for base in (ph, phb):
            (base / d).mkdir(parents=True, exist_ok=True)
        (ph / d / f'{name}.lean').write_text(header(pile_dir(d) / f'{name}.lean'))
    env = dict(os.environ, LEAN_PATH=f'{phb}:{LIB}', PATH=f'{TOOLCHAIN / "bin"}:{os.environ["PATH"]}')

    def compile_header(dn):
        d, name = dn
        r = subprocess.run([str(LEAN), '-R', str(ph), '-o', str(phb / d / f'{name}.olean'), str(ph / d / f'{name}.lean')],
                           env=env, capture_output=True)
        return dn, r.returncode == 0
    with ThreadPoolExecutor(os.cpu_count()) as ex:
        built = dict(ex.map(compile_header, passing))
    modules = [f'{d}.{name}' for (d, name), ok in built.items() if ok]
    (tmp / 'header-failed.txt').write_text(''.join(f'{d}/{name}.lean\n' for (d, name), ok in built.items() if not ok))
    (ph / 'LeanTestsAll.lean').write_text(''.join(f'import «{d}».«{n}»\n' for d, n in (m.split('.', 1) for m in modules)))
    run([LEAN, '-R', ph, '-o', phb / 'LeanTestsAll.olean', ph / 'LeanTestsAll.lean'], env)
    make_exports(tmp)
    shutil.rmtree(PREP, ignore_errors=True)
    tmp.rename(PREP)


def make_exports(base):
    """BASE/inputs: stock's exports of Init, Std, Lean and the headers built in BASE/header-build (LeanTestsAll), as
    leap-elab builds on them (module records, stock metadata, parser export, kernel export), and BASE/key.json, the
    exporter trees they come from."""
    ph, phb, inputs = base / 'header', base / 'header-build', base / 'inputs'
    env = dict(os.environ, LEAN_PATH=f'{phb}:{LIB}', PATH=f'{TOOLCHAIN / "bin"}:{os.environ["PATH"]}')
    inputs.mkdir()
    exporter = ROOT / 'bench/term-elab/export/.lake/build/bin/leapexport'
    run([TOOLCHAIN / 'bin/lake', 'build', '-q'], env, cwd=ROOT / 'bench/term-elab/export')
    run([exporter, f'--modules={inputs / "modules"}', 'Lean', 'LeanTestsAll'], env)
    run([LEAN, '--run', ROOT / 'bench/term-elab/TermElab.lean', 'meta', inputs / 'meta', 'Lean', 'LeanTestsAll'], env)
    run([LEAN, '--run', ROOT / 'bench/file-build/ParseExport.lean', inputs / 'parse.jsonl', 'LeanTestsAll'], env)
    # The export names modules as Lean prints them (`elab.«1058»`), and leap-elab finds a module's files by that name:
    # stock's build of each gets links under it (build() links the sources likewise).
    for q in (inputs / 'modules/modules.txt').read_text().split():
        if '«' in q and not q.startswith('LeanTestsAll'):
            d, n = q.split('.', 1)
            plain = n.replace('«', '').replace('»', '')
            for f in (phb / d).glob(f'{plain}.*'):
                link = phb / d / (n + f.name[len(plain):])
                if not link.is_symlink():
                    link.symlink_to(f.name)
    tree = lambda p: subprocess.run(['git', '-C', str(ROOT), 'rev-parse', f'HEAD:{p}'], capture_output=True, text=True).stdout.strip()
    (base / 'key.json').unlink(missing_ok=True)
    (base / 'key.json').write_text(json.dumps({p: tree(p) for p in ('bench/term-elab/export', 'bench/term-elab/TermElab.lean',
                                                                     'bench/file-build/ParseExport.lean', 'bench/lean-tests/run.py')}) + '\n')


def exports():
    """PREP's exports made again with this checkout's exporters (make_exports), into a new directory renamed into
    place, its stock results and headers kept."""
    stage = PREP.with_name('exports.new')
    shutil.rmtree(stage, ignore_errors=True)
    stage.mkdir()
    for d in ('header', 'header-build'):
        (stage / d).symlink_to(PREP / d)
    make_exports(stage)
    shutil.rmtree(PREP / 'inputs')
    (stage / 'inputs').rename(PREP / 'inputs')
    (PREP / 'key.json').unlink(missing_ok=True)
    (stage / 'key.json').rename(PREP / 'key.json')
    shutil.rmtree(stage)


def shard_targets(prep, shard, shards, files=()):
    targets = [q for q in (prep / 'inputs/modules/modules.txt').read_text().split()
               if '.' in q and q.split('.')[0] in DIRS]
    if files:
        plain = {f.removesuffix('.lean').replace('/', '.', 1) for f in files}
        targets = [q for q in targets if q.replace('«', '').replace('»', '') in plain]
    return targets[shard::shards]


def save_result(checkpoints, i, row):
    # remote-run copies immutable numeric directories. The staging name stays outside its filter.
    dest = checkpoints / str(i)
    stage = checkpoints / 'pending'
    stage.mkdir(exist_ok=True)
    (stage / 'result.jsonl').write_text(json.dumps(row) + '\n')
    stage.rename(dest)


def checkpoint_rows(checkpoints, count):
    return {i: json.loads(path.read_text()) for i in range(count)
            if (path := checkpoints / str(i) / 'result.jsonl').is_file()}


def build(out, shard, shards, files):
    """Build a shard of stock-passing tests, each test in a build of its own."""
    out.mkdir(parents=True, exist_ok=True)
    targets = shard_targets(PREP, shard, shards, files)
    checkpoint_env = os.environ.get('LEAP_BUILD_CHECKPOINTS')
    checkpoints = Path(checkpoint_env) if checkpoint_env else None
    results = checkpoint_rows(checkpoints, len(targets)) if checkpoints else {}
    if results:
        print(f'Resuming shard {shard} with {len(results)} of {len(targets)} tests checkpointed', flush=True)
    # Daily jobs use a temporary directory so remote-run only transfers completed rows.
    temp = tempfile.TemporaryDirectory(dir=checkpoints.parent) if checkpoints else None
    work = Path(temp.name) if temp else out / f'work-{shard}'
    if not temp:
        shutil.rmtree(work, ignore_errors=True)
    try:
        build_shard(work, targets, checkpoints, results)
    finally:
        if temp:
            temp.cleanup()
    ours = [results[i] for i in range(len(targets))]
    if not checkpoints:
        (out / f'ours-{shard}.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in ours))
        shutil.rmtree(work)
    print(f'ours passes {sum(r["pass"] for r in ours)} of {len(ours)} ({sum(r["passIgnoringEndPos"] for r in ours)} ignoring end positions)', flush=True)


def memory_exhausted(target):
    d, name = target.replace('«', '').replace('»', '').split('.', 1)
    return {'dir': d, 'name': name, 'status': 'resource exhausted', 'stage': None, 'kind': None,
            'command': None, 'line': None, 'reason': 'out of memory', 'exit': None, 'pass': False,
            'passIgnoringEndPos': False, 'output': '', 'instructions': None}


def build_shard(work, targets, checkpoints, results):
    oom_retry = checkpoints is not None and os.environ.get('LEAP_TEST_OOM_RETRY') == '1'
    src, phb, inputs = work / 'src', PREP / 'header-build', PREP / 'inputs'
    src.mkdir(parents=True)
    for q in targets:
        d, n = q.split('.', 1)
        (src / d).mkdir(parents=True, exist_ok=True)
        (src / d / f'{n}.lean').symlink_to(pile_dir(d) / f'{n.replace("«", "").replace("»", "")}.lean')
    shutil.copy(PREP / 'header/LeanTestsAll.lean', src / 'LeanTestsAll.lean')
    (src / 'lakefile.toml').write_text(lakefile())
    env = dict(os.environ, LEAN_PATH=f'{phb}:{LIB}', PATH=f'{TOOLCHAIN / "bin"}:{os.environ["PATH"]}',
               LEAP_LEAN_PATH=f'{phb}:{LIB}:{ROOT / "elab/lean-meta/.lake/build/lib/lean"}')

    active = set()
    lock = Lock()
    stopping = False

    def stop_builds(signum, _):
        nonlocal stopping
        with lock:
            stopping = True
            for pid in active:
                try:
                    os.killpg(pid, signum)
                except ProcessLookupError:
                    pass
        raise SystemExit(128 + signum)

    if checkpoints:
        for sig in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
            signal.signal(sig, stop_builds)

    def run_build(args, log, cwd):
        if not checkpoints:
            try:
                return subprocess.run(args, env=env, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, timeout=900).returncode
            except subprocess.TimeoutExpired:
                return None
        with lock:
            if stopping:
                raise RuntimeError("shard stopped")
            child = subprocess.Popen(args, env=env, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, process_group=0)
            active.add(child.pid)
        try:
            return child.wait(timeout=900)
        except subprocess.TimeoutExpired:
            return None
        finally:
            with lock:
                # The native compiler may still have a linker child after a timeout or an OOM kill.
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                active.remove(child.pid)
            child.wait()

    def oom_kills():
        return next(line.split()[1] for line in Path('/proc/vmstat').read_text().splitlines()
                    if line.startswith('oom_kill '))

    def build_one(i):
        q, build = targets[i], work / f'build-{i}'
        logfile = build.with_suffix('.log')
        oom = oom_kills() if checkpoints else None
        with logfile.open('w') as log:
            status = run_build(
                # The tests import Lean core alone: the published set of Lean core's Init, Std, Lean and Lake.
                [str(ROOT / 'elab/target/release/leap-elab'), 'build', str(src), str(SCRATCH / 'deps/lean'), str(inputs / 'modules'),
                 str(inputs / 'meta'), str(inputs / 'parse.jsonl'), str(build), q], log,
                # In the test's directory, as Lean's test runner runs it: what a test reads by a relative path is there.
                pile_dir(q.replace('«', '').replace('»', '').split('.', 1)[0]))
        exhausted = False
        if checkpoints:
            log = logfile.read_text(errors='replace')
            if 'No space left on device' in log:
                raise OSError(errno.ENOSPC, f'No space left on device while building {q}')
            exhausted = status == -signal.SIGKILL or oom_kills() != oom
            if exhausted and not oom_retry:
                raise MemoryError(f'{q}: a process was killed while the test was building')
        d, name = q.replace('«', '').replace('»', '').split('.', 1)
        row, msgs = None, []
        if not exhausted and (build / 'status.jsonl').is_file():
            for candidate in map(json.loads, (build / 'status.jsonl').read_text().splitlines()):
                if candidate['module'].replace('«', '').replace('»', '') == f'{d}.{name}':
                    row = candidate
                    mf = build / f'{row["module"]}.messages'
                    msgs = mf.read_text().splitlines() if mf.is_file() else []
        shutil.rmtree(build, ignore_errors=True)
        if checkpoints:
            logfile.unlink()
        if exhausted:
            print(f'{q}: out of memory on the isolated retry', flush=True)
            return memory_exhausted(q)
        output, error, guards = rendered(name, msgs)
        if row is None:
            status = 'not built'
        elif row['status'] == 'failed' and not (guards and not error and row.get('kind') == 'Lean.guardMsgsCmd'):
            status, error = 'failed', True
        else:
            status = 'built' if row['status'] == 'failed' else row['status']
        exit_ = 1 if error else 0
        want = expected(pile_dir(d) / f'{name}.lean')
        ok = row is not None and exit_ == DIRS[d] and (want is None or output == want)
        ok_pos = row is not None and exit_ == DIRS[d] and (want is None or without_end_positions(output) == without_end_positions(want))
        return {'dir': d, 'name': name, 'status': status, 'stage': row and row.get('stage'), 'kind': row and row.get('kind'),
                'command': row and row.get('command'), 'line': row and row.get('line'), 'reason': row and row.get('reason'),
                'exit': exit_, 'pass': ok, 'passIgnoringEndPos': ok_pos, 'output': output[:4000],
                'instructions': row and (row.get('instructions') or {}).get('total')}

    pending = [i for i in range(len(targets)) if i not in results]
    # Three concurrent builds leave room for their native linkers and kernel checkers.
    # An OOM retry isolates tests so the VM's OOM counter identifies the affected test.
    workers = (1 if oom_retry else 3) if checkpoints else BUILDS
    batch = 2 * workers if checkpoints else max(1, len(pending))
    with ThreadPoolExecutor(workers) as ex:
        for start in range(0, len(pending), batch):
            error = None
            futures = {ex.submit(build_one, i): i for i in pending[start:start + batch]}
            for future in as_completed(futures):
                i = futures[future]
                try:
                    row = future.result()
                except (OSError, MemoryError) as exc:
                    if not checkpoints:
                        raise
                    if not isinstance(error, OSError):
                        error = exc
                    continue
                if checkpoints:
                    save_result(checkpoints, i, row)
                results[i] = row
                if len(results) % 250 == 0:
                    print(f'{len(results)} of {len(targets)} tests built', flush=True)
            if error:
                raise error


if __name__ == '__main__':
    if sys.argv[1] == 'prepare':
        prepare()
    elif sys.argv[1] == 'exports':
        exports()
    else:
        k, n = map(int, sys.argv[3].split('/'))
        try:
            build(Path(sys.argv[2]).resolve(), k, n, sys.argv[4:])
        except MemoryError as e:
            print(e, file=sys.stderr)
            sys.exit(128 + signal.SIGKILL)
