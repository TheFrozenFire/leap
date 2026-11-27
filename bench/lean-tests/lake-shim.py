#!/usr/bin/env python3
"""lake-shim.py: `lake` for a Lean package test (tests/pkg) run through leap: run.py puts it first on the test script's
PATH as `lake`, so that the package's run_test.sh builds and runs the package with leap and checks the results as it
checks Lake's.

- `lake build [TARGET...]`: the targets' modules (the root package's default targets when none is named), as Lake
  resolves them (`leap-lake-options targets`), built by one `leap-elab build` of the package over the package's stock
  export; each module's messages printed as Lake prints them (`SEVERITY: ./FILE:LINE:COL: TEXT`), the exit status 1
  when a module failed or logged an error. An executable target also gets its file, which runs `lake-shim run-main ROOT`
  with its arguments.
- `lake exe NAME [ARG...]`: executable NAME's root built and its program run with ARG... (`--run-main`): its output and
  exit status.
- `lake lean FILE`: FILE's module built, its messages printed.

The environment run.py sets: LEAP_SHIM_ELAB (leap-elab), LEAP_SHIM_DEPS (the dependency set), LEAP_SHIM_EXPORT (the
package's stock export: modules, meta, parse.jsonl), LEAP_SHIM_RESOLVER (leap-lake-options), LEAP_SHIM_PREFIX (the
toolchain's installation) and the builds' LEAN_PATH and LEAP_LEAN_PATH."""
import json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

env = os.environ
SELF = Path(__file__).resolve()
HEADER = re.compile(r'(\d+):(\d+)(?:-\d+:\d+)?: (info|warning|error)(?:\([^)]*\))?: (.*)$', re.S)


def resolve(targets):
    out = subprocess.run([env['LEAP_SHIM_RESOLVER'], 'targets', env['LEAP_SHIM_PREFIX'], *targets],
                         capture_output=True, text=True)
    if out.returncode != 0:
        sys.stderr.write(out.stderr + out.stdout)
        sys.exit(1)
    return json.loads(out.stdout)


def module_file(module):
    return './' + module.replace('.', '/') + '.lean'


def build(modules, run_main=None):
    """A leap build of `modules` (the first one's program run with `run_main`'s arguments): the build's directory."""
    out = Path(tempfile.mkdtemp(prefix='lake-shim-'))
    export = Path(env['LEAP_SHIM_EXPORT'])
    args = [env['LEAP_SHIM_ELAB'], 'build', str(Path.cwd()), env['LEAP_SHIM_DEPS'], str(export / 'modules'),
            str(export / 'meta'), str(export / 'parse.jsonl'), str(out), '--header-references', *modules]
    if run_main is not None:
        args += ['--run-main', *run_main]
    with (out / 'build.log').open('w') as log:
        status = subprocess.run(args, stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL).returncode
    if status != 0 and not (out / 'status.jsonl').is_file():
        sys.stderr.write((out / 'build.log').read_text(errors='replace')[-2000:])
    return out


def report(out, modules):
    """Print the modules' messages as Lake does: whether one failed or logged an error."""
    rows = {}
    if (out / 'status.jsonl').is_file():
        rows = {r['module'].replace('«', '').replace('»', ''): r for r in map(json.loads, (out / 'status.jsonl').read_text().splitlines())}
    failed = False
    for m in modules:
        row = rows.get(m)
        mf = out / f'{m}.messages'
        for line in (mf.read_text(errors='replace').splitlines() if mf.is_file() else []):
            h = HEADER.match(line)
            if h:
                ln, col, sev, text = h.groups()
                failed |= sev == 'error'
                print(f'{sev}: {module_file(m)}:{ln}:{col}: {text}')
            else:
                print(line)
        if row is None:
            print(f'error: {m}: not built')
            failed = True
        elif row['status'] == 'failed':
            if row.get('stage') != 'elaborate' or not mf.is_file():
                print(f'error: {m}: {row.get("reason")}')
            failed = True
    return failed


def program_exit(out, root):
    """The program's output printed and its exit status (`--run-main`)."""
    run, exit_file = out / f'{root}.run', out / f'{root}.run-exit'
    if run.is_file():
        sys.stdout.write(run.read_text(errors='replace'))
    code = exit_file.read_text().strip() if exit_file.is_file() else ''
    if code.lstrip('-').isdigit():
        return int(code)
    # The runtime trapped (`trap: MESSAGE`), or the program did not run.
    sys.stderr.write(f'lake-shim: {root}: {code or "the program did not run"}\n')
    return 1


def main(argv):
    if not argv:
        sys.exit('lake-shim: a command expected')
    cmd, rest = argv[0], argv[1:]
    if cmd == 'build':
        targets = [a for a in rest if not a.startswith('-')]
        resolved = resolve(targets)
        modules = list(dict.fromkeys(m for t in resolved for m in t['modules']))
        out = build(modules)
        failed = report(out, modules)
        for t in resolved:
            if t['exe'] and not failed:
                exe = Path(t['exe']['file'])
                exe.parent.mkdir(parents=True, exist_ok=True)
                exe.write_text(f'#!/bin/sh\nexec {sys.executable} {SELF} run-main {t["exe"]["root"]} "$@"\n')
                exe.chmod(0o755)
        shutil.rmtree(out, ignore_errors=True)
        sys.exit(1 if failed else 0)
    if cmd == 'exe':
        if not rest:
            sys.exit('lake-shim: an executable name expected')
        resolved = resolve([rest[0]])
        if not resolved[0]['exe']:
            sys.exit(f'lake-shim: `{rest[0]}` is not an executable')
        root = resolved[0]['exe']['root']
        main(['run-main', root, *rest[1:]])
    if cmd == 'run-main':
        root, args = rest[0], rest[1:]
        out = build([root], args)
        if report(out, [root]):
            shutil.rmtree(out, ignore_errors=True)
            sys.exit(1)
        code = program_exit(out, root)
        shutil.rmtree(out, ignore_errors=True)
        sys.exit(code)
    if cmd == 'lean':
        file = Path(rest[0])
        module = '.'.join(file.with_suffix('').parts)
        out = build([module])
        failed = report(out, [module])
        shutil.rmtree(out, ignore_errors=True)
        sys.exit(1 if failed else 0)
    sys.exit(f'lake-shim: `lake {cmd}` is not supported')


if __name__ == '__main__':
    main(sys.argv[1:])
