#!/usr/bin/env python3
"""fixture-stock.py REQUESTS OUT: stock Lean 4.35's exports of checkpoint fixture modules (elab/tests/checkpoints.rs),
the references fixture builds are compared with. REQUESTS holds the JSON lines the suite writes with
LEAP_FIXTURE_STOCK_REQUESTS set (a key, the pinned project, the fixture modules in import order with their sources);
each key not yet in OUT is made into OUT/KEY, written whole or not at all. A key's modules are compiled by stock Lean in
order, each as that module of the project's pinned environment (verif-elab/PROJECT-env) on the stock oleans of the ones
before it; then the module exporter (leapexport), the stock metadata exporter (TermElab.lean meta) and the parser export
(ParseExport.lean) write, per module, MODULE.bin, MODULE.jsonl, MODULE.visibility.json (its visibility.jsonl row) and
MODULE.parser.json (its parser-extension entries). A module stock Lean rejects (its compile fails) ends the key with
MODULE.rejected, stock's messages, in place of its export. Runs where stock Lean is installed: a VM, not the host."""
import json, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
SCRATCH = Path.home() / 'code/leap-scratch'
LEAN = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean'
EXPORTER = REPO / 'bench/term-elab/export'


def make(request, out):
    key, project, modules = request['key'], request['project'], request['modules']
    with tempfile.TemporaryDirectory(prefix='fixture-stock.') as tmp:
        tmp = Path(tmp)
        lean_path = f"{tmp / 'olean'}:{(SCRATCH / f'verif-elab/{project}-env/lean-path.txt').read_text().strip()}"
        env = dict(os.environ, LEAN_PATH=lean_path)
        names = [m for m, _ in modules]
        result = tmp / 'out'
        result.mkdir()
        for module, source in modules:
            path = module.replace('.', '/')
            src, olean = tmp / 'src' / f'{path}.lean', tmp / 'olean' / path
            src.parent.mkdir(parents=True, exist_ok=True)
            olean.parent.mkdir(parents=True, exist_ok=True)
            src.write_text(source)
            r = subprocess.run([LEAN, '-R', tmp / 'src', '-o', f'{olean}.olean', '-i', f'{olean}.ilean', src], env=env,
                               capture_output=True, text=True)
            if r.returncode != 0:
                (result / f'{module}.rejected').write_text('\n'.join((r.stdout + r.stderr).splitlines()[-40:]) + '\n')
                publish(result, out, key)
                print(f'fixture-stock: {key} ({project}: stock rejects {module})', flush=True)
                return
        subprocess.run([EXPORTER / '.lake/build/bin/leapexport', f"--modules={tmp / 'export'}", *names, '--', *names], env=env, check=True)
        subprocess.run([LEAN, '--run', REPO / 'bench/term-elab/TermElab.lean', 'meta', tmp / 'meta', *names, '--', *names], env=env, check=True)
        subprocess.run([LEAN, '--run', HERE / 'ParseExport.lean', tmp / 'parse.jsonl', *names], env=env, check=True)
        order = (tmp / 'export/modules.txt').read_text().splitlines()
        visibility = (tmp / 'export/visibility.jsonl').read_text().splitlines()
        parse = {'.'.join(map(str, row['module'])): row['entries']
                 for row in map(json.loads, (tmp / 'parse.jsonl').read_text().splitlines()[1:])}
        for module in names:
            k = order.index(module)
            shutil.copy(tmp / 'export' / f'{k}.bin', result / f'{module}.bin')
            shutil.copy(tmp / 'meta' / f'{k}.jsonl', result / f'{module}.jsonl')
            (result / f'{module}.visibility.json').write_text(visibility[k] + '\n')
            (result / f'{module}.parser.json').write_text(json.dumps(parse[module]) + '\n')
        publish(result, out, key)
    print(f'fixture-stock: {key} ({project}: {" ".join(names)})', flush=True)


def publish(result, out, key):
    """Move the made RESULT to OUT/KEY in one rename."""
    staged = out / f'.{key}.tmp'
    shutil.rmtree(staged, ignore_errors=True)
    shutil.move(result, staged)
    staged.rename(out / key)


def main():
    requests, out = Path(sys.argv[1]), Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    todo = {}
    for line in requests.read_text().splitlines():
        r = json.loads(line)
        if not (out / r['key']).is_dir():
            todo.setdefault(r['key'], r)
    if not todo:
        return
    subprocess.run(['lake', 'build', '-q', 'leapexport'], cwd=EXPORTER, check=True)
    # An export loads the module's import closure: about 4 GB each.
    available = next(int(l.split()[1]) for l in open('/proc/meminfo') if l.startswith('MemAvailable:')) // (1 << 20)
    with ThreadPoolExecutor(max(1, min(8, available // 6))) as pool:
        for f in [pool.submit(make, r, out) for r in todo.values()]:
            f.result()


if __name__ == '__main__':
    main()
