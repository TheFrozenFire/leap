#!/usr/bin/env python3
"""closure-board.py PROJECT DEPS VALIDATION: PROJECT's whole import closure (its export's modules.txt and imports.txt in
verif-elab/PROJECT-env/modules), dependencies included, per package: the modules built on own imports, compatible with
stock, and the closure's total, each module's status from the part that builds its package from source (dependency
validation DEPS: core for Init and Std, lean for Lean, small for the libraries below Mathlib, mathlib for Mathlib's
modules; validation VALIDATION's file build for the project itself). A part builds on stock below its own layer, so
the board also counts the modules compatible end to end: compatible, with every module they import, directly or not,
compatible end to end. The failing roots are the modules that are not, while all their imports are; each is ranked by
the closure modules it keeps from compiling end to end (itself and every module that imports it, directly or not).
`closure-board.py PROJECT DEPS VALIDATION` prints the board; deps-board.py adds Aeneas's to the dependency board."""
from collections import Counter
import json
import os
from pathlib import Path
import sys

def board(project, deps, validation):
    """The board's lines."""
    out = []
    scratch = Path(os.environ.get('SCRATCH', Path.home() / 'code/leap-scratch'))
    export = scratch / f'verif-elab/{project}-env/modules'
    names = export.joinpath('modules.txt').read_text().splitlines()
    imports = [[int(t.rstrip('pam')) for t in line.split()] for line in export.joinpath('imports.txt').read_text().splitlines()]
    PROJECT_ROOTS = {'aeneas': ('Aeneas', 'AeneasMeta'), 'comppoly': ('CompPoly',), 'compstark': ('CompStark',)}[project]
    # Package, by a module's first name component, and the dependency part and package directory with its statuses.
    PACKAGES = {'Init': ('Init', 'core', 'init'), 'Std': ('Std', 'core', 'std'), 'Lean': ('Lean', 'lean', 'lean'),
                'Lake': ('Lean', 'lean', 'lean'), 'Batteries': ('Batteries', 'small', 'batteries'), 'Qq': ('Qq', 'small', 'Qq'),
                'Aesop': ('Aesop', 'small', 'aesop'), 'Plausible': ('Plausible', 'small', 'plausible'),
                'ProofWidgets': ('ProofWidgets', 'small', 'proofwidgets'), 'ImportGraph': ('ImportGraph', 'small', 'importGraph'),
                'LeanSearchClient': ('LeanSearchClient', 'small', 'LeanSearchClient'), 'Mathlib': ('Mathlib', 'mathlib', 'mathlib')}
    ORDER = ['Init', 'Std', 'Lean', 'Batteries', 'Qq', 'Aesop', 'Plausible', 'ProofWidgets', 'ImportGraph', 'LeanSearchClient',
             'Mathlib', PROJECT_ROOTS[0]]


    def rows(path):
        return {r['module']: r for r in map(json.loads, path.read_text().splitlines())} if path.is_file() else {}


    statuses, cache = {}, {}
    for m in names:
        head = m.split('.')[0]
        if head in PROJECT_ROOTS:
            package, path = PROJECT_ROOTS[0], validation / 'files' / project / 'status.jsonl'
        else:
            package, part, directory = PACKAGES[head]
            path = deps / part / 'packages' / directory / 'status.jsonl'
        if path not in cache:
            cache[path] = rows(path)
        statuses[m] = (package, cache[path].get(m))


    def built(row):
        return row is not None and row['status'] == 'built' and not row.get('onStandIns')


    def compatible(row):
        return built(row) and bool(row.get('compatible'))


    end = [False] * len(names)
    for i, m in enumerate(names):
        end[i] = compatible(statuses[m][1]) and all(end[j] for j in imports[i])
    importers = [[] for _ in names]
    for i, js in enumerate(imports):
        for j in js:
            importers[j].append(i)
    roots = []
    for i, m in enumerate(names):
        if not end[i] and all(end[j] for j in imports[i]):
            seen, todo = {i}, [i]
            while todo:
                for k in importers[todo.pop()]:
                    if k not in seen:
                        seen.add(k)
                        todo.append(k)
            roots.append((len(seen), m))
    total, own, good, through = Counter(), Counter(), Counter(), Counter()
    for i, m in enumerate(names):
        package, row = statuses[m]
        total[package] += 1
        own[package] += built(row)
        good[package] += compatible(row)
        through[package] += end[i]
    out.append(f'{PROJECT_ROOTS[0]} end to end: {sum(end)}/{len(names)} modules compatible end to end '
          f'(dependencies {deps.name}, {PROJECT_ROOTS[0]} {validation.name})')
    for package in ORDER:
        out.append(f'  {package}: {own[package]}/{total[package]} built on own imports, {good[package]} compatible, '
              f'{through[package]} end to end')
    out.append(f'  failing roots ({len(roots)}), by the closure modules each keeps from compiling end to end:')
    for blocked, m in sorted(roots, key=lambda r: (-r[0], r[1]))[:25]:
        package, row = statuses[m]
        why = 'not built by the dependency lane' if row is None else row.get('reason') or row.get('firstDifference') or row['status']
        out.append(f'    {blocked:5d}  {m} ({package}): {str(why).splitlines()[0][:140]}')
    return out


if __name__ == '__main__':
    print('\n'.join(board(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]))))
