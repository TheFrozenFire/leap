"""Select a focused build's trusted stock imports, excluding every source module.

Usage: kernel_base.py MODULES SOURCE OUT TARGET...
The exporter reads OUT/kernel-roots.txt; OUT/kernel-imports.json records the boundary.
"""
import json
from pathlib import Path
import sys


def select_base(names, imports, owned, targets):
    if not targets or not set(targets) <= owned:
        raise ValueError('every target must have a source file')
    selected = set()
    todo = list(targets)
    while todo:
        i = todo.pop()
        if i not in selected:
            selected.add(i)
            todo.extend(j for j in imports[i] if j in owned)
    roots = sorted({j for i in selected for j in imports[i] if j not in owned})
    trusted = set()
    todo = roots.copy()
    while todo:
        i = todo.pop()
        if i not in trusted:
            trusted.add(i)
            todo.extend(imports[i])
    overlap = trusted & owned
    if overlap:
        raise ValueError('trusted imports reach source modules: ' + ', '.join(names[i] for i in sorted(overlap)))
    return {
        'sourceModules': [names[i] for i in sorted(owned)],
        'selectedSourceModules': [names[i] for i in sorted(selected)],
        'trustedDirectImports': [names[i] for i in roots],
        'trustedImportClosure': [names[i] for i in sorted(trusted)],
    }


def main():
    modules, source, out = map(Path, sys.argv[1:4])
    names = (modules / 'modules.txt').read_text().splitlines()
    imports = [[int(t.rstrip('pa')) for t in line.split()] for line in (modules / 'imports.txt').read_text().splitlines()]
    if len(imports) != len(names):
        raise ValueError('module and import row counts differ')
    owned = {i for i, n in enumerate(names) if (source / (n.replace('.', '/') + '.lean')).is_file()}
    manifest = select_base(names, imports, owned, [names.index(n) for n in sys.argv[4:]])
    out.mkdir(parents=True, exist_ok=True)
    (out / 'kernel-roots.txt').write_text(''.join(n + '\n' for n in manifest['trustedDirectImports']))
    (out / 'kernel-imports.json').write_text(json.dumps(manifest, indent=2) + '\n')


if __name__ == '__main__':
    main()
