#!/usr/bin/env python3
"""Print the module writer identity expected by a revision or carried by a published generation."""
import argparse
from pathlib import Path
import re
import subprocess

REPO = Path(__file__).resolve().parents[2]
WRITER = 'bench/term-elab/export/LeapExport'


def revision(rev):
    if not subprocess.check_output(['git', '-C', REPO, 'ls-tree', rev, f'{WRITER}/Binary.lean']):
        return 'no-module-binary'

    def source(file):
        return subprocess.check_output(['git', '-C', REPO, 'show', f'{rev}:{WRITER}/{file}.lean'])

    # Same byte stream and FNV-1a as moduleFormat in the exporter's Main.lean.
    value = 0xcbf29ce484222325
    for byte in source('Basic') + b'\0' + source('Binary'):
        value = ((value ^ byte) * 0x100000001b3) & 0xffffffffffffffff
    return f'fnv64-{value}'


def published(root):
    first = None
    for project in ('mathlib', 'comppoly', 'compstark', 'aeneas'):
        export = 'term-elab/mathlib-modules' if project == 'mathlib' else f'verif-elab/{project}-env/modules'
        for directory in [export, f'snap/{project}']:
            path = root / directory / 'export-format'
            data = path.read_bytes()
            if not re.fullmatch(rb'fnv64-(0|[1-9][0-9]{0,19})\n', data):
                raise ValueError(f'{path}: invalid export format')
            identity = data.decode().strip()
            if first is None:
                first = identity
            elif first != identity:
                raise ValueError(f'{path}: {identity} differs from {first}')
    return first


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('rev').add_argument('revision')
    commands.add_parser('published').add_argument('root', type=Path)
    args = parser.parse_args()
    try:
        print(revision(args.revision) if args.command == 'rev' else published(args.root))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'{error}\n')
