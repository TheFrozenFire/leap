#!/usr/bin/env python3
"""board.py's counts; run with `python3 -m unittest discover -s bench/file-build`."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


class Board(unittest.TestCase):
    def board(self, records):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'project'
            out.mkdir()
            (out / 'status.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in records))
            baseline = Path(d) / 'baseline' / 'project'
            baseline.mkdir(parents=True)
            (baseline / 'baseline.jsonl').write_text(''.join(json.dumps(dict(module=r['module'], ok=True, instructions=6_000_000_000)) + '\n' for r in records))
            # The project's import graph, for stock's span: no module imports another.
            export = Path(d) / 'scratch/verif-elab/project-env/modules'
            export.mkdir(parents=True)
            modules = list(dict.fromkeys(r['module'] for r in records))
            (export / 'modules.txt').write_text(''.join(f'{m}\n' for m in modules))
            (export / 'imports.txt').write_text('\n' * len(modules))
            return subprocess.check_output(['python3', str(Path(__file__).with_name('board.py')), d, str(baseline.parent)],
                                           text=True, env=dict(os.environ, SCRATCH=str(Path(d) / 'scratch')))

    def built(self, **fields):
        r = dict(module='M', status='built', compatible=True, onStandIns=False,
                 instructions=dict.fromkeys(('load', 'parse', 'elaborate', 'compile', 'check', 'write'), 1))
        r.update(fields)
        return r

    def test_own_import_builds(self):
        text = self.board([self.built(), self.built(compatible=False), self.built()])
        self.assertIn('| built on own imports | 3 |', text)
        self.assertIn('| of those, compatible with stock | 2 |', text)

    def test_standins_are_not_own_import_builds(self):
        text = self.board([self.built(), self.built(onStandIns=True)])
        self.assertIn('| built on own imports | 1 |', text)
        self.assertIn('| measured on stand-ins (not ours) | 1 |', text)
        self.assertIn('| of those, compatible with stock | 1 |', text)

    def test_speed_includes_compilation_and_excludes_comparison(self):
        costs = dict(load=0, parse=0, elaborate=1_000_000_000, compile=3_000_000_000,
                     check=0, write=0, compare=9_000_000_000, total=13_000_000_000)
        text = self.board([self.built(instructions=costs)])
        self.assertIn('| compile | 3.00 |', text)
        self.assertIn('| geomean of stock over ours | 1.5x |', text)
        self.assertIn('| stock 8-core span (G) | 6.00 |', text)


if __name__ == '__main__':
    unittest.main()
