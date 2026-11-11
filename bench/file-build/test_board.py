#!/usr/bin/env python3
"""board.py's counts; run with `python3 -m unittest discover -s bench/file-build`."""
import json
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
            return subprocess.check_output(['python3', str(Path(__file__).with_name('board.py')), d], text=True)

    def built(self, **fields):
        r = dict(module='M', status='built', equivalent=True, renamed=0, compatible=True, onStandIns=False,
                 instructions=dict.fromkeys(('load', 'parse', 'elaborate', 'check', 'write'), 1))
        r.update(fields)
        return r

    def test_own_import_builds(self):
        text = self.board([self.built(), self.built(equivalent=False, compatible=False), self.built(renamed=2)])
        self.assertIn('| built on own imports | 3 |', text)
        self.assertIn('| of those, public interface compatible with stock | 2 |', text)
        self.assertIn('| built and equal to stock exactly | 1 |', text)
        self.assertIn('| built and equal to stock up to hygienic names | 1 |', text)

    def test_standins_are_not_own_import_builds(self):
        text = self.board([self.built(), self.built(onStandIns=True)])
        self.assertIn('| built on own imports | 1 |', text)
        self.assertIn('| measured on stand-ins (not ours) | 1 |', text)
        self.assertIn('| of those, public interface compatible with stock | 1 |', text)


if __name__ == '__main__':
    unittest.main()
