"""Stand-in blocker weights follow imports across dependency package boundaries."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest


class Causes(unittest.TestCase):
    def test_cross_package_blocker_chain(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            rows = {
                'batteries': [{'module': 'Batteries.A', 'status': 'failed',
                               'standIn': 'unknown constant Missing.eq_1'}],
                'mathlib': [{'module': 'Mathlib.B', 'status': 'blocked', 'by': 'Batteries.A'},
                            {'module': 'Mathlib.C', 'status': 'blocked', 'by': 'Mathlib.B'}],
                'comppoly': [{'module': 'CompPoly.D', 'status': 'blocked', 'by': 'Mathlib.C'}],
            }
            for package, records in rows.items():
                target = out / 'packages' / package
                target.mkdir(parents=True)
                (target / 'status.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in records))
            text = subprocess.check_output(['python3', str(Path(__file__).with_name('standin_causes.py')), str(out)], text=True)
            self.assertIn('| equation lemma (eq_N, eq_def) | 1 | 4 |', text)
            self.assertIn('batteries: Batteries.A (blocks 3)', text)
