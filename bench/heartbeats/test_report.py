"""The heartbeat report's task policy: leap-rows.py names each command's policy from its profile lines, and report.py
joins only the rows of stock's side's, and names the modules the synchronous pass lacks
(`python3 -m unittest bench/heartbeats/test_report.py`)."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import report  # noqa: E402


def line(phase, module, k, beats, elab_async, status=''):
    return (f'command profile: {10 + k}.{0 if phase == "begin" else 5:09d} {phase} {module}:{k + 1}:{k} instructions 1 '
            f'raw 1 heartbeats {beats} meta_ir 0 meta_native 0 unit_store 0 addr_uses 0 elab_async {elab_async}'
            + (f' status {status}' if status else ''))


class TaskPolicyTest(unittest.TestCase):
    def test_rows_name_their_policy_and_the_join_rejects_the_others(self):
        with tempfile.TemporaryDirectory() as d:
            log = Path(d) / 'build.log'
            log.write_text('\n'.join([
                line('begin', 'M', 0, 100, 'false'), line('end', 'M', 0, 250, 'false', 'ok'),
                line('begin', 'M', 1, 250, 'true'), line('end', 'M', 1, 300, 'true', 'ok'),
                line('begin', 'M', 2, 300, 'false'), line('end', 'M', 2, 310, 'true', 'ok'),
            ]) + '\n')
            out = subprocess.run([sys.executable, '-B', str(HERE / 'leap-rows.py'), d], capture_output=True, text=True,
                                 check=True).stdout
            rows_file = Path(d) / 'rows.tsv'
            rows_file.write_text(out)
            rows = report.leap_rows(rows_file)
        self.assertEqual(rows[('M', 0)], (1, 150, 'ok', 'sync'))
        self.assertEqual(rows[('M', 1)], (2, 50, 'ok', 'async'))
        self.assertEqual(rows[('M', 2)], (3, 10, 'ok', 'mixed'))
        kept, mismatched = report.synchronous(rows)
        self.assertEqual(list(kept), [('M', 0)])
        self.assertEqual(mismatched, [('M', 1), ('M', 2)])

    def test_modules_the_synchronous_pass_lacks_are_named(self):
        profiled = {('A', 0): None, ('A', 1): None, ('B', 0): None, ('Dep', 0): None}
        self.assertEqual(report.uncovered(profiled, {('A', 0): None}, {'A', 'B'}), ['B'])
        self.assertEqual(report.uncovered(profiled, {}, {'A', 'B'}), ['A', 'B'])
        self.assertEqual(report.uncovered(profiled, {('A', 1): None, ('B', 0): None}, {'A', 'B'}), [])

    def test_a_profile_line_without_its_policy_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / 'build.log').write_text(line('begin', 'M', 0, 1, 'false').replace(' elab_async false', '') + '\n')
            r = subprocess.run([sys.executable, '-B', str(HERE / 'leap-rows.py'), d], capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn('not understood', r.stderr)


if __name__ == '__main__':
    unittest.main()
