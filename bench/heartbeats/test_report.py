"""The heartbeat report's task policy: leap-rows.py names each command's policy from its profile lines, and report.py
joins only the rows of stock's side's, and names the commands the synchronous pass lacks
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

    def test_commands_the_synchronous_pass_lacks_are_named(self):
        profiled = {('A', 0): (1, 5, 'ok', 'async'), ('A', 1): (2, 5, 'ok', 'async'), ('B', 0): (1, 5, 'ok', 'async'),
                    ('Dep', 0): (1, 5, 'ok', 'async')}
        sync = {('A', 0): (1, 9, 'ok', 'sync'), ('A', 1): (2, 9, 'ok', 'sync'), ('B', 0): (1, 9, 'ok', 'sync')}
        modules = {'A', 'B'}
        self.assertEqual(report.uncovered(profiled, report.synchronous(sync)[0], modules), [])
        # Output cut short inside a module: its later command is missing.
        truncated = {k: v for k, v in sync.items() if k != ('A', 1)}
        self.assertEqual(report.uncovered(profiled, report.synchronous(truncated)[0], modules), [('A', 1)])
        # A module whose rows are all of another policy has no usable row.
        wrong = {**sync, ('B', 0): (1, 9, 'ok', 'async')}
        self.assertEqual(report.uncovered(profiled, report.synchronous(wrong)[0], modules), [('B', 0)])
        # An empty pass lacks every command in scope, and none outside it.
        self.assertEqual(report.uncovered(profiled, {}, modules), [('A', 0), ('A', 1), ('B', 0)])

    def test_a_profile_line_without_its_policy_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / 'build.log').write_text(line('begin', 'M', 0, 1, 'false').replace(' elab_async false', '') + '\n')
            r = subprocess.run([sys.executable, '-B', str(HERE / 'leap-rows.py'), d], capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn('not understood', r.stderr)


if __name__ == '__main__':
    unittest.main()
