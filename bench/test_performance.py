import subprocess
import tempfile
import unittest
from pathlib import Path

from performance import Change, comparable_projects, compare, regression, stock_costs


def measurements(total, peak):
    return {'status': 'built', 'compatible': True, 'onStandIns': False,
            'instructions': {'total': total, 'elaborate': 100}, 'memory': {'peakPss': peak}}


class PerformanceTest(unittest.TestCase):
    def test_uses_total_and_peak_on_own_imports(self):
        base = {'comppoly': {'M': measurements(200_000_000, 1 << 30), 'N': measurements(200_000_000, 1 << 30)}}
        head = {'comppoly': {'M': measurements(210_000_000, (1 << 30) + (64 << 20)),
                            'N': dict(measurements(400_000_000, 2 << 30), onStandIns=True)}}
        self.assertEqual([c.item for c in compare(base, head, {'comppoly'}) if regression(c)],
                         ['instructions comppoly M', 'memory comppoly M'])
        self.assertFalse(regression(Change('instructions', 'comppoly', 'M', 10_000, 100_000)))

    def test_requires_same_cpu_and_runtime(self):
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            before.mkdir()
            after.mkdir()
            common = 'performance-suite abc123\nnative on\nperf-comppoly CPU A, large\n'
            (before / 'cpus.txt').write_text(common + 'perf-aeneas CPU A, large\n')
            (after / 'cpus.txt').write_text(common + 'perf-aeneas CPU B, large\n')
            self.assertEqual(comparable_projects(before, after), {'comppoly'})
            (after / 'cpus.txt').write_text(common.replace('native on', 'native off'))
            self.assertEqual(comparable_projects(before, after), set())

    def test_stock_costs_are_scoped_to_landing_module_and_metric(self):
        with tempfile.TemporaryDirectory() as repo:
            def git(*args):
                return subprocess.check_output(['git', '-C', repo, *args], text=True).strip()

            git('init', '-q')
            git('config', 'user.name', 'Test')
            git('config', 'user.email', 'test@example.invalid')
            git('commit', '--allow-empty', '-qm', 'Base\n\nStock-Cost: comppoly Old instructions 999 previous work')
            base = git('rev-parse', 'HEAD')
            git('commit', '--allow-empty', '-qm', 'Add a check\n\nStock-Cost: aeneas M memory 100 stock checks the new declaration')
            self.assertEqual(stock_costs(repo, base, 'HEAD'), {'memory aeneas M': (100, 'stock checks the new declaration')})
