import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from performance import (Change, build_span, comparable_projects, compare, full_changes, full_projects, gate_override,
                         measured, memory_trade, project_changes, regression, stock_costs)


def measurements(total, peak):
    return {'status': 'built', 'compatible': True, 'onStandIns': False,
            'instructions': {'total': total, 'elaborate': 100}, 'memory': {'peakPss': peak}}


def result(directory, rows, samples, cgroup=None, elaborator=None, kernel=100 << 20):
    data = directory / 'files/comppoly'
    data.mkdir(parents=True, exist_ok=True)
    (data / 'status.jsonl').write_text(''.join(json.dumps(dict(row, module=module)) + '\n' for module, row in rows.items()))
    peak = max(pss for _, pss in samples)
    (data / 'memory.json').write_text(json.dumps({'peakPss': peak, 'peakCgroup': cgroup or peak,
                                                  'peakElaborator': elaborator or cgroup or peak, 'peakKernelWorker': kernel}))
    # A one-lane build's trace of modules that each import the one before: its span in lanes is their total.
    modules = list(rows)
    (data / 'trace.jsonl').write_text(''.join(json.dumps({'unit': f'{m}/elaborate', 'module': m, 'stage': 'elaborate',
                                                          'instructions': row['instructions']['total'],
                                                          'after': [f'{modules[i - 1]}/elaborate'] if i else [],
                                                          'resource': 'main'}) + '\n' for i, (m, row) in enumerate(rows.items())))
    (data / 'memory-samples.jsonl').write_text(''.join(json.dumps({'module': module, 'pss': pss}) + '\n' for module, pss in samples))


class PerformanceTest(unittest.TestCase):
    def test_uses_total_and_peak_on_own_imports(self):
        base = {'comppoly': {'M': measurements(200_000_000, 1 << 30), 'N': measurements(200_000_000, 1 << 30)}}
        head = {'comppoly': {'M': measurements(210_000_000, (1 << 30) + (64 << 20)),
                            'N': dict(measurements(400_000_000, 2 << 30), onStandIns=True)}}
        self.assertEqual([c.item for c in compare(base, head, {'comppoly'})],
                         ['instructions comppoly M', 'memory comppoly M'])
        self.assertTrue(regression(Change('span', 'comppoly', None, 200_000_000, 210_000_000)))
        self.assertFalse(regression(Change('span', 'comppoly', None, 10_000, 100_000)))

    def test_the_span_is_the_closures_in_lanes(self):
        # Independent modules a one-lane build ran one after the other run side by side in lanes.
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp) / 'files/comppoly'
            data.mkdir(parents=True)
            (data / 'trace.jsonl').write_text(''.join(json.dumps({'unit': f'{m}/elaborate', 'module': m, 'stage': 'elaborate',
                                                                  'instructions': n, 'after': [], 'resource': 'main'}) + '\n'
                                                      for m, n in [('M', 300), ('N', 500)]))
            self.assertEqual(build_span(data), 500)
            # Counts from time-shared counters compare with nothing.
            (data / 'memory.json').write_text(json.dumps({'countersTimeShared': True}))
            self.assertIsNone(build_span(data))
            (data / 'memory.json').write_text(json.dumps({'countersTimeShared': False}))
            self.assertEqual(build_span(data), 500)

    def test_the_closure_span_is_charged_once(self):
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            baseline = {'M': measurements(200_000_000, 100*mib), 'N': measurements(500_000_000, 100*mib)}
            shifted = {'M': measurements(300_000_000, 100*mib), 'N': measurements(400_000_000, 100*mib)}
            result(before, baseline, [('M', 100*mib)])
            result(after, shifted, [('M', 100*mib)])
            self.assertEqual([c.item for c in project_changes(before, after, {'comppoly'}, {}) if regression(c)], [])
            shifted['N'] = measurements(430_000_000, 100*mib)
            result(after, shifted, [('M', 100*mib)])
            changes = list(project_changes(before, after, {'comppoly'}, {'instructions comppoly M': (20_000_000, 'stock')}))
            self.assertEqual([c.item for c in changes if regression(c)], ['span comppoly'])
            self.assertEqual(changes[0].allowed, 20_000_000)

    def test_memory_scores_the_closure_peak_with_module_scoped_allowance(self):
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            result(before, {'M': measurements(50_000_000, 200*mib), 'N': measurements(50_000_000, 190*mib)},
                   [(None, 180*mib), ('M', 200*mib), ('N', 190*mib)])
            result(after, {'M': measurements(50_000_000, 250*mib), 'N': measurements(50_000_000, 212*mib)},
                   [(None, 225*mib), ('M', 250*mib), ('N', 212*mib)])
            costs = {'memory comppoly M': (50*mib, 'stock')}
            changes = list(project_changes(before, after, {'comppoly'}, costs))
            [memory] = [c for c in changes if regression(c)]
            self.assertEqual(memory.item, 'memory comppoly')
            self.assertEqual(memory.after - memory.allowed, 225*mib)

    def test_a_memory_trade_accepts_the_closure_peak_up_to_its_bound(self):
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            result(before, {'M': measurements(50_000_000, 200*mib)}, [('M', 200*mib)])
            result(after, {'M': measurements(50_000_000, 900*mib)}, [(None, 900*mib)])
            for bound, regressed in [(1000*mib, []), (800*mib, ['memory comppoly'])]:
                changes = list(project_changes(before, after, {'comppoly'}, {memory_trade('comppoly'): (bound, 'lanes')}))
                self.assertEqual([c.item for c in changes if regression(c)], regressed)
            changes = list(project_changes(before, after, {'comppoly'}, {memory_trade('aeneas'): (1000*mib, 'lanes')}))
            self.assertEqual([c.item for c in changes if regression(c)], ['memory comppoly'])

    def test_memory_is_the_cgroup_peak_not_the_sampled_one(self):
        # A short child peak one run's samples caught and the other's missed, and the processes' own peaks, which the
        # guard only reports: the cgroup's peaks decide.
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            rows = {'M': measurements(200_000_000, 800*mib)}
            regressed = lambda: [c.item for c in project_changes(before, after, {'comppoly'}, {}) if regression(c)]
            result(before, rows, [('M', 800*mib)], cgroup=1024*mib, elaborator=780*mib, kernel=200*mib)
            result(after, rows, [('M', 1000*mib)], cgroup=1024*mib, elaborator=810*mib, kernel=240*mib)
            self.assertEqual(regressed(), [])
            result(after, rows, [('M', 800*mib)], cgroup=1124*mib, elaborator=780*mib, kernel=200*mib)
            self.assertEqual(regressed(), ['memory comppoly'])

    def test_a_side_without_a_metric_is_told_apart(self):
        # guard-results.py warns about a reference without a closure metric and fails a candidate without one.
        with tempfile.TemporaryDirectory() as tmp:
            side = Path(tmp) / 'side'
            result(side, {'M': measurements(200_000_000, 100 << 20)}, [('M', 100 << 20)])
            data = side / 'files/comppoly'
            self.assertTrue(measured(data, 'span') and measured(data, 'memory'))
            (data / 'memory.json').write_text(json.dumps({'peakPss': 100 << 20}))
            (data / 'trace.jsonl').unlink()
            self.assertFalse(measured(data, 'span') or measured(data, 'memory'))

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

    def test_full_peak_includes_incompatible_modules_and_requires_the_same_cohort(self):
        mib = 1 << 20
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            incompatible = dict(measurements(100_000_000, 100*mib), compatible=False)
            rows = {'M': measurements(250_000_000, 200*mib), 'N': incompatible}
            result(before, rows, [('M', 200*mib), ('N', 230*mib)])
            result(after, rows, [('M', 200*mib), ('N', 280*mib)])
            [span, change] = full_changes(before, after, {'comppoly'}, {})
            self.assertEqual((span.item, span.increase), ('project-span comppoly', 0))
            self.assertEqual(change.item, 'project-memory comppoly')
            self.assertTrue(regression(change))
            self.assertEqual(change.increase, 50*mib)
            self.assertEqual(list(project_changes(before, after, {'comppoly'}, {})), [])
            # Builds in different numbers of lanes do not compare.
            for i in range(8):
                (after / 'files/comppoly/lanes' / str(i)).mkdir(parents=True)
            self.assertEqual(list(full_changes(before, after, {'comppoly'}, {})), [])
            for i in range(8):
                (before / 'files/comppoly/lanes' / str(i)).mkdir(parents=True)
            self.assertEqual(len(list(full_changes(before, after, {'comppoly'}, {}))), 2)
            result(after, {'M': rows['M']}, [('M', 280*mib)])
            self.assertEqual(list(full_changes(before, after, {'comppoly'}, {})), [])

    def test_full_peak_cross_cpu_requires_confirmation_and_both_parts_must_complete(self):
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / 'before', Path(tmp) / 'after'
            before.mkdir()
            after.mkdir()
            settings = ('target x86-64-v3\nnative on\nperformance-suite abc\nfiles-comppoly CPU A, large\n'
                        'files-aeneas CPU A, large\n')
            (before / 'cpus.txt').write_text(settings)
            (before / 'complete.txt').write_text('files-comppoly\nfiles-aeneas\n')
            (after / 'cpus.txt').write_text(settings.replace('CPU A', 'CPU B'))
            (after / 'complete.txt').write_text('files-comppoly\n')
            self.assertEqual(full_projects(before, after), {'comppoly': False})
            (after / 'cpus.txt').write_text(settings)
            self.assertEqual(full_projects(before, after), {'comppoly': True})
            (after / 'cpus.txt').write_text(settings.replace('native on', 'native off'))
            self.assertEqual(full_projects(before, after), {})
            (after / 'cpus.txt').write_text(settings.replace('suite abc', 'suite def'))
            self.assertEqual(full_projects(before, after), {})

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
            self.assertIsNone(gate_override(repo, base, 'HEAD'))
            git('commit', '--allow-empty', '-qm', 'Build in lanes\n\nMemory-Trade: comppoly 2000 lanes by default, 2x stock wall')
            self.assertEqual(stock_costs(repo, base, 'HEAD')[memory_trade('comppoly')], (2000, 'lanes by default, 2x stock wall'))
            git('commit', '--allow-empty', '-qm', 'Record the native tier\n\nGate-Override: no behaviour change, noise approved')
            self.assertEqual(gate_override(repo, base, 'HEAD'), 'no behaviour change, noise approved')
