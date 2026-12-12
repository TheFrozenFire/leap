import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

GATE = Path(__file__).resolve().parent
BENCH = GATE.parent
sys.path.insert(0, str(GATE))
sys.path.insert(0, str(BENCH / 'dashboard'))

import verdict
import collect

GIB = 1 << 30
MIB = 1 << 20
PIN = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
REV_A = 'd889f398f59b52419866bcce458c57e06b30785c'
REV_B = 'd401dc1f5b867be20347bd214f0489f6d3837aff'
K68 = '6.8.0-117-generic'
K70 = '7.0.0-44-generic'


def make_result(side, shape, anon_gib, pss_gib, *, kernel=None, wall=1300.0, rev=REV_B, exit_code=0, cal=(1.1, 1.1)):
    machine = {'cpu': 'AMD EPYC family 26 model 68 L3 32 MiB', 'cores': 16}
    if kernel is not None:
        machine['kernel'] = kernel
    return {
        'side': side,
        'shape': shape,
        'revision': 'leanprover/lean4:v4.36.0' if side == 'stock' else rev,
        'mathlib': PIN,
        'exit': exit_code,
        'wallSeconds': wall,
        'peakCgroup': int(anon_gib * GIB),
        'peakPss': int(pss_gib * GIB),
        'machine': machine,
        'calibrationSeconds': list(cal),
        'stealPercent': 0.5,
    }


def write_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1) + '\n')


def stock_dir(root, shape, lean='4.36.0'):
    suffix = '' if shape == 'root' else f'-{shape}'
    return root / f'{PIN[:12]}-{lean}{suffix}'


class MilestoneKernelMatchTest(unittest.TestCase):
    def test_excludes_different_and_unknown_kernel_stock_samples(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'root')
            # Legacy unknown-kernel and 6.8 stock samples have low Pss (5.20 GiB) that must be excluded for 7.0 runs.
            write_json(sd / 'legacy-unknown/result.json', make_result('stock', 'root', 3.60, 5.10, kernel=None))
            write_json(sd / 'k68-run/result.json', make_result('stock', 'root', 3.60, 5.20, kernel=K68))
            write_json(sd / 'k70-run1/result.json', make_result('stock', 'root', 3.64, 5.90, kernel=K70))
            write_json(sd / 'k70-run2/result.json', make_result('stock', 'root', 3.68, 6.10, kernel=K70))

            cur = make_result('leap', 'root', 3.05, 5.71, kernel=K70)
            st = verdict.stock_milestone(cur, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual(st['kernel'], K70)
            self.assertEqual(st['matched'], 2)
            self.assertEqual(st['excluded'], 2)
            self.assertAlmostEqual(st['metrics']['peakCgroup']['median'] / GIB, 3.66, places=2)
            self.assertAlmostEqual(st['metrics']['peakPss']['median'] / GIB, 6.00, places=2)

            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone/result.json', cur)
            failures = []
            rep = verdict.milestone(out, 'memory-milestone', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual(failures, [])
            self.assertEqual(rep['metrics']['anon']['stock']['status'], 'pass')
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'pass')

            # Existing over-stock hard gate threshold still fails when exceeding matched 7.0 stock median (6.00 GiB).
            write_json(out / 'memory-milestone/result.json', make_result('leap', 'root', 3.05, 6.05, kernel=K70))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [('memory-milestone', 'pss over stock')])
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'fail')

    def test_insufficient_matched_stock_samples_is_incomplete_not_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'root')
            write_json(sd / 'legacy-unknown/result.json', make_result('stock', 'root', 3.60, 5.10, kernel=None))
            write_json(sd / 'k68-run/result.json', make_result('stock', 'root', 3.64, 5.21, kernel=K68))

            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone/result.json', make_result('leap', 'root', 3.05, 5.71, kernel=K70))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [
                ('memory-milestone', 'anon stock baseline incomplete'),
                ('memory-milestone', 'pss stock baseline incomplete'),
            ])
            self.assertEqual(rep['stockMatched'], 0)
            self.assertEqual(rep['stockExcluded'], 2)
            self.assertEqual(rep['metrics']['anon']['stock']['status'], 'incomplete')
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'incomplete')
            self.assertEqual(rep['metrics']['anon']['previousLeap']['status'], 'unavailable')
            self.assertEqual(rep['metrics']['pss']['previousLeap']['status'], 'unavailable')

    def test_partial_metric_stock_marks_missing_metric_incomplete(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'user')
            partial = make_result('stock', 'user', 3.50, 7.00, kernel=K70)
            del partial['peakPss']
            write_json(sd / 'k70-no-pss/result.json', partial)

            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.12, 5.78, kernel=K70))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone-user', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [('memory-milestone-user', 'pss stock baseline incomplete')])
            self.assertEqual(rep['metrics']['anon']['stock']['status'], 'pass')
            self.assertEqual(rep['metrics']['pss']['stock']['status'], 'incomplete')

    def test_unknown_kernel_measurement_is_incomplete_and_prev_unavailable(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            sd = stock_dir(sroot, 'user')
            write_json(sd / 'legacy-unknown/result.json', make_result('stock', 'user', 3.34, 6.88, kernel=None))
            write_json(sd / 'k70-run/result.json', make_result('stock', 'user', 3.21, 7.34, kernel=K70))

            prev_dir = Path(tmp) / 'nightly/main-1211-0300-d889f398f'
            write_json(prev_dir / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.00, 4.50, kernel=None, rev=REV_A))
            out = Path(tmp) / 'nightly/main-1212-0300-d401dc1f5'
            write_json(out / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.05, 4.55, kernel=None, rev=REV_B))

            failures = []
            rep = verdict.milestone(out, 'memory-milestone-user', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual(len(failures), 2)
            self.assertTrue(all(i.endswith('incomplete') for _, i, _ in failures))
            self.assertEqual(rep['kernel'], None)
            self.assertEqual(rep['stockMatched'], 0)
            self.assertEqual(rep['stockExcluded'], 2)
            self.assertEqual(rep['metrics']['anon']['previousLeap']['status'], 'unavailable')
            self.assertEqual(rep['metrics']['pss']['previousLeap']['status'], 'unavailable')

    def test_previous_comparable_leap_skips_mismatched_and_unknown_kernels_and_reports_deltas(self):
        with tempfile.TemporaryDirectory() as tmp:
            sroot = Path(tmp) / 'stock'
            for shape, anon, pss in (('root', 3.70, 6.20), ('user', 3.50, 7.34)):
                write_json(stock_dir(sroot, shape) / 'k70/result.json', make_result('stock', shape, anon, pss, kernel=K70))

            nightly = Path(tmp) / 'nightly'
            # Comparable earlier 7.0 run
            write_json(nightly / 'main-1209-0300-aaa/memory-milestone/result.json',
                       make_result('leap', 'root', 3.00, 5.60, kernel=K70, rev=REV_A))
            write_json(nightly / 'main-1209-0300-aaa/memory-milestone-user/result.json',
                       make_result('leap', 'user', 3.10, 5.70, kernel=K70, rev=REV_A))
            # Newer runs on unknown kernel and 6.8 must be skipped
            write_json(nightly / 'main-1210-0300-bbb/memory-milestone/result.json',
                       make_result('leap', 'root', 2.50, 4.00, kernel=None, rev=REV_A))
            write_json(nightly / 'main-1211-0300-ccc/memory-milestone/result.json',
                       make_result('leap', 'root', 2.60, 4.46, kernel=K68, rev=REV_A))
            write_json(nightly / 'main-1211-0300-ccc/memory-milestone-user/result.json',
                       make_result('leap', 'user', 2.70, 4.59, kernel=K68, rev=REV_A))

            out = nightly / 'main-1212-0300-ddd'
            # Within +5% of 1209 (root +1.7% / +1.8%, user -1.6% / +1.4%), well below stock
            write_json(out / 'memory-milestone/result.json',
                       make_result('leap', 'root', 3.05, 5.70, kernel=K70, rev=REV_B))
            write_json(out / 'memory-milestone-user/result.json',
                       make_result('leap', 'user', 3.05, 5.78, kernel=K70, rev=REV_B))

            failures = []
            reports = {}
            for shard in verdict.MILESTONE:
                reports[shard] = verdict.milestone(out, shard, failures, stock_root=sroot, lean_of=lambda _: '4.36.0')

            self.assertEqual(failures, [])
            for shard in verdict.MILESTONE:
                self.assertEqual(reports[shard]['previousRun'], 'main-1209-0300-aaa')
                for label in ('anon', 'pss'):
                    self.assertEqual(reports[shard]['metrics'][label]['previousLeap']['status'], 'comparable')
                    self.assertEqual(reports[shard]['metrics'][label]['stock']['status'], 'pass')

            summary = '\n'.join(verdict.format_milestone_summary(reports))
            self.assertIn('milestone memory-milestone (root, kernel 7.0.0-44-generic):', summary)
            self.assertIn('milestone memory-milestone-user (user, kernel 7.0.0-44-generic):', summary)
            self.assertIn('prev main-1209-0300-aaa:', summary)

            # Now exceed existing +5% threshold on user pss (+6% vs 1209) while still below stock (7.34 GiB)
            write_json(out / 'memory-milestone-user/result.json',
                       make_result('leap', 'user', 3.10, 6.05, kernel=K70, rev=REV_B))
            failures = []
            rep = verdict.milestone(out, 'memory-milestone-user', failures, stock_root=sroot, lean_of=lambda _: '4.36.0')
            self.assertEqual([(p, i) for p, i, _ in failures], [('memory-milestone-user', 'pss')])
            self.assertTrue(rep['metrics']['pss']['previousLeap']['regression'])

    def test_cli_end_to_end_mixed_kernel_verdict_incomplete_then_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sroot = root / 'stock'
            # Populate stock with ONLY 6.8 + unknown kernel first
            for shape, anon, pss in (('root', 3.64, 5.21), ('user', 3.34, 6.88)):
                write_json(stock_dir(sroot, shape) / 'legacy/result.json', make_result('stock', shape, anon, pss, kernel=None))
                write_json(stock_dir(sroot, shape) / 'k68/result.json', make_result('stock', shape, anon, pss, kernel=K68))

            out = root / 'nightly/main-1212-0300-d401dc1f5'
            out.mkdir(parents=True)
            (out / 'revision').write_text(REV_B + '\n')
            (out / 'planned.txt').write_text('memory-milestone memory-milestone-user\n')
            (out / 'shards.txt').write_text('memory-milestone 0 1300 warm\nmemory-milestone-user 0 1300 warm\n')
            # Minimal passing core + 1 passing Lean test so only milestone determines verdict
            for part in ('core', 'lean'):
                write_json(out / f'core/{part}/summary.json', {'complete': True, 'recorded': 0, 'expected': 0})
                (out / f'core/{part}/status.jsonl').write_text('')
            sys.path.insert(0, str(BENCH / 'lean-tests'))
            import run as lean_run
            one_test = (GATE / 'tests.txt').read_text().split()[0]
            (out / 'tests.txt').write_text(one_test + '\n')
            (out / 'tests').mkdir()
            for k in (0, 1):
                shard_ts = lean_run.shard_targets(lean_run.PREP, k, 2, [one_test])
                rows = []
                for t in shard_ts:
                    rel = lean_run.target_rel(t)
                    dname, fname = rel.rsplit('/', 1) if '/' in rel else ('', rel)
                    rows.append(json.dumps({'dir': dname, 'name': fname, 'pass': True}) + '\n')
                (out / f'tests/ours-{k}.jsonl').write_text(''.join(rows))
            write_json(out / 'memory-milestone/result.json', make_result('leap', 'root', 3.05, 5.71, kernel=K70, rev=REV_B))
            write_json(out / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.12, 5.78, kernel=K70, rev=REV_B))

            env = dict(os.environ, LEAP_MILESTONE_STOCK_ROOT=str(sroot))
            r1 = subprocess.run([sys.executable, str(GATE / 'verdict.py'), str(out)], capture_output=True, text=True, env=env)
            self.assertEqual(r1.returncode, 3)
            vj1 = json.loads((out / 'verdict.json').read_text())
            vt1 = (out / 'verdict.txt').read_text()
            self.assertFalse(vj1['pass'])
            self.assertTrue(vt1.startswith('gate INCOMPLETE'))
            self.assertIn('stock INCOMPLETE', vt1)
            self.assertIn('prev comparable Leap: unavailable', vt1)
            self.assertEqual(set(vj1['milestone']), set(verdict.MILESTONE))

            # Add matched 7.0 stock samples + previous 7.0 nightly and re-run verdict.py -> passes and shows deltas
            write_json(stock_dir(sroot, 'root') / 'k70/result.json', make_result('stock', 'root', 3.64, 5.90, kernel=K70))
            write_json(stock_dir(sroot, 'user') / 'k70/result.json', make_result('stock', 'user', 3.34, 7.34, kernel=K70))
            prev = root / 'nightly/main-1211-0300-d889f398f'
            write_json(prev / 'memory-milestone/result.json', make_result('leap', 'root', 3.03, 5.68, kernel=K70, rev=REV_A))
            write_json(prev / 'memory-milestone-user/result.json', make_result('leap', 'user', 3.10, 5.75, kernel=K70, rev=REV_A))

            r2 = subprocess.run([sys.executable, str(GATE / 'verdict.py'), str(out)], capture_output=True, text=True, env=env)
            self.assertEqual(r2.returncode, 0, r2.stdout + r2.stderr)
            vj2 = json.loads((out / 'verdict.json').read_text())
            vt2 = (out / 'verdict.txt').read_text()
            self.assertTrue(vj2['pass'])
            self.assertTrue(vt2.startswith('gate PASSES'))
            self.assertIn('prev main-1211-0300-d889f398f:', vt2)
            self.assertIn('n=1, excl=2, PASS', vt2)

    def test_dashboard_collect_isolates_kernels_and_preserves_legacy_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            old_ms = collect.MILESTONE
            try:
                collect.MILESTONE = Path(tmp)
                sd = stock_dir(Path(tmp) / 'stock', 'user')
                write_json(sd / 'legacy/result.json', make_result('stock', 'user', 3.34, 6.88, kernel=None))
                write_json(sd / 'k70/result.json', make_result('stock', 'user', 3.21, 7.34, kernel=K70))

                # Legacy pre-kernel Leap run matches only legacy pre-kernel stock (raw history preserved)
                s_legacy = collect.stock_milestone(make_result('leap', 'user', 3.10, 4.59, kernel=None))
                self.assertEqual(s_legacy['runs'], 1)
                self.assertAlmostEqual(s_legacy['peakPss'] / GIB, 6.88, places=2)

                # 7.0 Leap run matches only 7.0 stock
                s_70 = collect.stock_milestone(make_result('leap', 'user', 3.12, 5.78, kernel=K70))
                self.assertEqual(s_70['runs'], 1)
                self.assertAlmostEqual(s_70['peakPss'] / GIB, 7.34, places=2)

                # Unmatched 6.8 Leap run gets None (never mixes 7.0 or unknown stock)
                self.assertIsNone(collect.stock_milestone(make_result('leap', 'user', 3.10, 4.59, kernel=K68)))
            finally:
                collect.MILESTONE = old_ms


if __name__ == '__main__':
    unittest.main()
