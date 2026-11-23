import json
from pathlib import Path
import tempfile
import unittest

from span import span, stock_trace, summary, trace


def unit(name, instructions, after=(), resource=None, stage='elaborate', module=None, **extra):
    return dict(unit=name, module=module or name.split('/')[0], stage=stage, instructions=instructions,
                after=list(after), resource=resource, **extra)


class SpanTest(unittest.TestCase):
    def test_chain_is_its_total(self):
        t = trace([unit('A/elaborate', 5), unit('B/elaborate', 7, ['A/elaborate']), unit('C/elaborate', 1, ['B/elaborate'])])
        self.assertEqual(span(t), 13)

    def test_independent_units_share_the_cores(self):
        self.assertEqual(span(trace(unit(f'M{i}/elaborate', 10) for i in range(16))), 20)
        self.assertEqual(span(trace(unit(f'M{i}/elaborate', 10) for i in range(16)), cores=16), 10)

    def test_a_resource_serializes_its_units(self):
        self.assertEqual(span(trace(unit(f'M{i}/elaborate', 10, resource='main') for i in range(8))), 80)

    def test_longest_path_first(self):
        # Two cores: the long chain's head must start first, or the span grows from 12 to 13.
        units = [unit('L1/elaborate', 2), unit('L2/elaborate', 10, ['L1/elaborate'])]
        units += [unit(f'S{i}/elaborate', 3) for i in range(4)]
        self.assertEqual(span(trace(units), cores=2), 12)

    def test_check_overlaps_elaboration(self):
        t = trace([unit('A/elaborate', 10, resource='main'), unit('A/check', 6, stage='check', resource='kernel'),
                   unit('A/write', 1, ['A/elaborate', 'A/check'], stage='write')])
        self.assertEqual(span(t), 11)

    def test_restore_is_charged_where_an_import_was_built_elsewhere(self):
        units = [unit('A/elaborate', 10), unit('A/write', 0, ['A/elaborate'], stage='write'),
                 unit('B/elaborate', 10), unit('B/write', 0, ['B/elaborate'], stage='write'),
                 unit('C/elaborate', 5, ['A/write', 'B/write']),
                 unit('A/restore', 2, stage='restore'), unit('B/restore', 3, stage='restore')]
        # C runs where its restore costs least: on B's core, restoring A.
        self.assertEqual(span(trace(units)), 17)
        self.assertEqual(span(trace(units), cores=1), 25)

    def test_per_core_startup_is_charged_once_per_core(self):
        units = [unit('startup', 4, stage='startup', module='', perCore=True)]
        units += [unit(f'M{i}/elaborate', 10, ['startup']) for i in range(4)]
        self.assertEqual(span(trace(units), cores=2), 24)
        self.assertEqual(summary(trace(units), cores=2)[1], 44)

    def test_stock_trace_follows_the_export_graph(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / 'modules.txt').write_text('Init\nP.A\nP.B\nP.C\n')
            (d / 'imports.txt').write_text('\n0p\n0p 1\n1p 2pa\n')
            (d / 'baseline.jsonl').write_text(''.join(json.dumps({'module': m, 'ok': True, 'instructions': n}) + '\n'
                                                      for m, n in [('P.A', 4), ('P.B', 6), ('P.C', 5)]))
            t = stock_trace(d / 'baseline.jsonl', d)
            self.assertEqual(t.units['P.C/elaborate'].after, ['P.A/elaborate', 'P.B/elaborate'])
            self.assertEqual(span(t), 15)


if __name__ == '__main__':
    unittest.main()
