"""Dependency input plans retain exactly the selected import closure and original flags."""
import json
from pathlib import Path
import tempfile
import unittest

from dependencies import filter_inputs, import_plan, owns


class Inputs(unittest.TestCase):
    def test_closure_omits_downstream_and_unrelated_modules(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            export, meta, out = root / 'export', root / 'meta', root / 'filtered'
            export.mkdir()
            meta.mkdir()
            names = ['Init', 'Unused', 'Batteries.A', 'Mathlib.A', 'CompPoly.A', 'Lean.Frontend']
            (export / 'modules.txt').write_text('\n'.join(names) + '\n')
            (export / 'imports.txt').write_text('\n0\n0pa\n2pm\n3p\n0p\n')
            (export / 'visibility.jsonl').write_text(''.join(json.dumps({'module': m}) + '\n' for m in names))
            (meta / 'head.jsonl').write_text('head\n')
            for i in range(len(names)):
                (export / f'{i}.bin').write_bytes(bytes([i]))
                (meta / f'{i}.jsonl').write_text(str(i))
            selected, imports = filter_inputs(export, meta, out, ['Mathlib.A'])
            self.assertEqual(selected, ['Init', 'Batteries.A', 'Mathlib.A', 'Lean.Frontend'])
            self.assertEqual(imports, [[], [(0, 'pa')], [(1, 'pm')], [(0, 'p')]])
            self.assertEqual(import_plan(out / 'modules'), (selected, imports))
            self.assertEqual((out / 'modules/2.bin').read_bytes(), b'\x03')
            self.assertEqual((out / 'meta/2.jsonl').read_text(), '3')
            self.assertEqual(json.loads((out / 'modules/visibility.jsonl').read_text().splitlines()[2]), {'module': 'Mathlib.A'})
            self.assertEqual((out / 'meta/modules.txt').read_text(), (out / 'modules/modules.txt').read_text())
            self.assertEqual((out / 'meta/head.jsonl').read_text(), 'head\n')
            with self.assertRaises(FileExistsError):
                filter_inputs(export, meta, out, ['Mathlib.A'])

    def test_core_closure_omits_lean_and_splits_init_std_owners(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            export, meta, out, src = root / 'export', root / 'meta', root / 'core', root / 'src'
            for d in (export, meta, src / 'Init', src / 'Std'):
                d.mkdir(parents=True)
            names = ['Init.Prelude', 'Init', 'Std.Data', 'Lean.Frontend']
            (export / 'modules.txt').write_text('\n'.join(names) + '\n')
            (export / 'imports.txt').write_text('\n0p\n1p\n2p\n')
            (export / 'visibility.jsonl').write_text(''.join(json.dumps({'module': m}) + '\n' for m in names))
            (meta / 'head.jsonl').write_text('head\n')
            for i in range(len(names)):
                (export / f'{i}.bin').write_bytes(bytes([i]))
                (meta / f'{i}.jsonl').write_text(str(i))
            selected, imports = filter_inputs(export, meta, out, ['Std.Data'], include_core_bootstrap=False)
            self.assertEqual(selected, ['Init.Prelude', 'Init', 'Std.Data'])
            self.assertEqual(imports, [[], [(0, 'p')], [(1, 'p')]])
            (src / 'Init/Prelude.lean').write_text('')
            (src / 'Std/Data.lean').write_text('')
            self.assertTrue(owns('init', src, 'Init.Prelude'))
            self.assertFalse(owns('std', src, 'Init.Prelude'))
            self.assertTrue(owns('std', src, 'Std.Data'))
            self.assertFalse(owns('init', src, 'Std.Data'))
            (src / 'LakeMain.lean').write_text('')
            self.assertTrue(owns('lake', src, 'LakeMain'))
            self.assertFalse(owns('lean', src, 'LakeMain'))
            (src / 'LeanExport').mkdir()
            (src / 'LeanExport/Parse.lean').write_text('')
            self.assertTrue(owns('lean', src, 'LeanExport.Parse'))
