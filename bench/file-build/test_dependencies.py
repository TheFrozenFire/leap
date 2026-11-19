"""Dependency input plans retain exactly the selected import closure and original flags."""
import json
from pathlib import Path
import tempfile
import unittest

from dependencies import filter_inputs, import_plan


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
