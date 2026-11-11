import unittest

from kernel_base import select_base


class KernelBaseTests(unittest.TestCase):
    def test_unused_source_importers_do_not_expand_trusted_base(self):
        names = ['Init', 'External.Used', 'External.Unused', 'Source.Base', 'Source.Target', 'Source.Umbrella']
        imports = [[], [0], [0], [1], [3], [4, 2]]
        base = select_base(names, imports, {3, 4, 5}, [4])
        self.assertEqual(base['sourceModules'], names[3:])
        self.assertEqual(base['selectedSourceModules'], names[3:5])
        self.assertEqual(base['trustedDirectImports'], ['External.Used'])
        self.assertEqual(base['trustedImportClosure'], names[:2])

    def test_trusted_dependency_cannot_import_owned_source(self):
        with self.assertRaisesRegex(ValueError, 'Source.Other'):
            select_base(['Source.Other', 'External', 'Source.Target'], [[], [0], [1]], {0, 2}, [2])

    def test_target_without_source_cannot_become_trusted(self):
        with self.assertRaisesRegex(ValueError, 'source file'):
            select_base(['Stock.Target'], [[]], set(), [0])


if __name__ == '__main__':
    unittest.main()
