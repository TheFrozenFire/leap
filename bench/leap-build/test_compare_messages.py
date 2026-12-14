import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('compare_messages', Path(__file__).with_name('compare-messages.py'))
compare_messages = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compare_messages)
difference = compare_messages.difference

h0 = ('warning', 461, 4, '`simp at h0 h1` is a flexible tactic modifying `h0`.')
h1 = ('warning', 461, 4, '`simp at h0 h1` is a flexible tactic modifying `h1`.')
later = ('warning', 470, 2, 'Unused variable `x`.')

audit_33410 = ('info', 97, 0, 'Axiom audit: checked 33410 proof declarations; 41 allowed axioms used')
audit_33411 = ('info', 97, 0, 'Axiom audit: checked 33411 proof declarations; 41 allowed axioms used')
audit_pair = [(audit_33410, audit_33411)]


class CompareMessagesTest(unittest.TestCase):
    def test_messages_at_one_position_compare_as_a_multiset(self):
        self.assertIsNone(difference([h0, h1, later], [h1, h0, later]))

    def test_messages_at_different_positions_keep_their_order(self):
        self.assertIsNotNone(difference([h0, later], [later, h0]))

    def test_a_missing_message_at_one_position_differs(self):
        self.assertEqual(difference([h0, h1], [h1])['counts'], [2, 1])

    def test_messages_at_a_deviated_position_are_left_out_on_both_sides(self):
        self.assertIsNone(difference([h0, later], [h1, later], {(461, 4)}))
        self.assertIsNone(difference([h0, h1, later], [h1, later], {(461, 4)}))
        self.assertIsNotNone(difference([h0, later], [h0], {(461, 4)}))

    def test_the_deviation_file_parses(self):
        self.assertIsInstance(compare_messages.deviations(), dict)

    def test_the_alternates_file_parses_with_exact_audit_pair(self):
        alts = compare_messages.alternates()
        self.assertIn('Proof.Audit.Axioms', alts)
        self.assertEqual(alts['Proof.Audit.Axioms'], audit_pair)

    def test_alternate_pair_accepts_only_demonstrated_33410_33411_pair(self):
        self.assertIsNone(difference([audit_33410], [audit_33410], alternate_pairs=audit_pair))
        self.assertIsNone(difference([audit_33410], [audit_33411], alternate_pairs=audit_pair))
        self.assertIsNone(difference([audit_33411], [audit_33410], alternate_pairs=audit_pair))
        self.assertIsNone(difference([audit_33411], [audit_33411], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_stale_33409_and_other_counts(self):
        audit_33409 = ('info', 97, 0, 'Axiom audit: checked 33409 proof declarations; 41 allowed axioms used')
        audit_33408 = ('info', 97, 0, 'Axiom audit: checked 33408 proof declarations; 41 allowed axioms used')
        audit_33412 = ('info', 97, 0, 'Axiom audit: checked 33412 proof declarations; 41 allowed axioms used')
        self.assertIsNotNone(difference([audit_33409], [audit_33410], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33409], [audit_33411], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33409], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33408], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33412], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_changed_allowed_axioms_count(self):
        allowed_40 = ('info', 97, 0, 'Axiom audit: checked 33411 proof declarations; 40 allowed axioms used')
        allowed_42 = ('info', 97, 0, 'Axiom audit: checked 33411 proof declarations; 42 allowed axioms used')
        allowed_42_same_n = ('info', 97, 0, 'Axiom audit: checked 33410 proof declarations; 42 allowed axioms used')
        self.assertIsNotNone(difference([audit_33410], [allowed_40], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [allowed_42], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [allowed_42_same_n], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_missing_and_extra_messages(self):
        extra = ('info', 97, 0, 'extra note')
        self.assertIsNotNone(difference([audit_33410], [], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([], [audit_33411], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33411, extra], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33411, audit_33411], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_different_severity_and_location(self):
        warn = ('warning', 97, 0, audit_33411[3])
        err = ('error', 97, 0, audit_33411[3])
        wrong_line = ('info', 96, 0, audit_33411[3])
        wrong_col = ('info', 97, 1, audit_33411[3])
        self.assertIsNotNone(difference([audit_33410], [warn], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [err], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [wrong_line], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [wrong_col], alternate_pairs=audit_pair))

    def test_alternate_pair_rejects_forbidden_axiom_errors(self):
        forbidden = ('error', 97, 0, 'Axiom audit: Proof.Foo depends on forbidden axiom sorryAx')
        self.assertIsNotNone(difference([audit_33410], [forbidden], alternate_pairs=audit_pair))
        self.assertIsNotNone(difference([audit_33410], [audit_33411, forbidden], alternate_pairs=audit_pair))

    def test_compare_applies_alternate_pair_only_to_its_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stock_file = root / 'stock.jsonl'
            stock_file.write_text(
                json.dumps({
                    'module': 'Proof.Audit.Axioms',
                    'messages': [{'level': 'info', 'message': f'Proof/Audit/Axioms.lean:97:0: {audit_33410[3]}'}],
                }) + '\n' +
                json.dumps({
                    'module': 'Proof.Audit.Other',
                    'messages': [{'level': 'info', 'message': f'Proof/Audit/Other.lean:97:0: {audit_33410[3]}'}],
                }) + '\n'
            )
            build_dir = root / '.lake/leap/build'
            build_dir.mkdir(parents=True)
            (build_dir / 'status.jsonl').write_text(
                json.dumps({'module': 'Proof.Audit.Axioms', 'status': 'built'}) + '\n' +
                json.dumps({'module': 'Proof.Audit.Other', 'status': 'built'}) + '\n'
            )
            for mod in ('Proof.Audit.Axioms', 'Proof.Audit.Other'):
                (build_dir / f'{mod}.messages').write_text(f'97:0-97:18: info: {audit_33411[3]}\n')
            out_file = root / 'out.jsonl'
            compare_messages.compare(str(stock_file), str(root), str(out_file))
            results = {r['module']: r for r in map(json.loads, out_file.read_text().splitlines())}
            self.assertTrue(results['Proof.Audit.Axioms']['messagesCompatible'])
            self.assertFalse(results['Proof.Audit.Other']['messagesCompatible'])


if __name__ == '__main__':
    unittest.main()
