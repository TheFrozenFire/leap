"""Focused tests for source alignment and reporting, independent of the project snapshots."""
import unittest
from diverge import compare, normalized


def node(start=1, end=5, kind='Lean.Parser.Tactic.exact', before='⊢ True', after='no goals'):
    return dict(start=start, end=end, kind=kind, before=before, after=after, line=1, tactic='exact h')


class ComparisonTests(unittest.TestCase):
    def test_macro_nodes_use_outer_source_tactic(self):
        stock = [node(after='expansion'), node(), node(0, 10, 'Lean.Parser.Tactic.tacticSeq1Indented')]
        rows, first = compare(stock, [node()])
        self.assertIsNone(first)
        self.assertEqual([r['status'] for r in rows], ['equal'])

    def test_inner_divergence_precedes_enclosing_tactic(self):
        stock = [node(5, 10), node(1, 20)]
        native = [node(5, 10, after='⊢ False'), node(1, 20, after='⊢ False')]
        _, first = compare(stock, native)
        self.assertEqual(first['stock']['start'], 5)

    def test_missing_record_is_not_a_goal_difference(self):
        rows, first = compare([node()], [])
        self.assertIsNone(first)
        self.assertEqual(rows[0]['status'], 'recording gap')

    def test_before_state_is_compared_even_when_both_solve_goal(self):
        _, first = compare([node()], [node(before='⊢ False')])
        self.assertIsNotNone(first)

    def test_metavariable_renaming_preserves_aliases_across_states(self):
        a = node(before='⊢ ?m.2 = ?m.2', after='⊢ ?m.2 = ?m.3')
        b = node(before='⊢ ?m912 = ?m912', after='⊢ ?m912 = ?m913')
        self.assertEqual(normalized(a), normalized(b))
        b['after'] = '⊢ ?m912 = ?m912'
        self.assertNotEqual(normalized(a), normalized(b))


if __name__ == '__main__':
    unittest.main()
