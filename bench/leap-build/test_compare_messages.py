import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location('compare_messages', Path(__file__).with_name('compare-messages.py'))
compare_messages = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compare_messages)
difference = compare_messages.difference

h0 = ('warning', 461, 4, '`simp at h0 h1` is a flexible tactic modifying `h0`.')
h1 = ('warning', 461, 4, '`simp at h0 h1` is a flexible tactic modifying `h1`.')
later = ('warning', 470, 2, 'Unused variable `x`.')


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


if __name__ == '__main__':
    unittest.main()
