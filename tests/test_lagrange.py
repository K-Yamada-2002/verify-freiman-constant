"""Check exact endpoints and the margin needed for block gluing."""
import unittest
from pathlib import Path

from sage.all import AA, QQ

from verify_intervals import check_lagrange_inclusion, verify_intervals


class LagrangeTests(unittest.TestCase):
    def test_freiman_endpoint_and_algebraic_upper_end_are_preserved(self):
        constant = (2221564096 + 283748*AA(462).sqrt()) / 491993569
        bound = 4*AA(462).sqrt()/19
        intervals = [(constant, AA(37).sqrt())]
        result = check_lagrange_inclusion(intervals, bound)
        self.assertEqual(result['lagrange_intervals'], intervals)
        self.assertEqual(result['gluing_margin'], constant-bound)
        self.assertGreater(result['gluing_margin'], 0)

    def test_interval_narrower_than_eight_decimal_places_is_preserved(self):
        lower = AA(2).sqrt()
        intervals = [(lower, lower+QQ(1)/10**50)]
        result = check_lagrange_inclusion(intervals, QQ(1))
        self.assertEqual(result['lagrange_intervals'], intervals)

    def test_margin_uses_the_lowest_component(self):
        intervals = [(QQ(5), QQ(6)), (QQ(9)/2, QQ(19)/4)]
        result = check_lagrange_inclusion(intervals, QQ(4))
        self.assertEqual(result['lagrange_intervals'], intervals)
        self.assertEqual(result['gluing_margin'], QQ(1)/2)

    def test_equality_with_the_legal_upper_bound_is_allowed(self):
        bound = AA(2).sqrt()
        result = check_lagrange_inclusion([(bound, bound+1)], bound)
        self.assertEqual(result['lagrange_intervals'], [(bound, bound+1)])
        self.assertEqual(result['gluing_margin'], 0)

    def test_negative_margins_are_rejected(self):
        for lower in (QQ(3), QQ(4)-QQ(1)/10**50):
            with self.subTest(lower=lower), self.assertRaisesRegex(ValueError, 'at or above'):
                check_lagrange_inclusion([(lower, QQ(5))], QQ(4))

    def test_empty_and_reversed_intervals_are_rejected(self):
        for intervals in ([], [(QQ(5), QQ(5))], [(QQ(6), QQ(5))]):
            with self.subTest(intervals=intervals), self.assertRaises(ValueError):
                check_lagrange_inclusion(intervals, QQ(4))

    def test_ordinary_certificates_keep_the_endpoint_equal_to_B(self):
        # Both saved M families start at B itself. This tests interval checks
        # only; verify.py must replay the tables before accepting the claims.
        report = verify_intervals(Path(__file__).resolve().parents[1]/'certificates')
        self.assertEqual(len(report['claims']), 4)
        self.assertTrue(all(claim['in_M'] and claim['in_L'] for claim in report['claims']))
        self.assertEqual(report['claims'][-1]['name'], 'freiman_segment')
        for name, group in report['groups'].items():
            if name == 'endpoint':
                continue
            self.assertEqual(group['gluing_margin'], '0')
            self.assertEqual(group['lagrange_intervals'], group['merged_intervals'])


if __name__ == '__main__':
    unittest.main()
