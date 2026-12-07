"""Check explicit state geometry with SageMath's exact arithmetic."""
from io import StringIO
from types import SimpleNamespace
import unittest

from sage.all import QQ, continued_fraction

from prepare import (DENOMINATOR, candidate_extensions, derivative_scale_bounds,
                     normalized_width_bounds, periodic_tail_value, prefix_state_key,
                     representative_prefixes, state_geometry, state_r_bounds,
                     tail_endpoints, write_state_data)

FORBIDDEN = ('31313',)
WORDS = ['', '1', '2', '3', '33']


class StateGeometryTests(unittest.TestCase):
    def geometry(self, **options):
        key = prefix_state_key('33', 2, FORBIDDEN)
        return state_geometry(key, '33', WORDS, FORBIDDEN, **options)

    def test_default_geometry_keeps_the_lower_endpoint_reference(self):
        result = self.geometry()
        xi, omega = tail_endpoints('33', '', FORBIDDEN)
        expected = [(omega - xi) * (1 + r * xi) / (1 + r * omega)
                    for r in result['r_bounds']]
        self.assertEqual(result['width_bounds'], (min(expected), max(expected)))
        self.assertEqual(result['anchor'], xi)
        self.assertEqual(result['anchor_id'], 0)

    def test_explicit_box_and_reference_do_not_change_interval_endpoints(self):
        original = self.geometry()
        zeta = periodic_tail_value('', '3')
        explicit = self.geometry(r_bounds=('3/10', '31/100'), anchor=zeta)
        self.assertEqual(explicit['r_bounds'], (QQ('3/10'), QQ('31/100')))
        self.assertEqual(explicit['anchor'], zeta)
        for endpoint, index in original['endpoints'].items():
            self.assertEqual(explicit['endpoints'][endpoint], index)
        self.assertEqual(explicit['endpoints'][zeta], explicit['anchor_id'])
        self.assertNotEqual(original['width_bounds'], explicit['width_bounds'])

    def test_width_can_have_an_interior_extremum(self):
        result = normalized_width_bounds(QQ('1/5'), QQ('4/5'), 0,
                                         (QQ(0), QQ(1)), QQ('9/20'))
        self.assertEqual(result, (QQ('7/12'), QQ('3/5')))

    def test_single_point_box(self):
        result = self.geometry(r_bounds=('3/10', '3/10'), anchor=QQ('1/2'))
        self.assertEqual(result['width_bounds'][0], result['width_bounds'][1])

    def test_invalid_parameters_are_rejected(self):
        for interval in (('-1/10', '1/3'), ('1/3', '1/4'), ('1/3', '2'), ('1/3',)):
            with self.subTest(interval=interval), self.assertRaises(ValueError):
                self.geometry(r_bounds=interval)
        for anchor in (QQ(-1), QQ(2)):
            with self.subTest(anchor=anchor), self.assertRaises(ValueError):
                self.geometry(anchor=anchor)

    def test_periodic_return_has_an_exact_constant_scale(self):
        zeta = periodic_tail_value('', '3')
        result = derivative_scale_bounds('33', '33', (QQ(0), QQ(1)), FORBIDDEN,
                                         parent_anchor=zeta, child_anchor=zeta)
        self.assertEqual(result, (zeta**4, zeta**4))

    def test_change_of_reference_matches_concrete_prefix_derivatives(self):
        word, extension = '1233', '12'
        parent_anchor, child_anchor = periodic_tail_value('', '3'), QQ('1/2')

        def derivative(prefix, anchor):
            convergents = list(continued_fraction([0, *map(int, prefix)]).convergents())
            q, previous = (value.denominator() for value in convergents[-2:][::-1])
            return 1 / (q + previous * anchor)**2

        convergents = list(continued_fraction([0, *map(int, word)]).convergents())
        r = convergents[-2].denominator() / convergents[-1].denominator()
        expected = derivative(word + extension, child_anchor) / derivative(word, parent_anchor)
        result = derivative_scale_bounds(word, extension, (r, r), FORBIDDEN,
                                         parent_anchor=parent_anchor, child_anchor=child_anchor)
        self.assertEqual(result, (expected, expected))

    def test_writer_uses_both_states_references_and_shared_constant_tags(self):
        representatives = representative_prefixes(2, FORBIDDEN)
        args = SimpleNamespace(length=2, lower_tail_depth=0, macro=False)
        words, _ = candidate_extensions(args, representatives, FORBIDDEN)
        zeta = periodic_tail_value('', '3')
        options = {key: {'anchor': zeta, 'r_bounds': state_r_bounds(key, word)}
                   for key, word in representatives.items() if word.endswith('33')}
        output = StringIO()
        write_state_data(output, representatives, words, FORBIDDEN, 0, state_options=options)
        lines, cursor, tags = output.getvalue().splitlines(), 0, []
        for key in sorted(representatives):
            word = representatives[key]
            header = list(map(int, lines[cursor + 1].split()))
            first_transition = cursor + 2 + header[-1]
            if key in options:
                reference = list(map(int, lines[cursor + 2 + header[-2]].split()))
                self.assertLessEqual(QQ((reference[0], DENOMINATOR)), zeta)
                self.assertGreaterEqual(QQ((reference[1], DENOMINATOR)), zeta)
                for extension in ('33', '31'):
                    child_key = prefix_state_key(word + extension, 2, FORBIDDEN)
                    child_anchor = options.get(child_key, {}).get(
                        'anchor', tail_endpoints(word + extension, '', FORBIDDEN)[0])
                    lower, upper = derivative_scale_bounds(
                        word, extension, options[key]['r_bounds'], FORBIDDEN,
                        parent_anchor=zeta, child_anchor=child_anchor)
                    record = list(map(int, lines[first_transition + words.index(extension)].split()))
                    self.assertEqual(record[3:5], [(DENOMINATOR * lower).floor(),
                                                   (DENOMINATOR * upper).ceil()])
                    if extension == '33':
                        self.assertGreater(record[2], 0)
                        tags.append(record[2])
            cursor = first_transition + len(words)
        self.assertEqual(cursor, len(lines))
        self.assertGreaterEqual(len(tags), 2)
        self.assertEqual(len(set(tags)), 1)

    def test_writer_rejects_a_child_box_that_loses_incoming_images(self):
        representatives = representative_prefixes(2, FORBIDDEN)
        key = prefix_state_key('33', 2, FORBIDDEN)
        with self.assertRaisesRegex(ValueError, 'Child r interval is not preserved'):
            write_state_data(StringIO(), representatives, WORDS, FORBIDDEN, 0,
                             state_options={key: {'r_bounds': ('3/10', '3/10')}})
        with self.assertRaisesRegex(ValueError, 'unknown state key'):
            write_state_data(StringIO(), representatives, WORDS, FORBIDDEN, 0,
                             state_options={(999, 0, '33'): {}})


if __name__ == '__main__':
    unittest.main()
