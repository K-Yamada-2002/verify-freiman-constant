"""Check the six endpoint definitions independently of an adoption search."""
import json
from pathlib import Path
import unittest

from sage.all import AA, QQ, identity_matrix, matrix

from prepare import (extension_r_bounds, read_anchor, read_rows, read_states,
                     representative_prefixes, tail_endpoints)
from verify_intervals import prefix_r

HERE = Path(__file__).resolve().parent
SPEC = HERE / 'certificates/freiman_endpoint.json'
D = 1 << 56


def cf_matrix(word):
    transform = identity_matrix(QQ, 2)
    for digit in word:
        transform *= matrix(QQ, [[0, 1], [1, int(digit)]])
    return transform


def derivative(word, anchor):
    transform = cf_matrix(word)
    return abs(transform.det()) / (transform[1, 0] * anchor + transform[1, 1])**2


class EndpointTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.spec = json.loads(SPEC.read_text())
        cls.states = read_states(SPEC, representative_prefixes(2, ('31313',)), ('31313',))
        cls.named = {state.name: state for state in cls.states if state.name is not None}
        cls.rows = read_rows(SPEC, cls.states)

    def test_references_and_actual_prefix_parameters(self):
        self.assertEqual((len(self.states), len(self.named), len(self.rows)), (34, 12, 6))
        for i, row in enumerate(self.rows):
            left, right = (self.named[name] for name in row['states'])
            for state in (left, right):
                with self.subTest(row=i, state=state.name):
                    expected = (tail_endpoints(state.word, '', ('31313',))[0] if i < 3
                                else read_anchor({'preperiod': '', 'period': '3'}))
                    self.assertEqual(state.anchor, expected)
                    self.assertLessEqual(state.r_bounds[0], prefix_r(state.word))
                    self.assertLessEqual(prefix_r(state.word), state.r_bounds[1])
            ratio = derivative(right.word, right.anchor) / derivative(left.word, left.anchor)
            self.assertLessEqual(QQ(row['ratio'][0]), ratio)
            self.assertLessEqual(ratio, QQ(row['ratio'][1]))

    def test_named_transfers_fit_after_kernel_rounding(self):
        rows_by_states = {tuple(row['states']): row for row in self.rows}
        for row in self.rows:
            for move in row['successors']:
                if not all(isinstance(name, str) for name in move['states']):
                    continue
                target = rows_by_states[tuple(move['states'])]
                scales = []
                for source_name, target_name, extension in zip(row['states'], move['states'], move['append']):
                    source, child = self.named[source_name], self.named[target_name]
                    lower, upper = extension_r_bounds(source.r_bounds, extension)
                    self.assertLessEqual(child.r_bounds[0], lower)
                    self.assertLessEqual(upper, child.r_bounds[1])
                    # Differentiate F_extension at the child's reference, then
                    # divide the parent normalizations. This uses a CF matrix.
                    transform = cf_matrix(extension)
                    eta = child.anchor
                    tail = (transform[0, 0]*eta + transform[0, 1]) / (transform[1, 0]*eta + transform[1, 1])
                    values = [derivative(extension, eta) * ((1+r*source.anchor)/(1+r*tail))**2
                              for r in source.r_bounds]
                    scales.append((min(values), max(values)))
                left, right = scales
                lower, upper = map(QQ, row['ratio'])
                if not left[0] == left[1] == right[0] == right[1]:
                    a, b = AA(D*left[0]).floor(), AA(D*left[1]).ceil()
                    c, d = AA(D*right[0]).floor(), AA(D*right[1]).ceil()
                    self.assertGreater(a, 0)
                    lower = QQ(AA(D*lower*c/b).floor()) / D
                    upper = QQ(AA(D*upper*d/a).ceil()) / D
                self.assertLessEqual(QQ(target['ratio'][0]), lower)
                self.assertLessEqual(upper, QQ(target['ratio'][1]))


if __name__ == '__main__':
    unittest.main()
