"""Check concrete prefixes against selected ordinary and named table states."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from sage.all import AA, QQ, identity_matrix, matrix

from prepare import (periodic_tail_value, read_states, representative_prefixes,
                     tail_endpoints)
from verify_intervals import (check_prefix_r, check_ratio_bin, check_rows,
                              derivative_ratio, row_interval, state_id,
                              state_pair_ids, state_parameters)

HERE = Path(__file__).resolve().parents[1]
FORBIDDEN = ('31313',)


def derivative(word, anchor):
    """Differentiate the composed CF matrix, independently of convergents."""
    transform = identity_matrix(QQ, 2)
    for digit in word:
        transform *= matrix(QQ, [[0, 1], [1, int(digit)]])
    return abs(transform.det()) / (transform[1, 0] * anchor + transform[1, 1])**2


class InitialStateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = json.loads((HERE / 'doc/examples/states.json').read_text())
        representatives = representative_prefixes(2, FORBIDDEN)
        with tempfile.TemporaryDirectory(prefix='initial-state-test-') as temporary:
            path = Path(temporary) / 'states.json'
            path.write_text(json.dumps(spec))
            states = read_states(path, representatives, FORBIDDEN)
        cls.base_meta = {
            'language': '31313', 'memory': 2,
            'keys': [[matched, parity, list(map(int, suffix))]
                     for matched, parity, suffix in (state.key for state in states)],
            'prototypes': [list(map(int, state.word)) for state in states],
            'named_state_ids': {state.name: state.id for state in states if state.name is not None},
            'additional_states': spec['states'], 'bands': [['0', '1']],
        }

    def setUp(self):
        self.meta = deepcopy(self.base_meta)
        self.count = len(self.meta['keys'])
        self.row = {'a': '3333', 'b': '3333', 'center': 4, 'band': ['0', '1'],
                    'state_pair_id': 22 * self.count + 23, 'types': [0]}

    def strict_bin(self):
        left = periodic_tail_value('', '3')
        right = tail_endpoints('33', '', FORBIDDEN)[0]
        scale = derivative('3333', right) / derivative('3333', left)
        d = 1 << 24
        lower = QQ((int((scale * d).floor()) - 1, d))
        upper = QQ((int((scale * d).ceil()) + 1, d))
        self.assertLess(1, lower)
        self.assertLess(lower, scale)
        self.assertLess(scale, upper)
        self.assertLess(upper, 2)
        self.meta.update(low=0, high=2, base='3/2',
                         ratio_cuts=['1/2', str(lower), str(upper), '2'])
        self.row['bin'] = 1
        return scale

    def test_pair_id_selects_named_states_despite_identical_keys(self):
        ordinary = state_id('3333', self.meta)
        self.assertLess(ordinary, 22)
        self.assertEqual(state_id('3333', self.meta, 22), 22)
        self.assertEqual(state_id('4333', self.meta, 23), 23)
        self.assertEqual(state_pair_ids(self.row, self.meta), (22, 23))
        for word in ('22', '333', '31313', '', '30', None):
            with self.subTest(word=word), self.assertRaises(ValueError):
                state_id(word, self.meta, 22)

    def test_invalid_pair_ids_are_rejected(self):
        for pair in (-1, self.count**2, True, 1.0, '551', None, 0):
            with self.subTest(pair=pair), self.assertRaises(ValueError):
                state_pair_ids({**self.row, 'state_pair_id': pair}, self.meta)

    def test_selected_parameters_use_periodic_null_and_rational_references(self):
        bounds, reference = state_parameters(22, self.meta)
        self.assertEqual(bounds, (QQ('13/43'), QQ('19/62')))
        self.assertEqual(reference, periodic_tail_value('', '3'))
        lower_bounds, lower_reference = state_parameters(23, self.meta)
        self.assertEqual(lower_bounds, bounds)
        self.assertEqual(lower_reference, tail_endpoints('33', '', FORBIDDEN)[0])
        self.meta['additional_states']['periodic']['anchor'] = '1/2'
        self.assertEqual(state_parameters(22, self.meta)[1], AA(QQ('1/2')))

    def test_point_box_is_checked_instead_of_the_ordinary_suffix_box(self):
        self.meta['additional_states']['periodic']['r'] = ['3/10', '3/10']
        check_prefix_r('33', 22, self.meta)
        with self.assertRaisesRegex(ValueError, 'outside state 22'):
            check_prefix_r('3333', 22, self.meta)
        ordinary = state_id('33', self.meta)
        with self.assertRaises(ValueError):
            check_prefix_r('33', ordinary, self.meta)
        self.meta['additional_states']['periodic']['r'] = ['33/109', '33/109']
        check_prefix_r('3333', 22, self.meta)

    def test_inconsistent_named_parameters_are_rejected(self):
        for change in ({'r': ['1/3', '1/4']}, {'r': ['-1', '1']},
                       {'r': ['1/3']}, {'anchor': '2'}, {'word': '22'}):
            meta = deepcopy(self.meta)
            meta['additional_states']['periodic'].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                state_parameters(22, meta)
        meta = deepcopy(self.meta)
        del meta['named_state_ids']['periodic']
        with self.assertRaisesRegex(ValueError, 'Missing named definition'):
            state_parameters(22, meta)
        meta = deepcopy(self.meta)
        meta['named_state_ids']['lower'] = 22
        with self.assertRaisesRegex(ValueError, 'Multiple named states'):
            state_parameters(22, meta)

    def test_derivative_ratio_matches_matrix_derivatives_at_selected_references(self):
        left, right = periodic_tail_value('', '3'), QQ('1/2')
        a, b = '3333', '1333'
        expected = derivative(b, right) / derivative(a, left)
        self.assertEqual(derivative_ratio(a, b, FORBIDDEN, left_anchor=left, right_anchor=right), expected)
        self.assertNotEqual(expected, derivative_ratio(a, b, FORBIDDEN))
        self.assertEqual(derivative_ratio('3333', '333333', FORBIDDEN,
                                         left_anchor=left, right_anchor=left), left**4)

    def test_ratio_bin_depends_on_selected_states_even_when_prefixes_agree(self):
        self.strict_bin()
        check_ratio_bin(self.row, self.meta)
        for pair in (23 * self.count + 23, 23 * self.count + 22):
            with self.subTest(pair=pair), self.assertRaisesRegex(ValueError, 'outside bin'):
                check_ratio_bin({**self.row, 'state_pair_id': pair}, self.meta)

    def test_row_check_uses_the_named_adoption_byte_and_keeps_physical_endpoints(self):
        self.strict_bin()
        size = self.count**2 * 3
        selected = self.row['state_pair_id'] * 3 + self.row['bin']
        alive = bytearray(size)
        alive[selected] = 1
        roots = {'original': {'rows': [self.row]}, 'table': {'rows': []}}
        tables = {name: {'meta': self.meta, 'alive': bytes(alive)} for name in ('original', 'table')}
        result = check_rows(roots, tables)
        self.assertEqual(result['original'], [row_interval(self.row, self.meta)])
        ordinary = state_id('3333', self.meta)
        self.assertEqual(row_interval(self.row, self.meta),
                         row_interval({**self.row, 'state_pair_id': ordinary * self.count + ordinary}, self.meta))
        # Adoption of an ordinary alias must not stand in for the selected named row.
        alive[selected] = 0
        alive[(ordinary * self.count + ordinary) * 3 + self.row['bin']] = 1
        tables['original']['alive'] = bytes(alive)
        with self.assertRaisesRegex(ValueError, 'not adopted'):
            check_rows(roots, tables)


if __name__ == '__main__':
    unittest.main()
