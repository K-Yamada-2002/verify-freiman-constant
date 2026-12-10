"""Check exact state data, candidate destinations, and input reproduction."""
from io import StringIO
from contextlib import redirect_stderr
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from sage.all import QQ, continued_fraction

from prepare import (DENOMINATOR, build_grids, candidate_extensions, compute_state_data, derivative_scale_bounds,
                     expand_transition_candidates, extension_r_bounds,
                     normalized_width_bounds, periodic_tail_value, prefix_state_key,
                     read_rows, read_states, read_successors, register_successors,
                     representative_prefixes, state_r_bounds,
                     tail_endpoints, write_header, write_ratio_cuts, write_relative_intervals,
                     write_state_data)
from verify import run, verify_table
from verify_intervals import check_ratio_bin

FORBIDDEN = ('31313',)
WORDS = ['', '1', '2', '3', '33']
HERE = Path(__file__).resolve().parents[1]


def state_blocks(text, candidate_count):
    """Read numeric state blocks independently of the generator's writers."""
    lines, cursor, blocks = text.splitlines(), 0, []
    while cursor < len(lines):
        header = list(map(int, lines[cursor + 1].split()))
        first_transition = cursor + 2 + header[-1]
        blocks.append({
            'state_data': lines[cursor:first_transition],
            'transitions': [None if line == '-1' else list(map(int, line.split()))
                            for line in lines[first_transition:first_transition + candidate_count]],
        })
        cursor = first_transition + candidate_count
    if cursor != len(lines):
        raise ValueError('Incomplete state block')
    return blocks


class StateDataTests(unittest.TestCase):
    def state_data(self, **options):
        key = prefix_state_key('33', 2, FORBIDDEN)
        return compute_state_data(key, '33', WORDS, FORBIDDEN, **options)

    def test_default_state_data_keeps_the_lower_endpoint_reference(self):
        result = self.state_data()
        xi, omega = tail_endpoints('33', '', FORBIDDEN)
        expected = [(omega - xi) * (1 + r * xi) / (1 + r * omega)
                    for r in result['r_bounds']]
        self.assertEqual(result['width_bounds'], (min(expected), max(expected)))
        self.assertEqual(result['anchor'], xi)
        self.assertEqual(result['anchor_id'], 0)

    def test_explicit_box_and_reference_do_not_change_interval_endpoints(self):
        original = self.state_data()
        zeta = periodic_tail_value('', '3')
        explicit = self.state_data(r_bounds=('3/10', '31/100'), anchor=zeta)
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
        result = self.state_data(r_bounds=('3/10', '3/10'), anchor=QQ('1/2'))
        self.assertEqual(result['width_bounds'][0], result['width_bounds'][1])

    def test_invalid_parameters_are_rejected(self):
        for interval in (('-1/10', '1/3'), ('1/3', '1/4'), ('1/3', '2'), ('1/3',)):
            with self.subTest(interval=interval), self.assertRaises(ValueError):
                self.state_data(r_bounds=interval)
        for anchor in (QQ(-1), QQ(2)):
            with self.subTest(anchor=anchor), self.assertRaises(ValueError):
                self.state_data(anchor=anchor)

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

    def test_writer_omits_a_child_box_that_loses_incoming_images(self):
        representatives = representative_prefixes(2, FORBIDDEN)
        key = prefix_state_key('33', 2, FORBIDDEN)
        output = StringIO()
        write_state_data(output, representatives, WORDS, FORBIDDEN, 0,
                         state_options={key: {'r_bounds': ('3/10', '3/10')}})
        blocks = state_blocks(output.getvalue(), len(WORDS))
        parent_id = sorted(representatives).index(key)
        self.assertIsNone(blocks[parent_id]['transitions'][WORDS.index('33')])
        with self.assertRaisesRegex(ValueError, 'unknown state key'):
            write_state_data(StringIO(), representatives, WORDS, FORBIDDEN, 0,
                             state_options={(999, 0, '33'): {}})


class NamedStateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.representatives = representative_prefixes(2, FORBIDDEN)
        cls.example = json.loads((HERE / 'doc/examples/states.json').read_text())

    def read(self, data):
        with tempfile.TemporaryDirectory(prefix='named-states-') as directory:
            path = Path(directory) / 'states.json'
            path.write_text(data if isinstance(data, str) else json.dumps(data))
            return read_states(path, self.representatives, FORBIDDEN)

    def test_names_get_distinct_ids_without_changing_ordinary_ids(self):
        states = self.read(self.example)
        ordinary = read_states(None, self.representatives, FORBIDDEN)
        self.assertEqual(states[:len(ordinary)], ordinary)
        self.assertEqual([state.id for state in states], list(range(len(states))))
        periodic, lower = states[-2:]
        self.assertEqual((periodic.id, lower.id), (22, 23))
        self.assertEqual((periodic.name, lower.name), ('periodic', 'lower'))
        self.assertEqual((periodic.key, periodic.word, periodic.r_bounds),
                         (lower.key, lower.word, lower.r_bounds))
        self.assertEqual(periodic.anchor, periodic_tail_value('', '3'))
        self.assertNotEqual(periodic.anchor, lower.anchor)
        self.assertEqual(periodic.anchor_record, {'preperiod': '', 'period': '3'})

    def test_identical_definitions_still_get_separate_ids(self):
        record = self.example['states']['lower']
        states = self.read({'states': {'a': record, 'b': record}})
        self.assertNotEqual(states[-2].id, states[-1].id)
        self.assertEqual(states[-2].anchor, states[-1].anchor)

    def test_point_box_rational_reference_and_prefix_containing_four(self):
        state = self.read({'states': {'entry': {'word': '4322',
                                              'r': ['30/73', '30/73'],
                                              'anchor': '1/2'}}})[-1]
        self.assertEqual(state.r_bounds, (QQ('30/73'), QQ('30/73')))
        self.assertEqual(state.anchor, QQ('1/2'))
        self.assertEqual(state.key, prefix_state_key('4322', 2, FORBIDDEN))

    def test_invalid_states_are_rejected(self):
        record = self.example['states']['lower']
        invalid = [[], {}, {'states': []}, {'states': {'': record}}]
        for change in ({'word': ''}, {'word': '3'}, {'word': '44'}, {'word': '31313'},
                       {'word': '30'}, {'r': [0.3, '1/3']}, {'r': [True, '1/3']},
                       {'r': ['1/3']}, {'r': ['1/3', '1/4']}, {'r': ['-1', '1']},
                       {'anchor': False}, {'anchor': '2'},
                       {'anchor': {'preperiod': '', 'period': ''}},
                       {'anchor': {'preperiod': '0', 'period': '3'}}, {'unknown': 0}):
            invalid.append({'states': {'bad': {**record, **change}}})
        invalid.append({'states': {'bad': {'word': '33', 'r': ['0', '1']}}})
        for data in invalid:
            with self.subTest(data=data), self.assertRaises(ValueError):
                self.read(data)

    def test_duplicate_json_names_are_rejected(self):
        record = json.dumps(self.example['states']['lower'])
        with self.assertRaisesRegex(ValueError, 'Duplicate JSON key'):
            self.read('{"states":{"same":' + record + ',"same":' + record + '}}')

    def test_numeric_blocks_preserve_ordinary_data_and_keep_named_identity(self):
        states = self.read(self.example)
        words = ['', '1', '2', '3']
        ordinary, combined = StringIO(), StringIO()
        write_state_data(ordinary, self.representatives, words, FORBIDDEN, 0)
        write_state_data(combined, self.representatives, words, FORBIDDEN, 0, states=states)
        self.assertTrue(combined.getvalue().startswith(ordinary.getvalue()))
        lines, cursor, blocks = combined.getvalue().splitlines(), 0, []
        for state in states:
            header = list(map(int, lines[cursor + 1].split()))
            first_transition = cursor + 2 + header[-1]
            transitions = [list(map(int, line.split())) if line != '-1' else None
                           for line in lines[first_transition:first_transition + len(words)]]
            if state.name is not None:
                self.assertEqual(transitions[0][0], state.id)
                self.assertEqual(transitions[0][2:5], [1, DENOMINATOR, DENOMINATOR])
                for word, transition in zip(words[1:], transitions[1:]):
                    child_key = prefix_state_key(state.word + word, 2, FORBIDDEN)
                    child = next(s for s in states if s.name is None and s.key == child_key)
                    self.assertEqual(transition[0], child.id)
                    lower, upper = derivative_scale_bounds(
                        state.word, word, state.r_bounds, FORBIDDEN,
                        parent_anchor=state.anchor, child_anchor=child.anchor)
                    self.assertEqual(transition[3:5], [(DENOMINATOR * lower).floor(),
                                                       (DENOMINATOR * upper).ceil()])
            blocks.append(lines[cursor:first_transition + len(words)])
            cursor = first_transition + len(words)
        self.assertEqual(cursor, len(lines))
        self.assertNotEqual(blocks[-2], blocks[-1])

    def test_ordinary_candidates_remain_unchanged(self):
        states = read_states(None, self.representatives, FORBIDDEN)
        pairs = [(0, 1, 0), (4, 4, 1)]
        words, expanded_pairs, targets = expand_transition_candidates(states, WORDS, pairs, FORBIDDEN)
        self.assertEqual((words, expanded_pairs, targets), (WORDS, pairs, [None] * len(WORDS)))
        self.assertEqual(extension_r_bounds((QQ('5/14'), QQ('9/23')), '1'),
                         (QQ('23/32'), QQ('14/19')))

    def test_variants_preserve_the_original_word_pairs_and_branch_flags(self):
        states = self.read(self.example)
        args = SimpleNamespace(length=2, lower_tail_depth=2, macro=False)
        old_words, old_pairs = candidate_extensions(args, self.representatives, FORBIDDEN)
        words, pairs, targets = expand_transition_candidates(states, old_words, old_pairs, FORBIDDEN)
        self.assertEqual(words[:len(old_words)], old_words)
        self.assertEqual(pairs[:len(old_pairs)], old_pairs)
        self.assertEqual(targets[:len(old_words)], [None] * len(old_words))
        self.assertEqual(len(set(zip(words, targets))), len(words))
        projected = {(old_words.index(words[i]), old_words.index(words[j]), flag)
                     for i, j, flag in pairs}
        self.assertEqual(projected, set(old_pairs))
        for left, right, flag in old_pairs:
            left_ids = [i for i, word in enumerate(words) if word == old_words[left]]
            right_ids = [i for i, word in enumerate(words) if word == old_words[right]]
            self.assertTrue({(i, j, flag) for i, j in product(left_ids, right_ids)} <= set(pairs))
        self.assertTrue(all(words[i] or words[j] for i, j, _ in pairs))

    def test_periodic_return_and_reference_changes_are_written_separately(self):
        states = self.read(self.example)
        words, pairs, targets = expand_transition_candidates(states, WORDS, [(4, 4, 0)], FORBIDDEN)
        output = StringIO()
        write_state_data(output, self.representatives, words, FORBIDDEN, 2,
                         states=states, extension_targets=targets)
        blocks = state_blocks(output.getvalue(), len(words))
        periodic, lower = states[-2:]
        periodic_slot = next(i for i, item in enumerate(zip(words, targets)) if item == ('33', periodic.id))
        lower_slot = next(i for i, item in enumerate(zip(words, targets)) if item == ('33', lower.id))
        self.assertIn((periodic_slot, lower_slot, 0), pairs)
        constant_tags = []
        for parent in states[-2:]:
            for slot, child in ((periodic_slot, periodic), (lower_slot, lower)):
                record = blocks[parent.id]['transitions'][slot]
                self.assertEqual(record[0], child.id)
                self.assertEqual(record[1], 1)  # '33' shares the minimizing tail's first digit.
                scale = derivative_scale_bounds(parent.word, '33', parent.r_bounds, FORBIDDEN,
                                                parent_anchor=parent.anchor, child_anchor=child.anchor)
                self.assertEqual(record[3:5], [(DENOMINATOR * scale[0]).floor(),
                                               (DENOMINATOR * scale[1]).ceil()])
                self.assertEqual(record[5:], blocks[parent.id]['transitions'][WORDS.index('33')][5:])
                if parent.id == child.id == periodic.id:
                    zeta = periodic_tail_value('', '3')
                    self.assertEqual(scale, (zeta**4, zeta**4))
                    self.assertGreater(record[2], 0)
                if record[2]:
                    constant_tags.append((record[2], scale[0]))
        self.assertEqual(len({tag for tag, _ in constant_tags}),
                         len({value for _, value in constant_tags}))
        # Empty-word variants can change reference without changing the interval.
        empty_slot = next(i for i, item in enumerate(zip(words, targets)) if item == ('', lower.id))
        record = blocks[periodic.id]['transitions'][empty_slot]
        self.assertEqual((record[0], record[1], record[5:]), (lower.id, 0, [0, 1]))
        self.assertNotEqual(record[3:5], [DENOMINATOR, DENOMINATOR])

    def test_narrow_destination_requires_whole_image_and_matching_suffix(self):
        states = self.read({'states': {'narrow': {
            'word': '33', 'r': ['30277/100000', '30278/100000'], 'anchor': None}}})
        words, _, targets = expand_transition_candidates(states, WORDS, [(4, 4, 0)], FORBIDDEN)
        narrow = states[-1]
        slot = next(i for i, item in enumerate(zip(words, targets)) if item == ('33', narrow.id))
        output = StringIO()
        write_state_data(output, self.representatives, words, FORBIDDEN, 0,
                         states=states, extension_targets=targets)
        blocks = state_blocks(output.getvalue(), len(words))
        ordinary = next(s for s in states if s.name is None and s.key == narrow.key)
        image = extension_r_bounds(ordinary.r_bounds, '33')
        self.assertLess(narrow.r_bounds[0], image[0])
        self.assertLess(image[0], narrow.r_bounds[1])
        self.assertGreater(image[1], narrow.r_bounds[1])
        self.assertIsNone(blocks[ordinary.id]['transitions'][slot])
        self.assertEqual(blocks[narrow.id]['transitions'][slot][0], narrow.id)
        empty_slot = next(i for i, item in enumerate(zip(words, targets))
                          if item == ('', ordinary.id))
        self.assertEqual(blocks[narrow.id]['transitions'][empty_slot][0], ordinary.id)
        wrong_key = next(s for s in states if s.key != narrow.key)
        self.assertIsNone(blocks[wrong_key.id]['transitions'][empty_slot])

    def test_illegal_appends_stay_unusable_for_every_target(self):
        states = self.read(self.example)
        words = ['', '3', '31313']
        words, pairs, targets = expand_transition_candidates(states, words, [(0, 1, 0), (0, 2, 0)], FORBIDDEN)
        self.assertEqual([word for word in words if word == '31313'], ['31313'])
        output = StringIO()
        write_state_data(output, self.representatives, words, FORBIDDEN, 0,
                         states=states, extension_targets=targets)
        blocks = state_blocks(output.getvalue(), len(words))
        self.assertTrue(all(block['transitions'][2] is None for block in blocks))
        parent = next(s for s in states if s.word == '3131')
        self.assertTrue(all(blocks[parent.id]['transitions'][i] is None
                            for i, word in enumerate(words) if word == '3'))

    def test_cli_and_metadata_reproduce_named_states(self):
        with tempfile.TemporaryDirectory(prefix='named-state-cli-') as directory:
            work = Path(directory)
            spec = work / 'states.json'
            spec.write_text(json.dumps(self.example))
            command = [sys.executable, '-B', str(HERE / 'prepare.py'), '--forbidden', '31313',
                       '--length', '1', '--lower-tail-depth', '0', '--grid', '4',
                       '--base', '3/2', '--low', '-1', '--high', '0']
            subprocess.run(command + ['--states', str(spec), '--output', str(work / 'first')],
                           check=True, capture_output=True, text=True)
            meta = json.loads((work / 'first.meta.json').read_text())
            self.assertEqual(meta['named_state_ids'], {'periodic': 22, 'lower': 23})
            self.assertEqual(len(meta['keys']), 24)
            self.assertEqual(len(meta['extension_targets']), len(meta['extensions']))
            self.assertTrue(any(target == 22 for target in meta['extension_targets']))
            self.assertEqual(meta['keys'][-2], meta['keys'][-1])
            self.assertEqual((work / 'first.dat').read_text().splitlines()[0].split()[1], '24')
            spec.unlink()
            regenerated = work / 'regenerated.json'
            regenerated.write_text(json.dumps({'states': meta['additional_states']}))
            subprocess.run(command + ['--states', str(regenerated), '--output', str(work / 'second')],
                           check=True, capture_output=True, text=True)
            for suffix in ('.dat', '.meta.json'):
                self.assertEqual((work / ('first' + suffix)).read_bytes(),
                                 (work / ('second' + suffix)).read_bytes())


class RowGridTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='row-grid-test-')
        self.addCleanup(self.temporary.cleanup)
        self.work = Path(self.temporary.name)
        self.spec = self.work / 'rows.json'
        self.example = json.loads((HERE / 'doc/examples/rows.json').read_text())
        self.spec.write_text(json.dumps(self.example))
        representatives = representative_prefixes(2, FORBIDDEN)
        self.states = read_states(self.spec, representatives, FORBIDDEN)
        self.args = SimpleNamespace(base=Fraction(3, 2), low=-1, high=0, grid=4)
        self.rows = read_rows(self.spec, self.states)

    def test_rows_return_named_pairs_and_exact_intervals(self):
        self.assertEqual(self.rows, [{'states': ['periodic', 'lower'],
                                     'ratio': (Fraction(3, 4), Fraction(5, 4)),
                                     'band': (Fraction(21, 128), Fraction(23, 128))}])
        self.assertEqual(read_rows(None, self.states), [])
        self.example.pop('rows')
        self.spec.write_text(json.dumps(self.example))
        self.assertEqual(read_rows(self.spec, self.states), [])

    def test_invalid_row_names_and_intervals_are_rejected(self):
        original = self.example['rows'][0]
        changes = [{'states': ['unknown', 'lower']}, {'states': [22, 23]},
                   {'states': ['periodic']}, {'ratio': [0.75, '5/4']},
                   {'ratio': [True, '5/4']}, {'ratio': ['0', '1']},
                   {'ratio': ['5/4', '3/4']}, {'ratio': ['3/4', '3/4']},
                   {'ratio': ['1/0', '2']}, {'band': ['-1/128', '1/8']},
                   {'band': ['1/8', '2']}, {'band': ['1/3', '2/3']},
                   {'band': ['0', '1/562949953421312']}]
        records = [None, {}, *({**original, **change} for change in changes)]
        for record in records:
            with self.subTest(record=record), self.assertRaises(ValueError):
                self.spec.write_text(json.dumps({**self.example, 'rows': [record]}))
                read_rows(self.spec, self.states)
        for records in (None, {}):
            with self.subTest(rows=records), self.assertRaises(ValueError):
                self.spec.write_text(json.dumps({**self.example, 'rows': records}))
                read_rows(self.spec, self.states)

    def test_grids_insert_cuts_and_preserve_existing_band_ids(self):
        cuts, bands = build_grids(self.args, self.rows * 2)
        self.assertEqual(cuts, list(map(Fraction, ('2/3', '3/4', '1', '5/4', '3/2'))))
        self.assertEqual(bands[:4], [(Fraction(0), Fraction(1)),
                                    (Fraction(0), Fraction(1, 2)),
                                    (Fraction(1, 4), Fraction(3, 4)),
                                    (Fraction(1, 2), Fraction(1))])
        self.assertEqual(bands[4:], [(Fraction(21, 128), Fraction(23, 128))])
        existing = [{'ratio': (Fraction(2, 3), Fraction(3, 2)), 'band': bands[1]}]
        self.assertEqual(build_grids(self.args, existing), build_grids(self.args, []))
        for ratio in ((Fraction(1, 2), Fraction(1)), (Fraction(1), Fraction(2))):
            with self.subTest(ratio=ratio), self.assertRaisesRegex(ValueError, 'outside the base grid'):
                build_grids(self.args, [{**self.rows[0], 'ratio': ratio}])

    def test_writers_use_actual_counts_and_exact_band_numerators(self):
        cuts, bands = build_grids(self.args, self.rows)
        output = StringIO()
        write_header(output, self.args, state_count=24, extension_count=4, pair_count=6,
                     bin_count=len(cuts) - 1, type_count=len(bands))
        write_relative_intervals(output, bands)
        write_ratio_cuts(output, cuts)
        lines = output.getvalue().splitlines()
        self.assertEqual(lines[0], 'FREIMAN_DYADIC_GRAPH_V2 24 4 -1 2 5 6')
        self.assertEqual(lines[5], '46179488366592 50577534877696')
        for cut, line in zip(cuts, lines[6:]):
            lo, hi = map(int, line.split())
            self.assertLessEqual(Fraction(lo, DENOMINATOR), cut)
            self.assertGreaterEqual(Fraction(hi, DENOMINATOR), cut)
            self.assertLessEqual(hi - lo, 1)

    def test_ratio_check_uses_inserted_cuts_and_includes_shared_boundaries(self):
        meta = {'low': -1, 'high': 2, 'base': '3/2', 'language': '31313',
                'ratio_cuts': ['2/3', '3/4', '1', '5/4', '3/2']}
        # Equal prefixes give S=1: shared boundary of refined labels 0 and 1.
        for label in (0, 1):
            check_ratio_bin({'a': '33', 'b': '33', 'bin': label}, meta)
        with self.assertRaisesRegex(ValueError, 'outside bin'):
            check_ratio_bin({'a': '33', 'b': '33', 'bin': 2}, meta)
        for cuts in (['2/3', '1'], ['0', '3/4', '1', '5/4', '3/2'],
                     ['2/3', '1', '3/4', '5/4', '3/2']):
            with self.subTest(cuts=cuts), self.assertRaisesRegex(ValueError, 'Invalid explicit ratio cuts'):
                check_ratio_bin({'a': '33', 'b': '33', 'bin': 1}, {**meta, 'ratio_cuts': cuts})
        check_ratio_bin({'a': '33', 'b': '33', 'bin': 0},
                        {'low': -1, 'high': 0, 'base': '3/2', 'language': '31313'})

    def test_cli_metadata_regenerates_rows_without_the_original_spec(self):
        command = [sys.executable, '-B', str(HERE / 'prepare.py'), '--forbidden', '31313',
                   '--length', '1', '--lower-tail-depth', '0', '--grid', '4',
                   '--base', '3/2', '--low', '-1', '--high', '0',
                   '--states', str(self.spec), '--output', str(self.work / 'refined')]
        subprocess.run(command, check=True, capture_output=True, text=True)
        meta = json.loads((self.work / 'refined.meta.json').read_text())
        self.assertEqual((meta['low'], meta['high'], meta['base_exponents']), (-1, 2, [-1, 0]))
        self.assertEqual(meta['ratio_cuts'], ['2/3', '3/4', '1', '5/4', '3/2'])
        self.assertEqual(meta['additional_rows'], self.example['rows'])
        size = len(meta['keys'])**2 * 4 * 5
        (self.work / 'refined.alive.bin').write_bytes(b'\x01' + b'\x00' * (size - 1))
        self.spec.unlink()
        replay_work = self.work / 'reproduced'
        replay_work.mkdir()

        def regenerate_only(command):
            if command[0] == sys.executable:
                return run(command)  # Run real regeneration; mock only C++ replay here.
            self.assertEqual(command[0], Path('mock-kernel'))
            Path(command[2]).write_text(json.dumps({'closed_family_found': True}))
            return ''

        with patch('verify.run', side_effect=regenerate_only), redirect_stderr(StringIO()):
            result = verify_table(self.work, 'refined', Path('mock-kernel'), replay_work)
        self.assertEqual(result['candidate_rows'], size)
        for suffix in ('.dat', '.meta.json'):
            self.assertEqual((self.work / ('refined' + suffix)).read_bytes(),
                             (replay_work / ('refined-input' + suffix)).read_bytes())


class SuccessorTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='successor-test-')
        self.addCleanup(self.temporary.cleanup)
        self.work = Path(self.temporary.name)
        self.spec = self.work / 'input.json'
        self.example = json.loads((HERE / 'doc/examples/successors.json').read_text())
        self.representatives = representative_prefixes(2, FORBIDDEN)
        self.load()

    def load(self):
        self.spec.write_text(json.dumps(self.example))
        self.states = read_states(self.spec, self.representatives, FORBIDDEN)
        self.rows = read_rows(self.spec, self.states)

    def candidates(self, length=1, depth=0):
        args = SimpleNamespace(length=length, lower_tail_depth=depth, macro=False)
        words, pairs = candidate_extensions(args, self.representatives, FORBIDDEN)
        return expand_transition_candidates(self.states, words, pairs, FORBIDDEN)

    def test_reader_keeps_append_words_and_optional_targets(self):
        self.assertEqual(self.rows[0]['successors'], self.example['rows'][0]['successors'])
        self.assertEqual(read_successors([{'append': ['', '3'], 'states': [None, 'lower']}],
                                        {'periodic', 'lower'}),
                         [{'append': ['', '3'], 'states': [None, 'lower']}])
        choices = [{'append': ['1', ''], 'states': ['ordinary', {'ordinary': True}]}]
        self.assertEqual(read_successors(choices, {'ordinary'}), choices)

    def test_invalid_successor_shapes_are_rejected(self):
        records = [None, {}, [None], [{}], [{'append': ['1', '2'], 'flag': 0}],
                   [{'append': '12'}], [{'append': ['1']}], [{'append': ['', '']}],
                   [{'append': [1, '2']}], [{'append': ['4', '2']}],
                   [{'append': ['0', '2']}], [{'append': ['1 ', '2']}],
                   [{'append': ['1', '2'], 'states': None}],
                   [{'append': ['1', '2'], 'states': ['lower']}],
                   [{'append': ['1', '2'], 'states': ['unknown', None]}],
                   [{'append': ['1', '2'], 'states': [22, 23]}],
                   [{'append': ['1', ''], 'states': [None, {}]}],
                   [{'append': ['1', ''], 'states': [None, {'ordinary': False}]}],
                   [{'append': ['1', ''], 'states': [None, {'ordinary': 1}]}],
                   [{'append': ['1', ''], 'states': [None, {'ordinary': 'true'}]}],
                   [{'append': ['1', ''], 'states': [None, {'ordinary': True, 'extra': 0}]}],
                   [{'append': ['', ''], 'states': [None, {'ordinary': True}]}]]
        for moves in records:
            with self.subTest(moves=moves), self.assertRaises(ValueError):
                read_successors(moves, {'periodic', 'lower'})

    def test_long_pairs_append_ids_once_and_preserve_all_existing_ids(self):
        words, pairs, targets = self.candidates()
        move = {'append': ['31', '321']}
        rows = [{**self.rows[0], 'successors': [move, move]}]
        new_words, new_pairs, new_targets = register_successors(
            self.states, words, pairs, targets, rows, FORBIDDEN)
        self.assertEqual(new_words, words + ['31', '321'])
        self.assertEqual(new_targets, targets + [None, None])
        self.assertEqual(new_pairs, pairs + [(len(words), len(words) + 1, 0)])
        self.assertEqual(register_successors(self.states, words, pairs, targets, [], FORBIDDEN),
                         (words, pairs, targets))

    def test_named_targets_reuse_candidates_and_add_an_unrestricted_pair(self):
        words, pairs, targets = self.candidates(length=2, depth=2)
        left = next(i for i, entry in enumerate(zip(words, targets)) if entry == ('33', 22))
        right = next(i for i, entry in enumerate(zip(words, targets)) if entry == ('33', 23))
        self.assertIn((left, right, 1), pairs)
        rows = [{**self.rows[0], 'successors': [self.rows[0]['successors'][1]]}]
        new_words, new_pairs, new_targets = register_successors(
            self.states, words, pairs, targets, rows, FORBIDDEN)
        self.assertEqual((new_words, new_targets), (words, targets))
        self.assertEqual(new_pairs, pairs + [(left, right, 0)])

    def test_writer_uses_requested_references_and_the_actual_child_endpoints(self):
        words, pairs, targets = self.candidates()
        words, pairs, targets = register_successors(
            self.states, words, pairs, targets, self.rows, FORBIDDEN)
        output = StringIO()
        write_state_data(output, self.representatives, words, FORBIDDEN, 0,
                         states=self.states, extension_targets=targets)
        blocks = state_blocks(output.getvalue(), len(words))
        named = {state.name: state for state in self.states if state.name is not None}
        ordinary = {state.key: state for state in self.states if state.name is None}
        for move in self.rows[0]['successors']:
            for source, extension, name in zip(self.rows[0]['states'], move['append'],
                                               move.get('states', [None, None])):
                parent = named[source]
                key = prefix_state_key(parent.word + extension, 2, FORBIDDEN)
                child = ordinary[key] if name is None else named[name]
                target = None if name is None else child.id
                slot = list(zip(words, targets)).index((extension, target))
                record = blocks[parent.id]['transitions'][slot]
                self.assertEqual(record[0], child.id)
                scale = derivative_scale_bounds(parent.word, extension, parent.r_bounds, FORBIDDEN,
                                                parent_anchor=parent.anchor, child_anchor=child.anchor)
                self.assertEqual(record[3:5], [(DENOMINATOR * scale[0]).floor(),
                                               (DENOMINATOR * scale[1]).ceil()])
                for endpoint_id, endpoint in zip(record[5:], tail_endpoints(parent.word, extension, FORBIDDEN)):
                    lo, hi = map(int, blocks[parent.id]['state_data'][2 + endpoint_id].split())
                    self.assertLessEqual(QQ((lo, DENOMINATOR)), endpoint)
                    self.assertGreaterEqual(QQ((hi, DENOMINATOR)), endpoint)

    def test_empty_extension_can_keep_or_change_reference(self):
        words, pairs, targets = self.candidates()
        moves = [{'append': ['', '33'], 'states': [None, 'periodic']},
                 {'append': ['', '33'], 'states': ['lower', None]}]
        rows = [{**self.rows[0], 'successors': moves}]
        words, pairs, targets = register_successors(self.states, words, pairs, targets, rows, FORBIDDEN)
        output = StringIO()
        write_state_data(output, self.representatives, words, FORBIDDEN, 0,
                         states=self.states, extension_targets=targets)
        blocks = state_blocks(output.getvalue(), len(words))
        default = list(zip(words, targets)).index(('', None))
        changed = list(zip(words, targets)).index(('', 23))
        self.assertEqual(blocks[22]['transitions'][default][0], 22)
        self.assertEqual(blocks[22]['transitions'][changed][0], 23)
        self.assertNotEqual(blocks[22]['transitions'][changed][3:5], [DENOMINATOR, DENOMINATOR])

    def test_empty_ordinary_selector_uses_the_ordinary_id_and_reference(self):
        words, pairs, targets = self.candidates()
        ordinary = next(state for state in self.states
                        if state.name is None and state.key == self.states[22].key)
        ordinary_slot = list(zip(words, targets)).index(('', ordinary.id))
        move = {'append': ['31', ''], 'states': [None, {'ordinary': True}]}
        rows = [{**self.rows[0], 'states': ['lower', 'periodic'], 'successors': [move, move]}]
        new_words, new_pairs, new_targets = register_successors(
            self.states, words, pairs, targets, rows, FORBIDDEN)
        self.assertEqual(new_words, words + ['31'])
        self.assertEqual(new_targets, targets + [None])
        self.assertEqual(new_pairs, pairs + [(len(words), ordinary_slot, 0)])
        output = StringIO()
        write_state_data(output, self.representatives, new_words, FORBIDDEN, 0,
                         states=self.states, extension_targets=new_targets)
        blocks = state_blocks(output.getvalue(), len(new_words))
        parent = self.states[22]
        record = blocks[parent.id]['transitions'][ordinary_slot]
        self.assertEqual(record[0], ordinary.id)
        default = blocks[parent.id]['transitions'][0]
        self.assertEqual(default[0], parent.id)
        self.assertEqual(record[5:], default[5:])  # Same cylinder, different reference.
        lower, upper = derivative_scale_bounds(parent.word, '', parent.r_bounds, FORBIDDEN,
                                               parent_anchor=parent.anchor, child_anchor=ordinary.anchor)
        self.assertEqual(record[3:5], [(DENOMINATOR * lower).floor(), (DENOMINATOR * upper).ceil()])
        self.assertNotEqual(record[3:5], [DENOMINATOR, DENOMINATOR])
        wrong = next(state for state in self.states if state.key != ordinary.key)
        self.assertIsNone(blocks[wrong.id]['transitions'][ordinary_slot])

    def test_nonempty_ordinary_selector_resolves_and_deduplicates_a_fixed_target(self):
        words, pairs, targets = self.candidates()
        move = {'append': ['33', '33'], 'states': [{'ordinary': True}, {'ordinary': True}]}
        rows = [{**self.rows[0], 'successors': [move, move]}]
        ordinary = next(state for state in self.states
                        if state.name is None and state.key == self.states[22].key)
        new_words, new_pairs, new_targets = register_successors(
            self.states, words, pairs, targets, rows, FORBIDDEN)
        self.assertEqual(new_words, words + ['33'])
        self.assertEqual(new_targets, targets + [ordinary.id])
        self.assertEqual(new_pairs, pairs + [(len(words), len(words), 0)])

    def test_empty_ordinary_selector_requires_the_whole_parent_r_interval(self):
        self.example['states']['periodic']['r'] = ['0', '1']
        self.example['rows'][0].update(
            states=['lower', 'periodic'],
            successors=[{'append': ['1', ''], 'states': [None, {'ordinary': True}]}])
        self.load()
        words, pairs, targets = self.candidates()
        with self.assertRaisesRegex(ValueError, 'r image does not fit'):
            register_successors(self.states, words, pairs, targets, self.rows, FORBIDDEN)

    def test_cli_metadata_preserves_ordinary_selector_at_both_precisions(self):
        spec = json.loads((HERE / 'doc/examples/ordinary_successor.json').read_text())
        self.spec.write_text(json.dumps(spec))
        for bits in (48, 56):
            with self.subTest(bits=bits):
                command = [sys.executable, '-B', str(HERE / 'prepare.py'), '--bits', str(bits),
                           '--forbidden', '31313', '--length', '1', '--lower-tail-depth', '0',
                           '--grid', '4', '--base', '3/2', '--low', '-1', '--high', '0',
                           '--states', str(self.spec)]
                first, second = self.work / f'ordinary-first-{bits}', self.work / f'ordinary-second-{bits}'
                subprocess.run(command + ['--output', str(first)], check=True, capture_output=True, text=True)
                meta = json.loads(first.with_suffix('.meta.json').read_text())
                self.assertEqual(meta['additional_rows'], spec['rows'])
                periodic = meta['named_state_ids']['periodic']
                ordinary = meta['keys'].index(meta['keys'][periodic])
                right = next(i for i, (word, target) in enumerate(zip(meta['extensions'], meta['extension_targets']))
                             if word == [] and target == ordinary)
                self.assertNotEqual(ordinary, periodic)
                self.assertIn([meta['extensions'].index([1]), right, 0], meta['pairs'])
                self.spec.unlink()
                self.spec.write_text(json.dumps({'states': meta['additional_states'], 'rows': meta['additional_rows']}))
                subprocess.run(command + ['--output', str(second)], check=True, capture_output=True, text=True)
                for suffix in ('.dat', '.meta.json'):
                    self.assertEqual(first.with_suffix(suffix).read_bytes(), second.with_suffix(suffix).read_bytes())

    def test_wrong_keys_narrow_targets_and_forbidden_appends_are_rejected(self):
        for name, word, interval, extension, error in (
                ('wrong', '22', None, '33', 'wrong key'),
                ('narrow', '33', ['3/10', '3/10'], '33', 'r image does not fit'),
                ('edge', '3131', None, '3', 'Illegal successor')):
            with self.subTest(name=name):
                key = prefix_state_key(word, 2, FORBIDDEN)
                record = {'word': word, 'r': interval or list(map(str, state_r_bounds(key, word))),
                          'anchor': None}
                self.example['states'][name] = record
                row = self.example['rows'][0]
                row['states'] = ['edge' if name == 'edge' else 'periodic', 'lower']
                move = {'append': [extension, '1']}
                if name != 'edge':
                    move['states'] = [name, None]
                row['successors'] = [move]
                self.load()
                words, pairs, targets = self.candidates()
                with self.assertRaisesRegex(ValueError, error):
                    register_successors(self.states, words, pairs, targets, self.rows, FORBIDDEN)

    def test_cli_metadata_preserves_successors_and_reproduces_candidate_ids(self):
        command = [sys.executable, '-B', str(HERE / 'prepare.py'), '--forbidden', '31313',
                   '--length', '1', '--lower-tail-depth', '0', '--grid', '4',
                   '--base', '3/2', '--low', '-1', '--high', '0', '--states', str(self.spec)]
        subprocess.run(command + ['--output', str(self.work / 'first')],
                       check=True, capture_output=True, text=True)
        meta = json.loads((self.work / 'first.meta.json').read_text())
        self.assertEqual(meta['additional_rows'], self.example['rows'])
        first = meta['extensions'].index([3, 1])
        second = meta['extensions'].index([3, 2, 1])
        self.assertIn([first, second, 0], meta['pairs'])
        self.spec.unlink()
        self.spec.write_text(json.dumps({'states': meta['additional_states'], 'rows': meta['additional_rows']}))
        subprocess.run(command + ['--output', str(self.work / 'second')],
                       check=True, capture_output=True, text=True)
        for suffix in ('.dat', '.meta.json'):
            self.assertEqual((self.work / ('first' + suffix)).read_bytes(),
                             (self.work / ('second' + suffix)).read_bytes())


if __name__ == '__main__':
    unittest.main()
