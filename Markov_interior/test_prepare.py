"""Check explicit state geometry with SageMath's exact arithmetic."""
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

from sage.all import QQ, continued_fraction

from prepare import (DENOMINATOR, candidate_extensions, derivative_scale_bounds,
                     normalized_width_bounds, periodic_tail_value, prefix_state_key,
                     read_states, representative_prefixes, state_geometry, state_r_bounds,
                     tail_endpoints, write_state_data)

FORBIDDEN = ('31313',)
WORDS = ['', '1', '2', '3', '33']
HERE = Path(__file__).resolve().parent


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


class NamedStateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.representatives = representative_prefixes(2, FORBIDDEN)
        cls.example = json.loads((HERE / 'examples/states.json').read_text())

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


if __name__ == '__main__':
    unittest.main()
