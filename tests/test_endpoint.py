"""Check the five endpoint definitions independently of an adoption search."""
from copy import deepcopy
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from sage.all import AA, QQ, identity_matrix, matrix

from prepare import (extension_r_bounds, read_anchor, read_rows, read_states,
                     representative_prefixes, tail_endpoints)
from verify_intervals import (NoncentralBounds, check_lagrange_inclusion, check_markov_intervals,
                              check_noncentral_bounds, check_target_intervals, prefix_r,
                              verify_intervals)
import verify

HERE = Path(__file__).resolve().parents[1]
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
        cuts = sorted({QQ(x) for row in cls.rows for x in row['ratio']} | {QQ('1/2'), QQ(10)})
        cls.meta = dict(language='31313', memory=2, low=0, high=len(cuts)-2,
                        ratio_cuts=list(map(str, cuts)), bands=[['0','1/8'], ['21/128','23/128']],
                        keys=[[s.key[0], s.key[1], list(map(int,s.key[2]))] for s in cls.states],
                        prototypes=[list(map(int,s.word)) for s in cls.states],
                        named_state_ids={s.name:s.id for s in cls.states if s.name is not None},
                        additional_states=cls.spec['states'], additional_rows=cls.spec['rows'])
        # Concrete certificate row in this small test grid: its ratio is in bin 1.
        cls.row = dict(a='32113', b='4322', center=4, band=['0','1/8'],
                       state_pair_id=727, bin=1, types=[0])

    def table(self, meta=None, row=None):
        """Mark only the concrete endpoint byte; this is not a closed family."""
        meta = deepcopy(self.meta if meta is None else meta)
        cuts = list(map(QQ, meta['ratio_cuts']))
        bins, types = len(cuts)-1, len(meta['bands'])
        alive = bytearray(len(meta['keys'])**2 * bins * types)
        row = self.row if row is None else row
        for kind in row['types']:
            index = ((row['state_pair_id']*bins+row['bin']-meta['low'])*types+kind)
            alive[index] = 1
        return dict(meta=meta, alive=alive)

    def test_endpoint_checks_exact_left_and_all_noncentral_positions(self):
        row, groups = self.markov(self.table())
        claim = check_target_intervals(groups, freiman_endpoint=True)[0]
        constant = (2221564096 + 283748*AA(462).sqrt()) / 491993569
        self.assertEqual(claim['interval'][0], constant)
        self.assertGreater(claim['interval'][1], constant)
        self.assertTrue(claim['in_L'])
        record = groups['test']['upper_bound_records'][0]
        self.assertEqual(record['delta'], 0)
        self.assertEqual(record['theta'], record['core_upper'])
        self.assertLess(record['theta'], constant)
        self.assertEqual(row['state_pair_id'], 727)

    def markov(self, table, row=None):
        """Run interval and gluing checks; the synthetic table has no closure proof."""
        row = deepcopy(self.row if row is None else row)
        roots = {'schema': 'test_roots', 'test': {'rows': [row]}}
        groups = check_markov_intervals(roots, {'test': table})
        for group in groups.values():
            group.update(check_lagrange_inclusion(group['merged_intervals'], group['legal_upper_bound']))
        return row, groups

    def test_missing_endpoint_adoption_and_bad_array_size_are_rejected(self):
        for bad_size in (False, True):
            table = self.table()
            table['alive'] = bytes(len(table['alive']) - int(bad_size))
            with self.subTest(bad_size=bad_size), self.assertRaises(ValueError):
                self.markov(table)

    def test_wrong_r_and_reference_are_rejected(self):
        for change in ({'r':['1/3','1/3']}, {'anchor':{'preperiod':'','period':'3'}}):
            table = self.table()
            table['meta']['additional_states']['endpoint_0_left'].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.markov(table)

    def test_wrong_concrete_bin_and_invalid_cuts_are_rejected(self):
        table = self.table()
        with self.assertRaisesRegex(ValueError, 'outside bin'):
            self.markov(table, dict(self.row, bin=0))
        table = self.table()
        table['meta']['ratio_cuts'][1] = table['meta']['ratio_cuts'][0]
        with self.assertRaisesRegex(ValueError, 'Invalid explicit ratio cuts'):
            self.markov(table)

    def test_inward_shifted_band_does_not_certify_the_endpoint(self):
        meta = deepcopy(self.meta)
        meta['bands'].append(['1/64','1/8'])
        row = dict(self.row, band=['1/64','1/8'], types=[2])
        _, groups = self.markov(self.table(meta, row), row)  # Still a valid M interval.
        with self.assertRaisesRegex(ValueError, 'start exactly at c_F'):
            check_target_intervals(groups, freiman_endpoint=True)

    def test_boundary_excess_at_both_ends(self):
        forbidden = ('31313',)
        bounds = NoncentralBounds(forbidden)
        # These four-digit continuations attain the worst lower and upper
        # excesses, respectively. Compute the inward values by matrix action.
        for near, other, first, lower in [('12', '21', '1313', True),
                                           ('121', '13', '3131', False)]:
            with self.subTest(near=near):
                m = cf_matrix(near[::-1] + '4' + other)
                inward = [(m[0,0]*t + m[0,1]) / (m[1,0]*t + m[1,1])
                          for t in tail_endpoints(other, '', forbidden)]
                legal = tail_endpoints(first[::-1], '', forbidden)
                expected = min(legal) - min(inward) if lower else max(inward) - max(legal)
                self.assertGreater(expected, 0)
                self.assertEqual(bounds.boundary_excess(near, other, 4), expected)

    def test_boundary_excess_can_determine_theta_on_either_side(self):
        # Only the '12' side contributes. Swapping the words must leave
        # the bound unchanged, including the clipping of the test interval.
        rows = [dict(a='12', b='21', center=4), dict(a='21', b='12', center=4)]
        groups = check_noncentral_bounds({'test': {'rows': rows}}, {'test': self.table()},
                                         {'test': [(QQ(4), QQ(6))] * 2})
        records = groups['test']['upper_bound_records']
        self.assertEqual(len(records), 2)
        delta = NoncentralBounds(('31313',)).boundary_excess('12', '21', 4)
        self.assertGreater(delta, 0)
        theta = 4*AA(462).sqrt()/19 + delta
        for record in records:
            self.assertEqual(record['delta'], delta)
            self.assertLess(record['core_upper'], theta)
            self.assertEqual(record['theta'], theta)
        self.assertEqual(groups['test']['intervals'], [(theta, QQ(6))] * 2)

    def test_below_ray_positive_excess_is_dominated_by_core(self):
        # Appendix B, row 18. The inward range extends just below the
        # compatible range, but B + delta is still below the core maximum.
        row = dict(a='1213', b='131211', center=3)
        table = {'meta': {'language': '31313,13131'}}
        group = check_noncentral_bounds({'test': {'rows': [row]}}, {'test': table},
                                        {'test': [(QQ(4), QQ(5))]})['test']
        record = group['upper_bound_records'][0]
        self.assertGreater(record['delta'], QQ(2)/10**6)
        self.assertLess(record['delta'], QQ(3)/10**6)
        self.assertLess(group['legal_upper_bound'] + record['delta'], record['core_upper'])
        self.assertEqual(record['theta'], record['core_upper'])

    def test_large_noncentral_bound_is_rejected(self):
        with patch.object(NoncentralBounds, 'boundary_excess', return_value=QQ(1)):
            with self.assertRaisesRegex(ValueError, 'Noncentral bound leaves no interval'):
                self.markov(self.table())

    def test_noncentral_clipping_is_common_and_endpoint_condition_is_a_target(self):
        _, groups = self.markov(self.table())
        lower, upper = groups['test']['intervals'][0]
        theta = (lower + upper) / 2
        with patch.object(NoncentralBounds, 'core_upper', return_value=theta):
            _, clipped = self.markov(self.table())
        self.assertEqual(clipped['test']['intervals'], [(theta, upper)])
        with self.assertRaisesRegex(ValueError, 'start exactly at c_F'):
            check_target_intervals(clipped, freiman_endpoint=True)
        # theta=c_F keeps the endpoint. Gluing separately uses B<c_F, not theta<c_F.
        with patch.object(NoncentralBounds, 'core_upper', return_value=lower):
            _, touching = self.markov(self.table())
        self.assertEqual(check_target_intervals(touching, freiman_endpoint=True)[0]['interval'],
                         (lower, upper))

    def test_endpoint_target_rejects_a_gap_below_decimal_resolution(self):
        constant = (2221564096 + 283748*AA(462).sqrt()) / 491993569
        shifted = constant + QQ(1)/10**50
        self.assertEqual(float(shifted), float(constant))
        groups = {'test': check_lagrange_inclusion([(shifted, constant+1)], QQ(4))}
        with self.assertRaisesRegex(ValueError, 'start exactly at c_F'):
            check_target_intervals(groups, freiman_endpoint=True)

    def test_endpoint_driver_stops_before_math_if_fixed_replay_fails(self):
        with tempfile.TemporaryDirectory(prefix='endpoint-driver-test-') as temporary:
            work = Path(temporary)
            prefix, alive = work/'input', work/'alive.bin'
            prefix.with_suffix('.dat').write_text('unused: replay is forced to fail')
            prefix.with_suffix('.meta.json').write_text(json.dumps(dict(
                format='FREIMAN_DYADIC_GRAPH_V2_D56', dyadic_bits=56)))
            alive.write_bytes(b'\x01')
            with patch('verify.compile_kernel', return_value=work/'kernel'), \
                 patch('verify.verify_table', side_effect=RuntimeError('closure failed')), \
                 patch('verify_intervals.verify_intervals') as intervals:
                with self.assertRaisesRegex(RuntimeError, 'closure failed'):
                    verify.verify(endpoint=prefix, alive_path=alive)
                intervals.assert_not_called()

    def test_common_interval_entry_reads_endpoint_files_without_rounding(self):
        table = self.table()
        table['meta'].update(format='FREIMAN_DYADIC_GRAPH_V2_D56', dyadic_bits=56)
        table['meta']['additional_rows'] = []  # Verification rows come only from JSON.
        with tempfile.TemporaryDirectory(prefix='endpoint-interval-test-') as temporary:
            data = Path(temporary)
            (data/'endpoint.meta.json').write_text(json.dumps(table['meta']))
            (data/'endpoint.alive.bin').write_bytes(table['alive'])
            certificate = {'schema': 'markov_interior_roots_v2',
                           'endpoint': {'language': '31313', 'rows': [self.row]}}
            (data/'ray.json').write_text(json.dumps(certificate))
            report = verify_intervals(data, freiman_endpoint=True)
        constant = (2221564096 + 283748*AA(462).sqrt()) / 491993569
        self.assertEqual(report['claims'][0]['interval'][0], str(constant.radical_expression()))
        self.assertTrue(report['claims'][0]['in_L'])
        group = report['groups']['endpoint']
        self.assertEqual(group['lagrange_intervals'], group['merged_intervals'])
        self.assertTrue(report['requires_fixed_table_replay'])
        self.assertEqual(report['groups']['endpoint']['rows'][0]['state_pair_id'], 727)

    def test_references_and_actual_prefix_parameters(self):
        self.assertEqual((len(self.states), len(self.named), len(self.rows)), (32, 10, 5))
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

    def test_thesis_intervals_are_preserved_by_conversion(self):
        from tools.convert_endpoint import convert
        source = json.loads((HERE / 'tools/data/endpoint.json').read_text())
        self.assertEqual(convert(source), self.spec)
        common = (QQ(30277)/100000, QQ(30281)/100000)
        for row in self.rows[3:]:
            for name in row['states']:
                self.assertEqual(self.named[name].r_bounds, common)
        # Narrow V3 past the image from g0. The published cuts must stay fixed.
        source['rows'][3]['ratio'][0] = '8.431922'
        with self.assertRaisesRegex(ValueError, 'g0 does not fit g3'):
            convert(source)

    def test_saved_tables_restrict_candidates_by_source(self):
        """Check effective numeric pairs, including moves with an empty side."""
        from itertools import product
        from collections import Counter

        words = [''.join(w) for n in range(4) for w in product('123', repeat=n)]
        short = {(a, b) for a in words for b in words if 1 <= len(a)+len(b) <= 3}
        self.assertEqual(len(short), 141)
        for name in ('original', 'table', 'endpoint'):
            stem = HERE / 'certificates' / name
            meta = json.loads(stem.with_suffix('.meta.json').read_text())
            digits = [''.join(map(str, w)) for w in meta['extensions']]
            pairs = meta['pairs']
            self.assertEqual({(digits[i], digits[j]) for i, j, _ in pairs[:141]}, short)
            self.assertTrue(all(flag == 0 for _, _, flag in pairs))
            if name != 'endpoint':
                self.assertEqual(len(pairs), 141)
                continue

            lines = iter(stem.with_suffix('.dat').read_text().splitlines())
            _, n, e, lo, hi, t, p = next(lines).split()
            self.assertEqual((int(n), int(p)), (32, 141+219))
            for _ in range(int(t)):
                next(lines)
            self.assertEqual([list(map(int, next(lines).split())) for _ in pairs], pairs)
            for _ in range(int(hi)-int(lo)+2):
                next(lines)
            allowed = []
            for parent in range(int(n)):
                next(lines)
                for _ in range(int(next(lines).split()[-1])):
                    next(lines)
                targets = [int(next(lines).split()[0]) for _ in range(int(e))]
                allowed.append(targets)
                self.assertEqual(targets[0], parent)
                if parent < 22:
                    self.assertTrue(all(j < 22 for j in targets))
                    self.assertTrue(all(j == -1 for j in targets[40:]))
                else:
                    self.assertTrue(all(j == -1 for j in targets[1:40]))
            self.assertIsNone(next(lines, None))
            ids = meta['named_state_ids']
            for row in self.rows:
                left, right = (ids[k] for k in row['states'])
                actual = Counter((digits[i], digits[j]) for i, j, _ in pairs
                                 if allowed[left][i] >= 0 and allowed[right][j] >= 0)
                self.assertEqual(actual, Counter(tuple(move['append']) for move in row['successors']))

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
                    # The decimal parent cuts need outward rounding in the kernel.
                    lower, upper = (D*lower).floor()/QQ(D), (D*upper).ceil()/QQ(D)
                    lower = QQ(AA(D*lower*c/b).floor()) / D
                    upper = QQ(AA(D*upper*d/a).ceil()) / D
                self.assertLessEqual(QQ(target['ratio'][0]), lower)
                self.assertLessEqual(upper, QQ(target['ratio'][1]))


class VerificationCommandTests(unittest.TestCase):
    def test_default_driver_replays_all_three_tables_before_interval_checks(self):
        for tables_only in (False, True):
            events = []

            def compile_kernel(bits, work):
                events.append(('compile', bits))
                return work/f'kernel-{bits}'

            def replay(data, name, binary, work):
                events.append(('replay', name))
                return {'adopted_rows': 1}

            def intervals(data, *, freiman_endpoint):
                events.append(('intervals', freiman_endpoint))
                return dict(passed=True, claims=[{'name': 'all targets'}])

            with self.subTest(tables_only=tables_only), \
                 patch('verify.compile_kernel', side_effect=compile_kernel), \
                 patch('verify.verify_table', side_effect=replay), \
                 patch('verify_intervals.verify_intervals', side_effect=intervals):
                report = verify.verify(tables_only=tables_only)
            expected = [('compile', 48), ('replay', 'original'), ('replay', 'table'),
                        ('compile', 56), ('replay', 'endpoint')]
            if not tables_only:
                expected.append(('intervals', False))
            self.assertEqual(events, expected)
            self.assertEqual(list(report['tables']), ['original', 'table', 'endpoint'])
            self.assertEqual(report['interval_proof'] is None, tables_only)

    def test_default_driver_rejects_a_failed_freiman_replay(self):
        with patch('verify.compile_kernel', return_value=Path('unused-kernel')), \
             patch('verify.verify_table', side_effect=[{}, {}, RuntimeError('endpoint closure failed')]), \
             patch('verify_intervals.verify_intervals') as intervals:
            with self.assertRaisesRegex(RuntimeError, 'endpoint closure failed'):
                verify.verify()
            intervals.assert_not_called()

    def test_default_driver_requires_the_freiman_input(self):
        with tempfile.TemporaryDirectory(prefix='missing-freiman-test-') as temporary:
            data = Path(temporary)
            for name in ('original', 'table'):
                (data/(name+'.meta.json')).write_bytes((HERE/'certificates'/(name+'.meta.json')).read_bytes())
            with patch('verify.compile_kernel', return_value=Path('unused-kernel')), \
                 patch('verify.verify_table', return_value={}), \
                 patch('verify_intervals.verify_intervals') as intervals:
                with self.assertRaises(FileNotFoundError):
                    verify.verify(data)
                intervals.assert_not_called()

    def test_endpoint_option_uses_common_driver_and_saves_report(self):
        with tempfile.TemporaryDirectory(prefix='endpoint-cli-test-') as temporary:
            output = Path(temporary)/'report.json'
            arguments = ['verify.py', '--endpoint', 'input', '--alive', 'search.alive.bin',
                         '--output', str(output)]
            report = dict(passed=True, scope='CLI routing test')
            with patch.object(sys, 'argv', arguments), redirect_stdout(StringIO()), \
                 patch('verify.verify', return_value=report) as driver:
                verify.main()
                driver.assert_called_once_with(verify.HERE/'certificates', False,
                                               endpoint=Path('input').resolve(),
                                               alive_path=Path('search.alive.bin').resolve(), ray_path=None)
            self.assertEqual(json.loads(output.read_text()), report)

    def test_original_data_and_tables_only_options_keep_their_behavior(self):
        with patch.object(sys, 'argv', ['verify.py', '--data', 'inputs', '--tables-only']), \
             patch('verify.verify', return_value=dict(passed=True)) as driver, redirect_stdout(StringIO()):
            verify.main()
            driver.assert_called_once_with(Path('inputs').resolve(), True, endpoint=None, alive_path=None, ray_path=None)

    def test_conflicting_or_incomplete_options_are_rejected(self):
        for options in (['--endpoint','input'], ['--alive','alive.bin'],
                        ['--endpoint','input','--alive','alive.bin','--tables-only'],
                        ['--endpoint','input','--alive','alive.bin','--data','inputs'],
                        ['--ray','ray.json']):
            with self.subTest(options=options), patch.object(sys, 'argv', ['verify.py', *options]), \
                 patch('verify.verify') as driver, \
                 redirect_stderr(StringIO()), self.assertRaises(SystemExit) as error:
                verify.main()
            self.assertEqual(error.exception.code, 2)
            driver.assert_not_called()

if __name__ == '__main__':
    unittest.main()
