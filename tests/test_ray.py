"""Check the migrated finite chain and entrance failures, conditional on closure."""
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

from sage.all import AA, QQ

from prepare import build_grids, read_rows, read_states, representative_prefixes
from verify_intervals import check_lagrange_inclusion, check_row, check_target_intervals, verify_intervals

HERE = Path(__file__).resolve().parents[1]


class RayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ray = json.loads((HERE/'certificates/ray.json').read_text())
        endpoint_path = HERE/'certificates/freiman_endpoint.json'
        endpoint = json.loads(endpoint_path.read_text())
        states = read_states(endpoint_path, representative_prefixes(2, ('31313',)), ('31313',))
        settings = SimpleNamespace(base=Fraction(51,50), low=-155, high=154, grid=32)
        cuts, bands = build_grids(settings, read_rows(endpoint_path, states))
        cls.meta = json.loads((HERE/'certificates/original.meta.json').read_text())
        cls.meta.update(format='FREIMAN_DYADIC_GRAPH_V2_D56', dyadic_bits=56,
                        high=settings.low+len(cuts)-2, ratio_cuts=list(map(str,cuts)),
                        bands=[list(map(str,band)) for band in bands],
                        keys=[[s.key[0],s.key[1],list(map(int,s.key[2]))] for s in states],
                        prototypes=[list(map(int,s.word)) for s in states],
                        named_state_ids={s.name:s.id for s in states if s.name is not None},
                        additional_states=endpoint['states'], additional_rows=endpoint['rows'])
        # All-one bytes exercise row arithmetic only. No test treats this
        # synthetic family as closed; the command-line verifier must replay it.
        cls.alive = b'\x01' * (len(states)**2 * (len(cuts)-1) * len(bands))

    def table(self):
        return dict(meta=self.meta, alive=self.alive)

    def entrance(self):
        group = deepcopy(self.ray['endpoint'])
        row = next(row for row in group['rows'] if row.get('entrance') == 0)
        return row, group['entrances']

    def test_full_interval_entry_covers_cf_to_six_without_rounding(self):
        with tempfile.TemporaryDirectory(prefix='ray-interval-test-') as temporary:
            data = Path(temporary)
            meta = dict(self.meta, additional_rows=[])
            (data/'endpoint.meta.json').write_text(json.dumps(meta))
            (data/'endpoint.alive.bin').write_bytes(self.alive)
            (data/'ray.json').write_text(json.dumps(self.ray))
            report = verify_intervals(data, freiman_endpoint=True)
        claim = report['claims'][0]
        constant = (2221564096+283748*AA(462).sqrt())/491993569
        self.assertEqual(claim['interval'], [str(constant.radical_expression()), '6'])
        self.assertTrue(claim['in_M'])
        self.assertTrue(claim['in_L'])
        group = report['groups']['endpoint']
        self.assertEqual(group['lagrange_intervals'], group['merged_intervals'])
        margin = constant - 4*AA(462).sqrt()/19
        self.assertEqual(group['gluing_margin'], str(margin.radical_expression()))
        self.assertTrue(report['requires_fixed_table_replay'])
        self.assertEqual(report['groups']['endpoint']['row_count'], 85)
        self.assertEqual(len(self.ray['endpoint']['entrances']), 30)
        self.assertEqual(len(self.ray['endpoint']['rows']), 85)
        self.assertEqual(report['groups']['endpoint']['rows'], self.ray['endpoint']['rows'])

    def test_missing_endpoint_row_is_not_recreated_from_metadata(self):
        ray = deepcopy(self.ray)
        ray['endpoint']['rows'].pop(0)
        with tempfile.TemporaryDirectory(prefix='ray-no-endpoint-test-') as temporary:
            data = Path(temporary)
            (data/'endpoint.meta.json').write_text(json.dumps(self.meta))
            (data/'endpoint.alive.bin').write_bytes(self.alive)
            (data/'ray.json').write_text(json.dumps(ray))
            with self.assertRaisesRegex(ValueError, 'not fully covered'):
                verify_intervals(data, freiman_endpoint=True)

    def test_missing_certificate_does_not_fall_back_to_metadata(self):
        with tempfile.TemporaryDirectory(prefix='ray-missing-test-') as temporary:
            data = Path(temporary)
            (data/'endpoint.meta.json').write_text(json.dumps(self.meta))
            (data/'endpoint.alive.bin').write_bytes(self.alive)
            with self.assertRaises(FileNotFoundError):
                verify_intervals(data, freiman_endpoint=True)

    def test_empty_entrance_menu_and_wrong_id_are_rejected(self):
        row, entries = self.entrance()
        entries[0]['children'] = []
        with self.assertRaisesRegex(ValueError, 'do not cover'):
            check_row(row, self.table(), entrances=entries)
        with self.assertRaisesRegex(ValueError, 'Invalid entrance ID'):
            check_row(dict(row, entrance=True), self.table(), entrances=entries)

    def test_child_must_extend_the_parent_and_keep_its_center(self):
        for damage in ('append','prefix','center'):
            row, entries = self.entrance()
            child = entries[0]['children'][0]
            if damage == 'append':
                child['append'] = ['', '']
            elif damage == 'prefix':
                child['a'] = row['a']
            else:
                child['center'] = row['center']+1
            with self.subTest(damage=damage), self.assertRaises(ValueError):
                check_row(row, self.table(), entrances=entries)

    def test_child_requires_actual_adoption(self):
        row, entries = self.entrance()
        child = entries[0]['children'][0]
        bins, types = self.meta['high']-self.meta['low']+1, len(self.meta['bands'])
        offset = ((child['state_pair_id']*bins+child['bin']-self.meta['low'])*types+child['types'][0])
        alive = bytearray(self.alive)
        alive[offset] = 0
        with self.assertRaisesRegex(ValueError, 'not adopted'):
            check_row(row, dict(meta=self.meta,alive=alive), entrances=entries)

    def test_target_rejects_a_tiny_internal_gap_and_accepts_contact(self):
        constant = (2221564096+283748*AA(462).sqrt())/491993569
        groups = {'test': check_lagrange_inclusion(
            [(constant, QQ(5)), (QQ(5)+QQ(1)/10**50, QQ(7))], QQ(4))}
        # Even a gapless M cover must not conceal a gap in the L cover.
        groups['test']['merged_intervals'] = [(constant, QQ(7))]
        with self.assertRaisesRegex(ValueError, 'not fully covered'):
            check_target_intervals(groups, freiman_endpoint=True, target_upper=QQ(6))
        groups['test']['lagrange_intervals'][1] = (QQ(5),QQ(6))
        claim = check_target_intervals(groups, freiman_endpoint=True, target_upper=QQ(6))[0]
        self.assertEqual(claim['interval'], (constant,QQ(6)))


if __name__ == '__main__':
    unittest.main()
