"""Small regression tests for the TeX reader and the replay records."""
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import paper_rows
import paper_tables as replay


class Appendices(unittest.TestCase):
    source = paper_rows.PAPER.read_text()

    def test_first_row_and_groups(self):
        groups = paper_rows.parse_appendices(self.source)
        self.assertEqual({k: len(v) for k, v in groups.items()},
                         {'endpoint': 54, 'original': 14, 'table': 10})
        row, lo, hi = groups['endpoint'][1]
        self.assertEqual(row, ('32113', '4322', 4, 0, Fraction(1, 8)))
        self.assertEqual(lo, paper_rows.FREIMAN)
        self.assertEqual(hi, paper_rows.rational(462, '4.527851451'))

    def test_invalid_row_selection(self):
        initial = '1 & 1 & 32113 & 4322'
        self.assertEqual(self.source.count(initial), 1)
        for changed in ['1 & 13 & 32113 & 4322', '1 & 2 & 32113 & 4322',
                        '5 & 1 & 32113 & 4322', '']:
            with self.subTest(row=changed), self.assertRaises(ValueError):
                paper_rows.parse_appendices(self.source.replace(initial, changed))

    def test_labels_are_unique(self):
        label = r'\label{tab:below-ray}'
        for replacement in ('', label + label):
            with self.subTest(label=replacement), self.assertRaises(ValueError):
                paper_rows.parse_appendices(self.source.replace(label, replacement))


class Replay(unittest.TestCase):
    # A complete miniature run, with one empty geometry inside a shard.
    lines = [
        'geometry=0 rows=2 cells=1 selected_vertices=3 path_nodes=4 elapsed_ms=8',
        'geometry=1 rows=2 cells=1 selected_vertices=3 path_nodes=4 elapsed_ms=9',
        'geometry=2 rows=3 cells=2 selected_vertices=5 path_nodes=6 elapsed_ms=10',
        'geometry=3 rows=4 cells=3 selected_vertices=6 path_nodes=7 elapsed_ms=11',
        'accepted geometries=[0,4) adopted_rows=4 adopted_cells=3',
    ]

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        directory = Path(tmp.name)
        folder = directory / 'test'
        witnesses = folder / 'witnesses'
        witnesses.mkdir(parents=True)
        for i in range(4):
            (witnesses / f'geometry_{i}.bin').write_bytes(bytes([i]))
        self.log = folder / '0-4.log'
        self.log.write_text('\n'.join(self.lines) + '\n')
        (directory / 'test.dat').write_text('data')
        (directory / 'test.alive.bin').write_bytes(bytes([1, 1, 0, 0, 1, 0, 0, 1]))
        checker = directory / 'checker'
        checker.write_bytes(b'program')
        mocks = patch.multiple(replay, CERTS=directory, WORK=directory, REPLAY=checker,
                               TABLES={'test': (2, 1, 2, 4)})
        mocks.start()
        self.addCleanup(mocks.stop)
        record = replay.read_log(self.log, 0, 4, replay.counts('test'))
        self.saved = folder / 'verified.json'
        self.saved.write_text(json.dumps({
            'name': 'test', 'geometries': 4, 'rows': 4,
            'assets': replay.digest('test'), 'shards': [record],
        }))

    def test_reuse(self):
        self.assertEqual(replay.run_table('test', 4, reuse=True)['rows'], 4)

    def test_log_errors(self):
        text = self.log.read_text()
        for corrupt in ('\n'.join(self.lines[:-1]), text.replace('geometry=1', 'geometry=2'),
                        text.replace('rows=2 cells=1', 'rows=1 cells=1', 1),
                        text.replace('adopted_cells=3', 'adopted_cells=4'), text+text):
            with self.subTest(log=corrupt), self.assertRaises(ValueError):
                self.log.write_text(corrupt)
                replay.read_log(self.log, 0, 4, replay.counts('test'))

    def test_reject_changed_evidence(self):
        for path in (self.log, replay.REPLAY, replay.CERTS / 'test.dat',
                     self.saved.parent / 'witnesses/geometry_2.bin'):
            data = path.read_bytes()
            changed = data.replace(b'elapsed_ms=8', b'elapsed_ms=7') if path == self.log else data + b'x'
            path.write_bytes(changed)
            with self.subTest(path=path.name), self.assertRaisesRegex(ValueError, 'evidence changed'):
                replay.run_table('test', 1, reuse=True)
            path.write_bytes(data)

    def test_bad_bitmap(self):
        for data in (b'', bytes([1, 1, 2, 0, 0, 0, 0, 0]), bytes([0]*8)):
            with self.subTest(bitmap=data), self.assertRaises(ValueError):
                (replay.CERTS / 'test.alive.bin').write_bytes(data)
                replay.counts('test')


if __name__ == '__main__':
    unittest.main()
