"""Test fixed-family replay with small, exact toy interval geometries."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
D = 1 << 48


def toy_input(left_upper=D // 2, right_lower=D // 2):
    """Make two affine child intervals, not a continued-fraction certificate.

    Both side maps are identities. Their sum has child proportions
    [0, left_upper/D] and [right_lower/D, 1] for every S in [1,2].
    The default children meet at the parent midpoint.
    """
    endpoints = list(dict.fromkeys((0, D, left_upper, right_lower)))
    endpoint_ids = {value: i for i, value in enumerate(endpoints)}
    bands = ((0, D), (0, D // 2), (D // 4, 3 * D // 4), (D // 2, D))
    lines = ['FREIMAN_DYADIC_GRAPH_V2 1 3 0 0 4 2']
    lines += [f'{lower} {upper}' for lower, upper in bands]
    lines += ['1 1 0', '2 2 0', f'{D} {D}', f'{2 * D} {2 * D}']
    lines += [f'{D} {D}', f'0 0 0 0 {len(endpoints)}']
    lines += [f'{value} {value}' for value in endpoints]
    tags = {D: 1}
    for lower, upper in ((0, D), (0, left_upper), (right_lower, D)):
        scale = upper - lower
        tag = tags.setdefault(scale, len(tags) + 1)
        lines.append(f'0 0 {tag} {scale} {scale} {endpoint_ids[lower]} {endpoint_ids[upper]}')
    return '\n'.join(lines) + '\n'


class KernelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.TemporaryDirectory(prefix='markov-kernel-tests-')
        cls.binary = Path(cls.work.name) / 'kernel'
        subprocess.run(['c++', '-O2', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                        '-pedantic', str(HERE / 'kernel.cpp'), '-o', str(cls.binary)],
                       check=True, capture_output=True, text=True)

    @classmethod
    def tearDownClass(cls):
        cls.work.cleanup()

    def run_case(self, text=None, alive=b'\x01' * 4, search=False):
        with tempfile.TemporaryDirectory(dir=self.work.name) as directory:
            path = Path(directory)
            numeric, adoption, output = path / 'input.dat', path / 'alive.bin', path / 'report.json'
            numeric.write_text(toy_input() if text is None else text)
            adoption.write_bytes(alive)
            command = [str(self.binary), str(numeric), str(output)]
            if not search:
                command.append(str(adoption))
            result = subprocess.run(command, capture_output=True, text=True)
            report = json.loads(output.read_text()) if output.exists() else None
            self.assertEqual(adoption.read_bytes(), alive)
            return result, report

    def test_touching_children_cover_parent(self):
        result, report = self.run_case()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(report['closed_family_found'])
        self.assertEqual(report['adopted_rows'], 4)
        self.assertEqual(report['checked_rows'], 4)
        self.assertEqual(report['checked_cells'], 1)
        self.assertIsNone(report['failed_row'])

    def test_overlap_without_a_shared_parent_knot(self):
        # The overlap [5/16,3/8] contains none of 0,1/4,1/2,3/4,1.
        # This requires the two direct endpoint comparisons, not just knot joins.
        result, report = self.run_case(toy_input(3 * D // 8, 5 * D // 16))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(report['closed_family_found'])

    def test_one_unit_gap_is_rejected(self):
        result, report = self.run_case(toy_input(D // 2 - 1, D // 2))
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertFalse(report['closed_family_found'])
        self.assertEqual(report['failed_row'],
                         {'left_state_id': 0, 'right_state_id': 0, 'bin': 0, 'type_id': 0})
        self.assertIn('Uncovered adopted row', result.stderr)

    def test_only_adopted_child_types_are_used(self):
        # Full child types cover the parent; middle child types leave a gap.
        result, report = self.run_case(alive=bytes((1, 0, 0, 0)))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(report['checked_rows'], 1)
        result, report = self.run_case(alive=bytes((0, 0, 1, 0)))
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(report['failed_row']['type_id'], 2)

    def test_invalid_adoption_arrays(self):
        for alive in (bytes(4), bytes((1, 2, 1, 1)), bytes(3), bytes(5)):
            with self.subTest(alive=alive):
                result, report = self.run_case(alive=alive)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIsNone(report)

    def test_search_is_not_reported_as_verification(self):
        result, report = self.run_case(search=True)
        self.assertEqual(result.returncode, 3, result.stderr)
        self.assertEqual(report['status'], 'not_implemented')
        self.assertFalse(report['closed_family_found'])


if __name__ == '__main__':
    unittest.main()
