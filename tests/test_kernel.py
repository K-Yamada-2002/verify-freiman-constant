"""Test replay and deletion search with small, exact toy interval geometries."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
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


def dependency_input(destinations):
    """Make identity children with specified destinations, not actual CF maps.

    For [1, None, 2], state 0 goes to 1, state 1 has no legal extension,
    and state 2 returns to itself. Of the nine state pairs, four survive
    round 1, only (2,2) survives round 2, and round 3 confirms stability.
    """
    lines = [f'FREIMAN_DYADIC_GRAPH_V2 {len(destinations)} 2 0 0 1 1',
             f'0 {D}', '1 1 0', f'{D} {D}', f'{2 * D} {2 * D}']
    for state, destination in enumerate(destinations):
        lines += [f'{D} {D}', '0 0 0 0 2', '0 0', f'{D} {D}',
                  f'{state} 0 1 {D} {D} 0 1']
        lines.append('-1' if destination is None else f'{destination} 0 1 {D} {D} 0 1')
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

    def run_case(self, text=None, alive=b'\x01' * 4, search=False, round_limit=None):
        with tempfile.TemporaryDirectory(dir=self.work.name) as directory:
            path = Path(directory)
            numeric, adoption, output = path / 'input.dat', path / 'alive.bin', path / 'report.json'
            numeric.write_text(toy_input() if text is None else text)
            adoption.write_bytes(alive)
            command = [str(self.binary), str(numeric), str(output)]
            if not search:
                command.append(str(adoption))
            elif round_limit is not None:
                command += ['--round-limit', str(round_limit)]
            result = subprocess.run(command, capture_output=True, text=True)
            report = json.loads(output.read_text()) if output.exists() else None
            self.assertEqual(adoption.read_bytes(), alive)
            saved = Path(str(output) + '.alive.bin')
            remaining = saved.read_bytes() if saved.exists() else None
            if search and result.returncode == 0:
                # Successful output must also pass fixed-family replay unchanged.
                replay = subprocess.run([str(self.binary), str(numeric),
                                         str(path / 'replay.json'), str(saved)],
                                        capture_output=True, text=True)
                self.assertEqual(replay.returncode, 0, replay.stderr)
                self.assertEqual(saved.read_bytes(), remaining)
            return result, report, remaining

    def test_touching_children_cover_parent(self):
        result, report, _ = self.run_case()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(report['closed_family_found'])
        self.assertEqual(report['adopted_rows'], 4)
        self.assertEqual(report['checked_rows'], 4)
        self.assertEqual(report['checked_cells'], 1)
        self.assertIsNone(report['failed_row'])

    def test_overlap_without_a_shared_parent_knot(self):
        # The overlap [5/16,3/8] contains none of 0,1/4,1/2,3/4,1.
        # This requires the two direct endpoint comparisons, not just knot joins.
        result, report, _ = self.run_case(toy_input(3 * D // 8, 5 * D // 16))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(report['closed_family_found'])

    def test_one_unit_gap_is_rejected(self):
        result, report, _ = self.run_case(toy_input(D // 2 - 1, D // 2))
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertFalse(report['closed_family_found'])
        self.assertEqual(report['checked_rows'], 1)  # Stop at the first failed type.
        self.assertEqual(report['checked_cells'], 1)
        self.assertEqual(report['failed_row'],
                         {'left_state_id': 0, 'right_state_id': 0, 'bin': 0, 'type_id': 0})
        self.assertIn('Uncovered adopted row', result.stderr)

    def test_only_adopted_child_types_are_used(self):
        # Full child types cover the parent; middle child types leave a gap.
        result, report, _ = self.run_case(alive=bytes((1, 0, 0, 0)))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(report['checked_rows'], 1)
        result, report, _ = self.run_case(alive=bytes((0, 0, 1, 0)))
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(report['failed_row']['type_id'], 2)

    def test_invalid_adoption_arrays(self):
        for alive in (bytes(4), bytes((1, 2, 1, 1)), bytes(3), bytes(5)):
            with self.subTest(alive=alive):
                result, report, _ = self.run_case(alive=alive)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIsNone(report)

    def test_search_can_start_with_a_closed_family(self):
        result, report, remaining = self.run_case(search=True, round_limit=1)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(report['mode'], 'search')
        self.assertEqual(report['status'], 'passed')
        self.assertTrue(report['closed_family_found'])
        self.assertEqual(report['round_counts'], [4, 4])
        self.assertEqual(remaining, bytes((1, 1, 1, 1)))

    def test_search_applies_deletions_between_rounds(self):
        result, report, remaining = self.run_case(dependency_input([1, None, 2]), search=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(report['round_counts'], [9, 4, 1, 1])
        self.assertEqual(report['adopted_rows'], 1)
        self.assertEqual(report['checked_rows'], 14)
        self.assertEqual(report['checked_cells'], 14)
        self.assertIsNone(report['failed_row'])
        self.assertEqual(remaining, bytes(8) + b'\x01')

        # Reordering states must not change the number deleted in each round.
        result, report, remaining = self.run_case(dependency_input([None, 1, 0]), search=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(report['round_counts'], [9, 4, 1, 1])
        self.assertEqual(remaining, bytes(4) + b'\x01' + bytes(4))

    def test_empty_search_is_not_success(self):
        result, report, remaining = self.run_case(dependency_input([1, None]), search=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(report['status'], 'empty')
        self.assertFalse(report['closed_family_found'])
        self.assertEqual(report['round_counts'], [4, 1, 0])
        self.assertEqual(report['adopted_rows'], 0)
        self.assertEqual(remaining, bytes(4))

    def test_search_propagates_a_one_unit_gap(self):
        # Only the right-half type survives first; without full child types,
        # it too loses its cover in round 2. Never round away the tiny gap.
        result, report, remaining = self.run_case(toy_input(D // 2 - 1, D // 2), search=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(report['round_counts'], [4, 1, 0])
        self.assertEqual(remaining, bytes(4))

    def test_round_limit_does_not_certify_partial_output(self):
        for limit, counts, alive in ((1, [9, 4], bytes((1, 0, 1, 0, 0, 0, 1, 0, 1))),
                                    (2, [9, 4, 1], bytes(8) + b'\x01')):
            with self.subTest(limit=limit):
                result, report, remaining = self.run_case(dependency_input([1, None, 2]),
                                                        search=True, round_limit=limit)
                self.assertEqual(result.returncode, 3, result.stderr)
                self.assertEqual(report['status'], 'round_limit')
                self.assertFalse(report['closed_family_found'])
                self.assertEqual(report['round_counts'], counts)
                self.assertEqual(remaining, alive)
        result, report, _ = self.run_case(dependency_input([1, None, 2]), search=True, round_limit=3)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(report['closed_family_found'])

    def test_invalid_round_limits(self):
        for limit in (0, -1, '1.5', 'one', '99999999999999999999'):
            with self.subTest(limit=limit):
                result, report, remaining = self.run_case(search=True, round_limit=limit)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIsNone(report)
                self.assertIsNone(remaining)

    def test_outputs_cannot_overwrite_inputs_or_each_other(self):
        for alias in ('report_input', 'array_input', 'report_array'):
            with self.subTest(alias=alias), tempfile.TemporaryDirectory(dir=self.work.name) as directory:
                path = Path(directory)
                numeric, output = path / 'input.dat', path / 'report.json'
                saved = Path(str(output) + '.alive.bin')
                text = toy_input()
                numeric.write_text(text)
                if alias == 'report_input':
                    output.symlink_to(numeric)
                elif alias == 'array_input':
                    saved.hardlink_to(numeric)
                else:
                    output.write_text('original report')
                    saved.hardlink_to(output)
                result = subprocess.run([str(self.binary), str(numeric), str(output)],
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertEqual(numeric.read_text(), text)
                if alias == 'report_array':
                    self.assertEqual(output.read_text(), 'original report')


if __name__ == '__main__':
    unittest.main()
