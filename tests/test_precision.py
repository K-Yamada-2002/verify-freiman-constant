"""Check precision tags, outward bounds, and replay at both dyadic units."""
from fractions import Fraction
from io import StringIO
from contextlib import redirect_stderr
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from verify import run, verify_table

HERE = Path(__file__).resolve().parents[1]


def toy_input(bits, gap=0):
    """Make affine children [0,1/2] and [1/2+gap/D,1], not a CF certificate."""
    d = 1 << bits
    left, right = d // 2, d // 2 + gap
    endpoints = list(dict.fromkeys((0, d, left, right)))
    ids = {x: i for i, x in enumerate(endpoints)}
    tag = 'FREIMAN_DYADIC_GRAPH_V2' + ('_D56' if bits == 56 else '')
    lines = [f'{tag} 1 3 0 0 4 2', f'0 {d}', f'0 {d//2}',
             f'{d//4} {3*d//4}', f'{d//2} {d}', '1 1 0', '2 2 0',
             f'{d} {d}', f'{2*d} {2*d}', f'{d} {d}', f'0 0 0 0 {len(endpoints)}']
    lines += [f'{x} {x}' for x in endpoints]
    tags = {d: 1}
    for lower, upper in ((0, d), (0, left), (right, d)):
        scale = upper - lower
        constant = tags.setdefault(scale, len(tags) + 1)
        lines.append(f'0 0 {constant} {scale} {scale} {ids[lower]} {ids[upper]}')
    return '\n'.join(lines) + '\n'


def numeric_sections(path):
    """Separate all bound pairs from IDs, counts, and flags in a generated file."""
    lines = iter(path.read_text().splitlines())
    _, *counts = next(lines).split()
    states, extensions, low, high, types, pairs = map(int, counts)
    bounds = [tuple(map(int, next(lines).split())) for _ in range(types)]
    structure = [tuple(counts)]
    structure += [tuple(map(int, next(lines).split())) for _ in range(pairs)]
    bounds += [tuple(map(int, next(lines).split())) for _ in range(high - low + 2)]
    for _ in range(states):
        bounds.append(tuple(map(int, next(lines).split())))
        parity, lower, upper, anchor, count = map(int, next(lines).split())
        bounds.append((lower, upper))
        structure.append((parity, anchor, count))
        bounds += [tuple(map(int, next(lines).split())) for _ in range(count)]
        for _ in range(extensions):
            fields = list(map(int, next(lines).split()))
            if fields == [-1]:
                structure.append((-1,))
            else:
                child, flag, constant, lower, upper, first, last = fields
                structure.append((child, flag, constant, first, last))
                bounds.append((lower, upper))
    if list(lines):
        raise ValueError('Unexpected trailing records')
    return bounds, structure


class PrecisionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temporary = tempfile.TemporaryDirectory(prefix='precision-test-')
        cls.work = Path(cls.temporary.name)
        cls.kernels = {}
        for bits in (48, 56):
            binary = cls.work / f'kernel-{bits}'
            subprocess.run(['c++', '-O2', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                            '-pedantic', f'-DMARKOV_INTERIOR_DYADIC_BITS={bits}',
                            str(HERE / 'kernel.cpp'), '-o', str(binary)],
                           check=True, capture_output=True, text=True)
            cls.kernels[bits] = binary
            command = [sys.executable, '-B', str(HERE / 'prepare.py'), '--bits', str(bits),
                       '--forbidden', '31313', '--length', '1', '--lower-tail-depth', '0',
                       '--base', '3/2', '--low', '-1', '--high', '0', '--grid', '4',
                       '--states', str(HERE / 'doc/examples/successors.json'),
                       '--output', str(cls.work / f'table{bits}')]
            subprocess.run(command, check=True, capture_output=True, text=True)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def kernel_case(self, binary_bits, input_bits, gap=0, search=False):
        with tempfile.TemporaryDirectory(dir=self.work) as temporary:
            work = Path(temporary)
            (work / 'input.dat').write_text(toy_input(input_bits, gap))
            (work / 'alive.bin').write_bytes(b'\x01' * 4)
            command = [str(self.kernels[binary_bits]), str(work / 'input.dat'), str(work / 'report.json')]
            if not search:
                command.append(str(work / 'alive.bin'))
            result = subprocess.run(command, capture_output=True, text=True)
            report = json.loads((work / 'report.json').read_text()) if (work / 'report.json').exists() else None
            return result, report

    def test_each_kernel_replays_and_searches_its_own_unit(self):
        for bits in (48, 56):
            for search in (False, True):
                with self.subTest(bits=bits, search=search):
                    result, report = self.kernel_case(bits, bits, search=search)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertTrue(report['closed_family_found'])
                    self.assertEqual(report['adopted_rows'], 4)

    def test_one_dyadic_unit_gap_is_rejected_at_each_precision(self):
        for bits in (48, 56):
            with self.subTest(bits=bits):
                result, report = self.kernel_case(bits, bits, gap=1)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertFalse(report['closed_family_found'])

    def test_cross_precision_inputs_are_rejected_before_verification(self):
        for binary_bits, input_bits in ((48, 56), (56, 48)):
            with self.subTest(binary_bits=binary_bits):
                result, report = self.kernel_case(binary_bits, input_bits)
                self.assertEqual(result.returncode, 2)
                self.assertIn('Expected FREIMAN_DYADIC_GRAPH_V2', result.stderr)
                self.assertIsNone(report)

    def test_generated_56_bit_bounds_tighten_48_bit_bounds_without_changing_ids(self):
        old, old_ids = numeric_sections(self.work / 'table48.dat')
        new, new_ids = numeric_sections(self.work / 'table56.dat')
        self.assertEqual(old_ids, new_ids)
        self.assertEqual(len(old), len(new))
        for (old_lower, old_upper), (lower, upper) in zip(old, new):
            self.assertLessEqual(old_lower * 256, lower)
            self.assertLessEqual(upper, old_upper * 256)
        meta48 = json.loads((self.work / 'table48.meta.json').read_text())
        meta56 = json.loads((self.work / 'table56.meta.json').read_text())
        self.assertEqual(meta56.pop('format'), 'FREIMAN_DYADIC_GRAPH_V2_D56')
        self.assertEqual(meta56.pop('dyadic_bits'), 56)
        meta48.pop('format')
        self.assertEqual(meta48, meta56)

    def test_a_band_at_56_bit_resolution_requires_56_bit_input(self):
        spec = json.loads((HERE / 'doc/examples/rows.json').read_text())
        spec['rows'][0]['band'] = ['0', str(Fraction(1, 1 << 56))]
        source = self.work / 'fine-band.json'
        source.write_text(json.dumps(spec))
        for bits in (48, 56):
            output = self.work / f'fine-{bits}'
            command = [sys.executable, '-B', str(HERE / 'prepare.py'), '--bits', str(bits),
                       '--forbidden', '31313', '--length', '1', '--lower-tail-depth', '0',
                       '--states', str(source), '--output', str(output)]
            result = subprocess.run(command, capture_output=True, text=True)
            if bits == 48:
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(output.with_suffix('.dat').exists())
            else:
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(output.with_suffix('.dat').read_text().splitlines()[33], '0 1')

    def test_metadata_regenerates_56_bit_input(self):
        meta = json.loads((self.work / 'table56.meta.json').read_text())
        size = len(meta['keys'])**2 * (meta['high'] - meta['low'] + 1) * len(meta['bands'])
        (self.work / 'table56.alive.bin').write_bytes(b'\x01' + b'\x00' * (size - 1))
        replay = self.work / 'reproduced56'
        replay.mkdir()

        def regenerate_only(command):
            if command[0] == sys.executable:
                return run(command)
            Path(command[2]).write_text(json.dumps({'closed_family_found': True}))
            return ''

        # Real input regeneration here; actual C++ precision checks are above.
        with patch('verify.run', side_effect=regenerate_only), redirect_stderr(StringIO()):
            verify_table(self.work, 'table56', self.kernels[56], replay)
        for suffix in ('.dat', '.meta.json'):
            self.assertEqual((self.work / ('table56' + suffix)).read_bytes(),
                             (replay / ('table56-input' + suffix)).read_bytes())


if __name__ == '__main__':
    unittest.main()
