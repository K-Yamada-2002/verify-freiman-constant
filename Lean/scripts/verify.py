#!/usr/bin/env python3
"""Verify Theorems 1.1(i) and 1.2 using the V2 Lean checkers.

The kernel verifies the mathematical implication. Compiled Lean checks
the concrete data, including all cells, unless --quick is requested.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import subprocess

import paper_labels
import paper_rows
import paper_tables
from paper_tables import HERE, CERTS, TABLES, require, sha

REPO = HERE.parent
WORK = paper_labels.WORK
LOGS = HERE / 'logs'
SMALL = HERE / '.lake/build/bin/paperCheck'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TARGETS = {
    'Intervals.Paper.sound', 'Intervals.Paper.appendices', 'Intervals.Paper.filled',
    'Intervals.freiman_mem', 'Intervals.freiman_add_nat_mem',
    'Intervals.Printed.unit_covered', 'Intervals.Printed.below_covered',
    'Intervals.Printed.ray_local', 'Intervals.Printed.upper_local', 'Intervals.Printed.extended_local',
    'Intervals.Printed.ray_of_filling', 'Intervals.Printed.below_of_filling',
    'Intervals.Printed.ray_of_table', 'Intervals.Printed.below_of_tables',
    'Intervals.Printed.sumsets', 'Intervals.Paper.appendix_checks',
    'Intervals.hall_ray', 'Intervals.below_hall_ray', 'Intervals.ray_segment',
    'Intervals.Row.Sound.proposition', 'Spectrum.boundary_range',
    'Spectrum.background_original_maximum', 'Spectrum.background_extended_maximum',
}
CONTROLS = {
    'printed-row-mismatch', 'zero-tail', 'extended-suffix', 'wrong-refined-cut', 'wrong-periodic-reference',
    'wrong-singleton-factor', 'wrong-constant-factor', 'freiman-adoption', 'wrong-root-bin',
    'moved-endpoint', 'outward-rounding', 'missing-entrance-child', 'fixed-core-too-low',
    'boundary-excess-ignored', 'gap-in-ray', 'gap-below-ray', 'missing-cell', 'missing-path',
    'empty-destinations', 'invalid-destination-bin', 'truncated-type-32', 'truncated-type-33',
}
ROW_TOTALS = {'original': (14, 14, 342), 'table': (10, 10, 229), 'endpoint': (85, 506, 10660)}
CELL_TOTALS = {'original': 150040, 'table': 189662, 'endpoint': 152949}


def logged(cmd, name):
    path = LOGS / name
    print('Running', *cmd, flush=True)
    with path.open('w') as out:
        result = subprocess.run(cmd, cwd=HERE, stdout=out, stderr=subprocess.STDOUT)
    text = path.read_text()
    if result.returncode:
        print(text[-3000:])
        raise SystemExit(f'{name} failed with exit code {result.returncode}. See {path}')
    return text


def hashes(paths):
    return {str(p.relative_to(REPO)): sha(p) for p in sorted(set(paths))}


def fixed_inputs():
    manifest = json.loads((HERE / 'sources.json').read_text())
    groups = [(REPO, manifest['source_sha256']), (HERE, manifest['vendored_source']['files'])]
    for base, entries in groups:
        for key, expected in entries.items():
            require(sha(base / key) == expected, f'input differs from sources.json: {key}')
    required = {p for name in TABLES for p in [*paper_tables.inputs(name), CERTS / f'{name}.meta.json']}
    required.update(CERTS / k for k in ('ray.json', 'roots.json'))
    listed = [REPO / k for k in manifest['source_sha256']]
    require(required.issubset(listed), 'incomplete V2 provenance manifest')
    return hashes(listed + [paper_rows.PAPER])


def sources():
    files = [p for d in ['.', 'Berstein', 'Freiman', 'HallRay', 'Spectrum', 'ClosedTable', 'Intervals']
             for p in (HERE / d).glob('*.lean' if d == '.' else '**/*.lean')]
    files.extend(p for p in (HERE / 'scripts').glob('*') if p.suffix in ('.py', '.cpp'))
    files.extend(HERE / k for k in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'sources.json'))
    return hashes(files)


def audit():
    expected = re.findall(r'^#print axioms (\S+)', (HERE / 'Intervals/Audit.lean').read_text(), re.M)
    require(TARGETS <= set(expected), 'missing main theorem in axiom audit')
    output = logged(['lake', 'env', 'lean', '-DautoImplicit=false', 'Intervals/Audit.lean'], 'axioms.log')
    result = {name: [] for name in re.findall(r"'([^']+)' does not depend on any axioms", output)}
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        used = {v.strip() for v in raw.split(',') if v.strip()}
        require(used <= ALLOWED, f'unexpected axiom for {name}: {used - ALLOWED}')
        result[name] = sorted(used)
    require(set(result) == set(expected), 'incomplete axiom audit')
    print(f'Audited {len(result)} declarations.', flush=True)
    return result


def propose():
    tables = paper_rows.appendices()
    paths = []
    for name in TABLES:
        paths.append(paper_labels.propose(name))
        path, _ = paper_rows.propose(name, tables[name])
        paths.append(path)
    return hashes(paths)


def small(quick):
    cmd = [SMALL, CERTS, WORK]
    if not quick:
        cmd.append('--controls')
    output = logged(cmd, 'quick-check.log' if quick else 'paper-check.log')
    print(output, end='', flush=True)
    lines = output.splitlines()
    require('Paper.small=true' in lines and 'below: originalChain=true extendedChains=true' in lines
            and 'ray: rayChain=true segmentChain=true' in lines, 'missing small acceptance record')
    for name, (count, direct, bands) in ROW_TOTALS.items():
        states, bins, types, _ = TABLES[name]
        dimensions = f'states={states} bins={bins} types={types} cuts={bins + 1}'
        require(f'{name}: semanticCheck=true {dimensions}' in lines,
                f'{name}: replay range differs from decoded table dimensions')
        require(f'{name}: rowsCheck=true intervals={count} direct={direct} adopted_bands={bands}'
                in lines, f'wrong coverage counts for {name}')
    rejected = [line.split()[1] for line in lines if line.startswith('rejected ')]
    expected = set() if quick else CONTROLS
    require(len(rejected) == len(expected) and set(rejected) == expected,
            'incomplete negative controls')
    return rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--quick', action='store_true', help='build and check labels and rows only')
    mode.add_argument('--reuse-replay', action='store_true', help='validate and reuse numeric logs')
    mode.add_argument('--prepare', action='store_true', help='regenerate and replay (the default)')
    parser.add_argument('--jobs', type=int, default=4, help='checker workers, 1 to 16')
    args = parser.parse_args()
    require(1 <= args.jobs <= 16, 'expected 1 to 16 jobs')
    LOGS.mkdir(exist_ok=True)
    report_path = LOGS / ('quick.json' if args.quick else 'verification.json')
    report_path.unlink(missing_ok=True)
    inputs = fixed_inputs()
    source_hashes = sources()
    targets = ['SpectrumVerification', 'paperCheck']
    if not args.quick:
        targets.append('paperReplay')
    compiler = logged(['lake', 'env', 'lean', '--version'], 'toolchain.log').strip()
    build = logged(['lake', 'build', *targets], 'build.log')
    require('declaration uses `sorry`' not in build, 'a declaration was admitted')
    axioms = audit()
    proposals = propose()
    binaries = [SMALL] if args.quick else [SMALL, paper_tables.REPLAY]
    programs = hashes(binaries)
    replay = [] if args.quick else paper_tables.verify(args.jobs, args.reuse_replay)
    rejected = small(args.quick)
    require(inputs == fixed_inputs() and source_hashes == sources(), 'changed source or input')
    require(programs == hashes(binaries), 'checker changed during verification')
    require(proposals == hashes(REPO / k for k in proposals), 'changed exact labels or rows')
    if not args.quick:
        for result in replay:
            name = result['name']
            cells = sum(s['cells'] for s in result['shards'])
            require(cells == CELL_TOTALS[name], f'wrong cell count for {name}')
            require(result['assets'] == paper_tables.digest(name), f'changed {name} replay assets')
    total = sum(r['rows'] for r in replay)
    report = {
        'verified_at': datetime.now(timezone.utc).isoformat(),
        'compiler_version': compiler,
        'full_verification': not args.quick,
        'large_table_acceptance_kernel_reduced': False,
        'geometry_replay': 'skipped' if args.quick else ('revalidated' if args.reuse_replay else 'executed'),
        'acceptance_predicate': 'Intervals.Paper.small' if args.quick else 'Intervals.Paper.check',
        'soundness_theorem': 'Intervals.Paper.sound',
        'appendix_theorems': ['Intervals.Printed.ray_of_table', 'Intervals.Printed.below_of_tables'],
        'kernel_endpoint_theorem': 'Intervals.freiman_add_nat_mem',
        'sumset_reductions': ['Intervals.Printed.ray_of_filling', 'Intervals.Printed.below_of_filling'],
        'inclusions_in_perron_L_inter_M': [] if args.quick else [
            '[c_F,infinity)', '[c_F,6]', '[4.52173315,4.52762938]', '[4.51104888,4.52]'],
        'freiman_constant': '(2221564096+283748*sqrt(462))/491993569',
        'state_pairs': sum(r['geometries'] for r in replay),
        'adopted_cells': sum(s['cells'] for r in replay for s in r['shards']),
        'adopted_rows': total,
        'initial_rows': {k: a for k, (a, _, _) in ROW_TOTALS.items()},
        'appendix_A_rows': 54,
        'appendix_B_rows': 24,
        'negative_controls': rejected,
        'axiom_audit': axioms,
        'source_sha256': source_hashes,
        'input_sha256': inputs,
        'program_sha256': programs,
        'proposal_sha256': proposals,
        'replay': replay,
    }
    report_path.write_text(json.dumps(report, indent=2) + '\n')
    if args.quick:
        print('Quick check only. Geometry replay and negative controls were skipped.')
    else:
        print(f'Accepted {total:,} adopted rows and rejected {len(rejected)} corruptions.')
    print(f'Report: {report_path}')


if __name__ == '__main__':
    main()
