"""Execute the numeric part of the three V2 Lean predicates.

C++ is an untrusted path proposer. Each adopted type has to pass the Lean
geometry check. The independent semantic check is run by verify.py.
"""
import argparse
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parents[1]
CERTS = HERE.parent / 'certificates'
WORK = HERE / 'generated/paper/graphs'
REPLAY = HERE / '.lake/build/bin/paperReplay'
PROPOSER = HERE / 'scripts/export_graph.cpp'
TABLES = {'original': (22, 310, 32, 3437696), 'table': (26, 281, 32, 4247932),
          'endpoint': (32, 316, 34, 3503563)}


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def inputs(name):
    return [CERTS / (name + suffix) for suffix in ('.dat', '.alive.bin')]


def counts(name):
    n, bins, types, total = TABLES[name]
    data = inputs(name)[1].read_bytes()
    stride = bins * types
    require(len(data) == n*n*stride and set(data) == {0, 1} and sum(data) == total,
            f'{name}: unexpected adoption bitmap')
    result = []
    for g in range(n*n):
        sub = data[g*stride:(g+1)*stride]
        result.append((sum(sub), sum(any(sub[k:k+types]) for k in range(0, stride, types))))
    return result


def digest(name):
    n = TABLES[name][0]
    witnesses = WORK / name / 'witnesses'
    files = {f'geometry_{i}.bin': sha(witnesses / f'geometry_{i}.bin') for i in range(n*n)}
    return {'inputs': {p.name: sha(p) for p in inputs(name)}, 'checker': sha(REPLAY),
            'witnesses': hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()}


def read_log(log, begin, end, expected):
    lines = log.read_text().splitlines()
    require(len(lines) == end - begin + 1, f'{log}: incomplete replay')
    rows = cells = 0
    for g, line in enumerate(lines[:-1], begin):
        rows += expected[g][0]
        cells += expected[g][1]
        require(re.fullmatch(fr'geometry={g} rows={rows} cells={cells} selected_vertices=\d+ '
                             r'path_nodes=\d+ elapsed_ms=\d+', line),
                f'{log}: wrong geometry or coverage totals at {g}')
    require(lines[-1] == (f'accepted geometries=[{begin},{end}) adopted_rows={rows} '
                          f'adopted_cells={cells}'), f'{log}: acceptance missing')
    return {'begin': begin, 'end': end, 'rows': rows, 'cells': cells, 'sha256': sha(log)}


def run_table(name, jobs, reuse=False):
    root = WORK / name
    root.mkdir(parents=True, exist_ok=True)
    saved = root / 'verified.json'
    expected = counts(name)
    if reuse:
        past = json.loads(saved.read_text())
        jobs = len(past['shards'])
        require(1 <= jobs <= 16, f'{name}: invalid number of saved shards')
    else:
        saved.unlink(missing_ok=True)
        print(f'{name}: proposing paths', flush=True)
        with (root / 'export.log').open('w') as out:
            subprocess.run([WORK / 'export_graph', *inputs(name), root / 'witnesses'],
                           stdout=out, check=True)
    before = digest(name)
    n = len(expected)
    # The saved geometry ranges partition every pair, including empty pairs.
    ranges = [(n*i//jobs, n*(i+1)//jobs) for i in range(jobs)]

    def shard(bounds):
        begin, end = bounds
        log = root / f'{begin}-{end}.log'
        if not reuse:
            with log.open('w') as out:
                subprocess.run([REPLAY, *inputs(name), root / 'witnesses', str(begin), str(end)],
                               check=True, stdout=out, stderr=subprocess.STDOUT)
        record = read_log(log, begin, end, expected)
        print(f'{name}: [{begin},{end}) rows={record["rows"]}', flush=True)
        return record

    print(f'{name}: {"validating prior logs" if reuse else "executing Lean"}', flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        shards = list(pool.map(shard, ranges))
    require(before == digest(name), f'{name}: inputs changed while checking')
    report = {'name': name, 'geometries': n, 'rows': sum(s['rows'] for s in shards),
              'assets': before, 'shards': shards}
    require(report['rows'] == TABLES[name][-1], f'{name}: bad total')
    if reuse:
        require(report == past, f'{name}: replay evidence changed, rerun without --reuse-replay')
    else:
        saved.write_text(json.dumps(report, indent=2) + '\n')
    return report


def verify(jobs=4, reuse=False):
    require(1 <= jobs <= 16, 'expected 1 to 16 jobs')
    WORK.mkdir(parents=True, exist_ok=True)
    if not reuse:
        subprocess.run([os.getenv('CXX', 'c++'), '-std=c++17', '-O3', PROPOSER,
                        '-o', WORK / 'export_graph'], check=True)
    return [run_table(name, jobs, reuse) for name in TABLES]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=4)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--reuse-replay', action='store_true')
    mode.add_argument('--prepare', action='store_true', help='regenerate witnesses (default)')
    args = parser.parse_args()
    subprocess.run(['lake', 'build', 'paperReplay'], cwd=HERE, check=True)
    reports = verify(args.jobs, args.reuse_replay)
    print('Accepted numeric rows:', sum(r['rows'] for r in reports))


if __name__ == '__main__':
    main()
