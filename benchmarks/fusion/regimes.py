"""Manual stock EmitC process screen; run pinned to one CPU with Optimize on LEAN_PATH."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

from order_trial import screen, timed, tools


def build(work, key):
    directory = work / key
    directory.mkdir()
    enabled = key == 'B'
    source = Path('benchmarks/fusion/Regimes.lean').read_text()
    if enabled:
        source = source.replace('#trial_fold off', '#trial_fold on')
    (directory / 'Main.lean').write_text(source)
    elaboration, log, _ = timed(['lean', '-c', 'main.c', 'Main.lean'], directory)
    text = (directory / 'main.c').read_text()
    for name, rule in [('sumNext', 'map'), ('sparseHash', 'filter'), ('thresholdHash', 'filter')]:
        expected = f'trial {name} = {name}.trialFold; rules [[Array.foldl_{rule}]]; csimp {str(enabled).lower()}'
        pattern = ('lean_alloc_closure((void*)(l_{}___boxed), 3, 1)' if name == 'thresholdHash'
                   else '.m_fun = (void*)l_{}___boxed,')
        edges = [text.count(pattern.format(name + suffix)) for suffix in ['', '_trialFold']]
        if expected not in log.decode() or edges != ([0, 1] if enabled else [1, 0]):
            raise ValueError((expected, edges, log))
    link, _, _ = timed(['leanc', '-O3', '-flto=thin', 'main.c', '-o', 'bench'], directory)
    binary = directory / 'bench'
    return {'leanNs': elaboration, 'linkNs': link, 'bytes': binary.stat().st_size,
            'sha256': hashlib.sha256(binary.read_bytes()).hexdigest()}


def case(work, mode, usage, n, rounds, limit, rng, driver):
    extra = [] if limit is None else [str(limit)]
    blocks = []
    for size, count in [(0, 1), (1, 2), (257, 3)] + [(n, rounds)] * 12:
        keys = ['A', 'A2', 'B']
        rng.shuffle(keys)
        block = {}
        for key in keys:
            t, out, err = timed([work / key / 'bench', mode, str(size), str(count), usage, *extra], work)
            if err or not out.strip().isdigit():
                raise ValueError((key, out, err))
            block[{'A': 'a', 'A2': 'aa', 'B': 'b'}[key]] = dict(
                ns=t, n=size, rounds=count, output=out.decode(), stderr='')
        if len({s['output'] for s in block.values()}) != 1:
            raise ValueError(block)
        blocks.append(block)
    blocks = blocks[-11:]
    result = screen(blocks, driver)
    ratios = [r['b']['ns'] / r['a']['ns'] for r in blocks]
    return dict(mode=mode, usage=usage, n=n, rounds=rounds, limit=limit, blocks=blocks, gate=result,
                wins=sum(r < 1 for r in ratios), pairedRatio=median(ratios),
                controlRatio=median(r['aa']['ns'] / r['a']['ns'] for r in blocks))


def check_outputs(cases):
    # Independent UInt64 reference, outside all measured blocks.
    for c in cases:
        limit = c['limit'] if c['mode'] == 'threshold' else 1
        h = 187
        hits = 0
        outcomes = []
        for j in range(c['rounds']):
            seed = 187 + (j if c['usage'] == 'fresh' else 0)
            for _ in range(c['n']):
                seed = (seed * 6364136223846793005 + 1) % (2**64)
                x = seed >> 16
                if j == 0 and c['usage'] in ('mixed', 'grouped'):
                    outcomes.append((x & 255) < limit)
                if c['mode'] == 'map':
                    h = (h + x + 1) % (2**64)
                elif (x & 255) < limit:
                    h = (h * 33 + x) % (2**64)
                    hits += 1
        if not all(int(s['output']) == h for row in c['blocks'] for s in row.values()):
            raise ValueError('independent reference mismatch')
        if outcomes:
            if c['usage'] == 'grouped':
                outcomes.sort(reverse=True)
            c['expectedTransitionsPerArray'] = sum(a != b for a, b in zip(outcomes, outcomes[1:]))
        if c['mode'] != 'map':
            c['filterHits'] = hits


def run(work, selectivity, patterns, seed):
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    driver = os.environ.get('LEAN_PATH')
    if not driver or len(os.sched_getaffinity(0)) != 1:
        raise SystemExit('set LEAN_PATH for Optimize and pin one CPU with taskset')
    start = perf_counter_ns()
    tools(work)
    setup = perf_counter_ns() - start
    builds = {k: build(work, k) for k in ['A', 'A2', 'B']}
    if builds['A']['sha256'] != builds['A2']['sha256']:
        raise ValueError('control binaries differ')
    rng = random.Random(seed)
    if patterns:
        cases = [('threshold', usage, 65536, 64, limit) for usage in ('mixed', 'grouped')
                 for limit in (1, 16, 64, 128)]
    elif selectivity:
        cases = [('threshold', usage, 65536, 16, limit) for usage in ('fresh', 'shared')
                 for limit in (0, 1, 4, 16, 64, 128, 256)]
    else:
        cases = [(mode, usage, n, count, None) for mode in ('map', 'filter') for usage in ('fresh', 'shared')
                 for n, count in [(16, 50000), (65536, 16)]]
    rng.shuffle(cases)
    results = [case(work, *args, rng, driver) for args in cases]
    check_outputs(results)
    return dict(lean=subprocess.check_output(['lean', '--version'], text=True).strip(),
                arch=platform.machine(), affinity=sorted(os.sched_getaffinity(0)), setupNs=setup,
                sourceHashes={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in
                              [Path(__file__), Path(__file__).with_name('Regimes.lean')]},
                builds=builds, shuffleSeed=seed, cases=results)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    sweep = parser.add_mutually_exclusive_group()
    sweep.add_argument('--selectivity', action='store_true')
    sweep.add_argument('--patterns', action='store_true')
    parser.add_argument('--shuffle-seed', type=int, default=187)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(run(Path(work), args.selectivity, args.patterns, args.shuffle_seed), separators=(',', ':')))
