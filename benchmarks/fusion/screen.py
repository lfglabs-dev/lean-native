"""Run from the repo root, optionally pinned with taskset. Outputs raw paired ns."""
import json
from pathlib import Path
import random
from statistics import median
import subprocess
import tempfile
import os


def run(exe, mode, size, rounds, seed, usage):
    out = subprocess.check_output([exe, mode, str(size), str(rounds), str(seed), usage], text=True)
    ns, result = map(int, out.split())
    return ns, result


def screen(exe, usage, length, rounds):
    modes = {'original': 'original', 'A': 'normalized', 'A2': 'normalized',
             'lowerFold': 'lowered', 'Stages.rule': 'direct'}
    rng = random.Random(187)
    for size in (0, 1, 31, 32, 33, 65537):
        if len({run(exe, m, size, 3, 5, usage)[1] for m in set(modes.values())}) != 1:
            raise ValueError(f'wrong output: {size}')
    rows = []
    for seed in range(11):
        order = list(modes)
        rng.shuffle(order)
        times = {k: run(exe, modes[k], length, rounds, seed, usage) for k in order}
        if len({v for _, v in times.values()}) != 1:
            raise ValueError(f'wrong output: {seed}')
        rows.append({k: t for k, (t, _) in times.items()})
    # For 11 independent continuous pairs, order statistics 2 and 10 give a
    # 98.8% distribution-free interval for the median. Shared-host drift may
    # violate independence: report these as descriptive bounds, not a gate.
    ratios = {k: sorted(r[k] / r['A'] for r in rows) for k in modes}
    return {'usage': usage, 'size': length, 'rounds': rounds, 'ns': rows,
            'ratio_to_normalized_low_median_high': {
                k: [v[1], median(v), v[-2]] for k, v in ratios.items()}}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        obj = root / 'LeanNative/Rewrite/Stages.olean'
        obj.parent.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=work)
        subprocess.run(['lean', '-o', obj, '-c', root / 'stages.c', 'LeanNative/Rewrite/Stages.lean'], env=env, check=True)
        subprocess.run(['lean', '-c', root / 'probe.c', 'benchmarks/fusion/Screen.lean'], env=env, check=True)
        subprocess.run(['leanc', '-O3', '-flto=thin', root / 'probe.c', root / 'stages.c', '-o', root / 'bench'], check=True)
        # Single-use includes destruction and a larger working set, not just an RC change.
        print(json.dumps([screen(root / 'bench', usage, n, rounds)
                          for usage in ('shared', 'single-use')
                          for n, rounds in ((256, 20000), (100000, 60))], indent=2))
