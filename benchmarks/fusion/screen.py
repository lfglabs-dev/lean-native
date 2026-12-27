"""Run from the repo root, optionally pinned with taskset. Outputs raw paired ns."""
import json
from pathlib import Path
import random
from statistics import median
import subprocess
import tempfile
import os


def run(exe, mode, size, rounds, seed):
    out = subprocess.check_output([exe, mode, str(size), str(rounds), str(seed)], text=True)
    ns, result = map(int, out.split())
    return ns, result


def screen(exe):
    modes = {'original': 'original', 'A': 'normalized', 'A2': 'normalized', 'B': 'lowered'}
    rng = random.Random(187)
    for size in (0, 1, 31, 32, 33, 65537):
        if len({run(exe, m, size, 3, 5)[1] for m in set(modes.values())}) != 1:
            raise ValueError(f'wrong output: {size}')
    rows = []
    for seed in range(11):
        order = list(modes)
        rng.shuffle(order)
        times = {k: run(exe, modes[k], 100000, 200, seed) for k in order}
        if len({v for _, v in times.values()}) != 1:
            raise ValueError(f'wrong output: {seed}')
        rows.append({k: t for k, (t, _) in times.items()})
    print(json.dumps({'ns': rows, 'median_ratio_to_normalized': {
        k: median(r[k] / r['A'] for r in rows) for k in modes}}, indent=2))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        obj = root / 'LeanNative/Rewrite/Stages.olean'
        obj.parent.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=work)
        subprocess.run(['lean', '-o', obj, '-c', root / 'stages.c', 'LeanNative/Rewrite/Stages.lean'], env=env, check=True)
        subprocess.run(['lean', '-c', root / 'probe.c', 'benchmarks/fusion/Screen.lean'], env=env, check=True)
        subprocess.run(['leanc', '-O3', '-flto=thin', root / 'probe.c', root / 'stages.c', '-o', root / 'bench'], check=True)
        screen(root / 'bench')
