"""Open fixture only, NOT automated installation. Compare identical Lean sources
with and without registering the proved equality before compiling the caller.
Run from repo root: taskset -c 4 python3 -B benchmarks/fusion/order_trial.py
"""
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns


def timed(cmd, cwd):
    start = perf_counter_ns()
    result = subprocess.run(cmd, cwd=cwd, capture_output=True, check=True, timeout=120)
    return perf_counter_ns() - start, result.stdout, result.stderr


def trial(work):
    # The build runs in temporary directories, outside the repository toolchain pin.
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    version = subprocess.check_output(['lean', '--version'], cwd=work, text=True).strip()
    root = Path('benchmarks/ordinary')
    spec = next(p for p in json.loads((root / 'suite.json').read_text())['programs']
                if p['name'] == 'order_report')
    if spec['held_out'] is not False:
        raise ValueError('not an open fixture')
    src = (root / 'programs/order_report.lean').read_text()
    before, after = src.split('def main ')
    fixture = Path('benchmarks/fusion/OrderTrial.lean').read_text()
    binaries = {}
    builds = {}
    for key in ['A', 'A2', 'B']:
        directory = work / key
        directory.mkdir()
        attr = 'attribute [csimp] report_eq\n' if key == 'B' else ''
        (directory / 'Main.lean').write_text(before + fixture + '\n' + attr + '\ndef main ' + after)
        elaboration, _, _ = timed(['lean', '-c', 'main.c', 'Main.lean'], directory)
        code = (directory / 'main.c').read_text()
        calls = (code.count(' = l_report('), code.count(' = l_fusedReport('))
        if calls != ((0, 1) if key == 'B' else (1, 0)):
            raise ValueError(f'unexpected generated C call sites: {key} {calls}')
        link, _, _ = timed(['leanc', '-O3', '-flto=thin', 'main.c', '-o', 'bench'], directory)
        binaries[key] = directory / 'bench'
        builds[key] = {'lean_ns': elaboration, 'leanc_ns': link, 'bytes': binaries[key].stat().st_size}
    rng = random.Random(187)
    rows = []
    for n, r in [(0, 1), (1, 5), (11, 3), (1024, 7)] + [(spec['n'], spec['r'])] * 12:
        keys = list(binaries)
        rng.shuffle(keys)
        runs = {k: timed([binaries[k], str(n), str(r)], work) for k in keys}
        if len({v[1:] for v in runs.values()}) != 1:
            raise ValueError(f'output mismatch: {n} {r}')
        rows.append({k: v[0] for k, v in runs.items()})
    rows = rows[-11:]  # exclude edge checks and one warmup block
    return {'lean': version, 'builds': builds, 'spec': spec, 'ns': rows, 'median_relative_time': {
        k: median(row[k] / row['A'] for row in rows) for k in binaries}}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(trial(Path(work)), indent=2))
