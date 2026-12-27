"""Open fixture only, NOT automated installation. Compare identical Lean sources
with and without registering the proved equality before compiling the caller.
Run from repo root: taskset -c 4 python3 -B benchmarks/fusion/order_trial.py [--generated]
Generated mode tests ordinary List fusion in a standalone executable. No generator
objects are linked: leanc's dead-section removal discards unused initializers that
still refer to Generate in main.c. Not a claim about libraries or lowerFold.
"""
import hashlib
import json
import platform
import os
import sys
from pathlib import Path
import random
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns


def timed(cmd, cwd):
    start = perf_counter_ns()
    result = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=120)
    if result.returncode:
        raise RuntimeError(f'{cmd}: {result.stdout!r} {result.stderr!r}')
    return perf_counter_ns() - start, result.stdout, result.stderr


def tools(work):
    os.environ['LEAN_PATH'] = str(work)
    (work / 'LeanNative/Rewrite').mkdir(parents=True)
    (work / 'LeanNative/Driver').mkdir(parents=True)
    for mod in ['LeanNative/Driver/DependencyClosure', 'LeanNative/Rewrite/Stages',
                'LeanNative/Rewrite/OrderedOffers', 'Proposal', 'Generate']:
        base = Path('.') if '/' in mod else Path('benchmarks/fusion')
        subprocess.run(['lean', '--root=' + str(base), '-o', work / (mod + '.olean'),
                        base / (mod + '.lean')], check=True, timeout=120)


def screen(samples, driver):
    result = subprocess.run(['lean', '--run', 'benchmarks/fusion/CostScreen.lean'],
                            input=json.dumps(samples) + '\n', text=True, capture_output=True,
                            env=dict(os.environ, LEAN_PATH=driver), timeout=120)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return json.loads(result.stdout)


def trial(work, generated, driver=None):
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
    setup = perf_counter_ns()
    if generated:
        tools(work)
    setup_ns = perf_counter_ns() - setup
    fixture = '' if generated else Path('benchmarks/fusion/OrderTrial.lean').read_text()
    before = 'module\n' + ('meta import Generate\n' if generated else '') + 'public section\n' + before
    binaries = {}
    builds = {}
    for key in ['A', 'A2', 'B']:
        directory = work / key
        directory.mkdir()
        attr = 'attribute [csimp] report_eq\n' if key == 'B' else ''
        if generated:
            attr = '#trial_fold on\n' if key == 'B' else '#trial_fold off\n'
        (directory / 'Main.lean').write_text(before + fixture + '\n' + attr + '\ndef main ' + after)
        elaboration, _, _ = timed(['lean', '-c', 'main.c', 'Main.lean'], directory)
        code = (directory / 'main.c').read_text()
        symbol = 'l_report_trialFold' if generated else 'l_fusedReport'
        calls = (code.count(' = l_report('), code.count(f' = {symbol}('))
        if calls != ((0, 1) if key == 'B' else (1, 0)):
            raise ValueError(f'unexpected generated C call sites: {key} {calls}')
        link, _, _ = timed(['leanc', '-O3', '-flto=thin', 'main.c', '-o', 'bench'], directory)
        binaries[key] = directory / 'bench'
        _, symbols, _ = timed(['nm', 'bench'], directory)
        if any(s in symbols for s in (b'initialize_Generate', b'initialize_Proposal', b'OrderedOffers',
                                      b'FusionTrial', b'Rules_Stages', b' T l_Lean_Meta_', b' t l_Lean_Meta_')):
            raise ValueError(f'compiler symbols in {key}')
        builds[key] = {'lean_ns': elaboration, 'leanc_ns': link, 'bytes': binaries[key].stat().st_size,
                       'sha256': hashlib.sha256(binaries[key].read_bytes()).hexdigest()}
    rng = random.Random(187)
    rows = []
    blocks = []
    for n, r in [(0, 1), (1, 5), (11, 3), (1024, 7)] + [(spec['n'], spec['r'])] * 12:
        keys = list(binaries)
        rng.shuffle(keys)
        runs = {k: timed([binaries[k], str(n), str(r)], work) for k in keys}
        if len({v[1:] for v in runs.values()}) != 1:
            raise ValueError(f'output mismatch: {n} {r}')
        rows.append({k: v[0] for k, v in runs.items()})
        blocks.append({{'A': 'a', 'A2': 'aa', 'B': 'b'}[k]: {
            'ns': t, 'n': n, 'rounds': r, 'output': out.decode(), 'stderr': err.decode()}
            for k, (t, out, err) in runs.items()})
    rows = rows[-11:]  # exclude edge checks and one warmup block
    gate = screen(blocks[-11:], driver) if driver else None
    return {'lean': version, 'generated': generated, 'tool_setup_ns': setup_ns,
            'wholeProcessScreen': gate, 'blocks': blocks[-11:], 'arch': platform.machine(),
            'affinity': sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else None,
            'pairedWins': sum(row['B'] < row['A'] for row in rows),
            'builds': builds, 'spec': spec, 'ns': rows, 'median_relative_time': {
        k: median(row[k] / row['A'] for row in rows) for k in binaries}}


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--generated'], ['--generated', '--screen']):
        raise SystemExit('expected [--generated [--screen]]')
    driver = None
    if '--screen' in sys.argv:
        driver = os.environ.get('LEAN_PATH')
        if not driver:
            raise SystemExit('set LEAN_PATH for LeanNative.Driver.Optimize and dependencies')
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(trial(Path(work), bool(sys.argv[1:]), driver), indent=2))
