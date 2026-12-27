"""Manual Linux x86-64 stock runtime observation, not a timing run."""
import argparse
from itertools import product
import json
import subprocess
import os
from pathlib import Path
import platform
import tempfile

from order_trial import timed, tools


def validate(data, model=False):
    rows = {}
    for line in data.splitlines():
        n, limit, shared, trial, hits, pushes, changed, grew, full, nonexclusive, capacity, *extra = map(int, line.split())
        if len(extra) != int(model):
            raise ValueError(line)
        key = n, limit, shared, trial
        if (key in rows or not 0 <= hits <= n or pushes != (0 if trial else hits)
                or not 0 <= changed == grew == full <= pushes or nonexclusive != int(pushes > 0)
                or capacity < pushes or (pushes == 0 and capacity != 0)):
            raise ValueError(line)
        rows[key] = hits, pushes, changed, grew, full, nonexclusive, capacity
    sizes, limits = [0, 1, 257, 65536], [0, 1, 16, 64, 128, 256]
    if set(rows) != set(product(sizes, limits, range(2), range(2))):
        raise ValueError('incomplete storage matrix')
    for n, limit in product(sizes, limits):
        seed = 187
        hits = 0
        for _ in range(n):
            seed = (seed * 6364136223846793005 + 1) % (2**64)
            hits += ((seed >> 16) & 255) < limit
        for trial in range(2):
            entry = rows[n, limit, 0, trial]
            if entry[0] != hits or entry != rows[n, limit, 1, trial]:
                raise ValueError((n, limit, trial))


def check_model(data):
    controls, pushes, totals, seen = [], [], [], set()
    observed = []
    for line in data.splitlines():
        if line.startswith(b'probe '):
            requested, n, cap, shared, changed, after = map(int, line.split()[1:])
            key = requested, n, shared
            if key in seen or cap < requested or changed not in (0, 1):
                raise ValueError(line)
            seen.add(key)
            controls.append([n, [cap, not shared]])
            observed.append(dict(capacity=after, changed=bool(changed)))
        else:
            _, _, _, trial, hits, _, changed, grew, full, nonexclusive, capacity, slots = map(int, line.split())
            pushes.append(0 if trial else hits)
            totals.append(dict(capacity=capacity, changed=changed, grew=grew, full=full,
                               nonexclusive=nonexclusive, priorSlots=slots))
    expected = {(c, n, s) for c in range(17) for n in range(c+1) for s in range(2)}
    if seen != expected or len(totals) != 96:
        raise ValueError('incomplete model matrix')
    result = subprocess.run(['lean', '--run', 'benchmarks/fusion/PushModel.lean'],
                            input=json.dumps(dict(probes=controls, counts=pushes)) + '\n',
                            text=True, capture_output=True, check=True, timeout=120)
    if json.loads(result.stdout) != dict(probes=observed, totals=totals):
        raise ValueError('push model disagrees with runtime')


def run(work, model=False):
    if (platform.system(), platform.machine()) != ('Linux', 'x86_64'):
        raise SystemExit('Linux x86_64 only')
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    tools(work)
    source = Path('benchmarks/fusion/Regimes.lean').read_text()
    before, _ = source.split('#trial_fold off')
    (work / 'Main.lean').write_text(before + '#trial_fold off\n')
    _, log, _ = timed(['lean', '-c', 'main.c', 'Main.lean'], work)
    if log.count(b'trial thresholdHash = thresholdHash.trialFold; rules [[Array.foldl_filter]]; csimp false') != 1:
        raise ValueError(log)
    harness = Path('benchmarks/fusion/Storage.c').resolve()
    outputs = []
    for flags in [['-O0'], ['-O3', '-flto=thin']]:
        if model:
            flags.append('-DPUSH_MODEL')
        timed(['leanc', *flags, '-Wl,--wrap=lean_array_push', 'main.c', harness, '-o', 'storage'], work)
        _, data, err = timed(['./storage'], work)
        if err:
            raise ValueError(err)
        validate(b''.join(line for line in data.splitlines(True) if not model or not line.startswith(b'probe ')), model)
        outputs.append(data)
    if outputs[0] != outputs[1]:
        raise ValueError('storage observations differ between optimization levels')
    if model:
        check_model(outputs[0])
        print('probe requested size capacity shared changed after_capacity')
    print('n limit shared trial hits pushes changed grew full nonexclusive last_capacity'
          + (' prior_slots' if model else ''))
    print(outputs[0].decode(), end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--model', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        run(Path(work), args.model)
