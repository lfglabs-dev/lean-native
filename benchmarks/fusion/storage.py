"""Manual Linux x86-64 stock runtime observation, not a timing run."""
from itertools import product
import os
from pathlib import Path
import platform
import tempfile

from order_trial import timed, tools


def validate(data):
    rows = {}
    for line in data.splitlines():
        n, limit, shared, trial, hits, pushes, changed, grew, full, nonexclusive, capacity = map(int, line.split())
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


def run(work):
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
        timed(['leanc', *flags, '-Wl,--wrap=lean_array_push', 'main.c', harness, '-o', 'storage'], work)
        _, data, err = timed(['./storage'], work)
        if err:
            raise ValueError(err)
        validate(data)
        outputs.append(data)
    if outputs[0] != outputs[1]:
        raise ValueError('storage observations differ between optimization levels')
    print('n limit shared trial hits pushes changed grew full nonexclusive last_capacity')
    print(outputs[0].decode(), end='')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        run(Path(work))
