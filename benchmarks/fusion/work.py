"""Offline conditional visit counts for actual ranked source paths. No timing input."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from order_trial import timed, tools


def describe(root, requests):
    p = subprocess.run(['lean', '--run', 'benchmarks/fusion/Work.lean'],
                       input=json.dumps(requests) + '\n', text=True, capture_output=True,
                       env=dict(os.environ, LEAN_PATH=str(root)), timeout=120)
    if p.returncode:
        raise ValueError(p.stdout + p.stderr)
    result = json.loads(p.stdout)
    if len(result) != len(requests):
        raise ValueError('work count mismatch')
    return result


def run(root, elements, retained, chains=False):
    saved = {k: os.environ.get(k) for k in ('ELAN_TOOLCHAIN', 'LEAN_PATH')}
    try:
        return collect(root, elements, retained, chains)
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


def collect(root, elements, retained, chains):
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    tools(root)
    mod = 'LeanNative/Roadmap/IR08CostSemantics'
    target = root / (mod + '.olean')
    target.parent.mkdir(parents=True)
    subprocess.run(['lean', '-o', target, mod + '.lean'], check=True, timeout=120)
    source = (Path('benchmarks/fusion') / ('Chains.lean' if chains else 'Regimes.lean')).read_text()
    if source.count('#trial_fold off') != 1:
        raise ValueError('expected one diagnostic command')
    (root / 'Offers.lean').write_text(source.replace('#trial_fold off', '#trial_fold off rank_sites'))
    _, output, _ = timed(['lean', 'Offers.lean'], root)
    rows = [json.loads(line) for line in output.splitlines() if line.startswith(b'{')]
    if not rows:
        raise ValueError('missing proposals')
    requests = []
    for row in rows:
        for path, rank in zip(row['proofPaths'], row['siteRanks'], strict=True):
            offers = rank['alternatives']
            if (not path or path not in [p for p, _ in offers] or rank['baseline'] is not None
                    or rank['selected'] is not None or any(cost is not None for _, cost in offers)):
                raise ValueError(row)
            region = None
            if chains:
                if retained is not None:
                    raise ValueError('single filter assumption not valid for chains')
                region = dict(rules=path, outputs=None)
            for rules, _ in offers:
                requests.append(dict(path=rules, elements=elements, filterOutput=retained, region=region))
    counts = iter(describe(root, requests))
    for row in rows:
        for rank in row['siteRanks']:
            rank['conditionalVisits'] = [next(counts) for _ in rank['alternatives']]
    return dict(elements=elements, assumedFilterOutput=retained, rankings=rows, installed=False)


def main(transform=None):
    parser = argparse.ArgumentParser()
    parser.add_argument('elements', type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--retained', type=int)
    mode.add_argument('--chains', action='store_true')
    args = parser.parse_args()
    if args.elements < 0 or (args.retained is not None and not 0 <= args.retained <= args.elements):
        parser.error('expected 0 <= retained <= elements')
    with tempfile.TemporaryDirectory() as work:
        report = run(Path(work), args.elements, args.retained, args.chains)
        print(json.dumps(transform(report) if transform else report))


if __name__ == '__main__':
    main()
