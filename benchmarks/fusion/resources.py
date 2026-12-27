"""Join diagnostic source visits to conditional Array filter storage scenarios."""
import json
import os
from pathlib import Path
import subprocess

import work


def summaries(counts):
    if not counts:
        return {}
    counts = sorted(counts)
    if counts[-1] > 1_000_000:
        raise ValueError('offline replay limit is one million pushes per stage')
    p = subprocess.run(['lean', '--run', 'benchmarks/fusion/PushModel.lean'],
                       input=json.dumps(dict(probes=[], counts=counts)) + '\n',
                       env=dict(os.environ, ELAN_TOOLCHAIN=Path('lean-toolchain').read_text().strip()),
                       text=True, capture_output=True, check=True, timeout=120)
    return dict(zip(counts, json.loads(p.stdout)['totals'], strict=True))


def stage_table(path, rank):
    """One record per source position; proof paths start at the fold end."""
    bounds = None
    retained = []
    for (rules, cost), visits in zip(rank['alternatives'], rank['conditionalVisits'], strict=True):
        if cost is not None or not rules:
            raise ValueError('unexpected ranked alternative')
        if visits is None:
            retained.append(None)
            continue
        if path[:len(rules)] != rules:
            raise ValueError('not a region prefix')
        current = visits.get('stageOutputBounds')
        if current is None:
            if len(path) != 1:
                raise ValueError('missing chain bounds')
            m = visits['intermediateElements']
            current = [[m, m]] if m is not None else [[0, visits['fusedVisits']]]
        if len(current) != len(path) or (bounds is not None and current != bounds):
            raise ValueError('inconsistent stage bounds')
        bounds = current
        retained.append(list(range(len(path) - len(rules))))
    if bounds is None:
        return None
    stages = []
    for rule, (lo, hi) in zip(reversed(path), bounds, strict=True):
        if not 0 <= lo <= hi:
            raise ValueError('invalid stage bounds')
        modeled = rule == 'Array.foldl_filter'
        stages.append(dict(rule=rule, outputBounds=[lo, hi],
                           scenario='persistent-empty-then-exclusive' if modeled else None,
                           pushes=lo if modeled and lo == hi else None, totals=None))
    return dict(stages=stages, originalStages=list(range(len(path))), candidateStages=retained)


def attach(report):
    pending = []
    for row in report['rankings']:
        for path, rank in zip(row['proofPaths'], row['siteRanks'], strict=True):
            table = stage_table(path, rank)
            rank['conditionalStorage'] = table
            if table is not None:
                pending.extend(s for s in table['stages'] if s['pushes'] is not None)
    totals = summaries({s['pushes'] for s in pending})
    for stage in pending:
        stage['totals'] = totals[stage['pushes']]
    return report


if __name__ == '__main__':
    work.main(attach)
