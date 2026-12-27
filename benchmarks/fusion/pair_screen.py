"""Read a complete trusted calls.py run on stdin. No data crosses visibility modes."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from calls import shadow_decision
from order_trial import tools


def pairs(rows):
    by_key = {(r['visibility'], r['root']): r for r in rows}
    if len(by_key) != len(rows) or not rows or not all(r['diagnosticOnly'] is True for r in rows):
        raise ValueError('duplicate, empty or non-diagnostic input')
    decisions = []
    for (mode, root), original in by_key.items():
        if root.endswith('.trialFold'):
            if 'shadowDecision' in original or (mode, root.removesuffix('.trialFold')) not in by_key:
                raise ValueError('unpaired trial')
            continue
        trial = by_key.get((mode, root + '.trialFold'))
        if trial is None:
            raise ValueError('unpaired original')
        d = original['shadowDecision']
        if d != shadow_decision(dict(original, sourceRanking=d['sourceRanking']), trial):
            raise ValueError('inconsistent two-sided screen')
        decisions.append(dict(visibility=mode, **d))
    return decisions


def screen(decisions):
    p = subprocess.run(['lean', '--run', 'benchmarks/fusion/PairScreen.lean'],
                       input=json.dumps(decisions) + '\n', text=True, capture_output=True, timeout=120)
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return json.loads(p.stdout)


def enrich(rows):
    decisions = pairs(rows)
    with tempfile.TemporaryDirectory() as work:
        os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
        tools(Path(work))
        subprocess.run(['lean', '--root=benchmarks/fusion', '-o', Path(work) / 'Admission.olean',
                        'benchmarks/fusion/Admission.lean'], check=True, timeout=120)
        results = screen(decisions)
    for d, result in zip(decisions, results, strict=True):
        expected = 'fail' if d['observedBlockers'] else 'unknown'
        if result != dict(visibility=d['visibility'], equation=d['equation'],
                          scope='whole-definition', eligibleCost=None,
                          signatureChanged=bool(d['impureSignatureDifferences']),
                          screen=dict(executable=expected, resource='unknown', rawCost=None)):
            raise ValueError(result)
        d['admission'] = result
    return decisions


if __name__ == '__main__':
    for decision in enrich([json.loads(line) for line in sys.stdin]):
        print(json.dumps(decision))
