"""Run the manual four-offer diagnostic and its synthetic policy controls."""
import json
import os
from pathlib import Path
import tempfile

import resources
import work
from order_trial import timed


def run(root):
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    report = resources.attach(work.run(root, 10, None, chains=True))
    row, = [r for r in report['rankings'] if r['rankEquation'] == 'pipeline.trialFold.equation']
    rank, = row['siteRanks']
    # Second scenario: all ten inputs pass the filter. Recompute the same
    # region at exact stage sizes; do not impute unknown map storage.
    path, = row['proofPaths']
    exact = work.describe(root, [dict(path=p, elements=10, filterOutput=None,
                                      region=dict(rules=path, outputs=[10, 10, 10]))
                                 for p, _ in rank['alternatives']])
    assumed = dict(rank, conditionalVisits=exact)
    resources.attach(dict(rankings=[dict(proofPaths=[path], siteRanks=[assumed])]))
    os.environ['LEAN_PATH'] = str(root)
    src = Path('benchmarks/fusion').resolve()
    for mod in ['Admission', 'Chains']:
        timed(['lean', '--root=' + str(src), '-o', root / (mod + '.olean'), src / (mod + '.lean')], root)
    return [compare(root, src, row, rank, None, ['unknown', 'unknown']),
            compare(root, src, row, assumed, [10, 10, 10], ['fail', 'fail'])]


def compare(root, src, row, rank, outputs, partial):
    table = rank['conditionalStorage']
    capacities = [s['totals']['capacity'] if s['totals'] is not None else None for s in table['stages']]
    layouts = [None if ids is None else [capacities[i] for i in ids] for ids in table['candidateStages']]
    scenario = dict(paths=[rules for rules, _ in rank['alternatives']], layouts=layouts, ceiling=10)
    (root / 'scenario.json').write_text(json.dumps(scenario))
    _, out, _ = timed(['lean', src / 'AdmissionCases.lean'], root)
    result, = [json.loads(line) for line in out.splitlines() if line.startswith(b'{')]
    expected = {k: rank[k] for k in ('baseline', 'alternatives', 'target', 'selected')}
    if result['decision'] != expected or result['screens'] != [
            dict(resource=r, executable='unknown', rawCost=None) for r in partial + ['pass', 'unknown']]:
        raise ValueError(result)
    return dict(equation=row['rankEquation'], assumedStageOutputs=outputs, installed=False,
                **scenario, **result)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as workdir:
        print(json.dumps(run(Path(workdir))))
