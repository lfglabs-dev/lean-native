"""Trusted diagnostic only. Run from repo root with the project's built
LeanNative.Driver.ReplaceGate and its dependencies on LEAN_PATH. No timings.
The stdout JSONL describes fresh elaboration, not linked code or effect safety.
Indirect applications inside imports are not inspected. stockMatched is the
production fresh-compilation comparison; false includes unavailable replay.
"""
import json
import os
from pathlib import Path
import tempfile
from order_trial import timed, tools


def scan(src, work, expected):
    path = work / 'Main.lean'
    path.write_text(src)
    _, out, _ = timed(['lean', '--run', 'benchmarks/fusion/Calls.lean', path, work], Path.cwd())
    rows = {}
    for line in out.decode().splitlines():
        if line.startswith('trial ') and line.endswith('csimp false'):
            continue
        row = json.loads(line)
        root = row['root']
        if root in rows or not row['diagnosticOnly']:
            raise ValueError(row)
        rows[root] = row
    if set(rows) != {n + suffix for n in expected for suffix in ['', '.trialFold']}:
        raise ValueError(rows)
    return rows


def check(work):
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    search = os.environ.get('LEAN_PATH', '')
    tools(work)
    os.environ['LEAN_PATH'] = search  # load the driver, not the trial-only oleans
    cases = scan(Path('benchmarks/fusion/CallCases.lean').read_text(), work,
                 ['plain', 'traced', 'callback', 'subtotal', 'nestedSum', 'prefixSum',
                  'flaggedSum', 'labelSum', 'changed'])
    if 'Nat.sub' not in cases['changed']['calls'] or 'Nat.sub' in cases['changed.trialFold']['calls']:
        raise ValueError('revisit scoped csimp control')
    for name, row in cases.items():
        base = name.split('.')[0]
        if row['stockMatched'] != (base in {'plain', 'traced', 'callback'}):
            raise ValueError(f'revisit stock comparison: {row}')
        added = base in {'subtotal', 'flaggedSum'} or name == 'changed.trialFold'
        if row['recordReplayMatched'] != (row['stockMatched'] or added):
            raise ValueError(f'revisit record comparison: {row}')
        if ('dbgTrace' in row['outsideQuiet']) != name.startswith('traced'):
            raise ValueError(row)
        if bool(row['localIndirectBodies']) != name.startswith('callback'):
            raise ValueError(row)
    if cases['callback.trialFold']['calls'] != cases['plain.trialFold']['calls']:
        raise ValueError('revisit named-call counterexample')
    if cases['plain.trialFold']['outsideQuiet'] or not cases['plain']['outsideQuiet']:
        raise ValueError('revisit two-sided quiet screen')
    root = Path('benchmarks/ordinary')
    spec = next(p for p in json.loads((root / 'suite.json').read_text())['programs']
                if p['name'] == 'order_report')
    if spec['held_out'] is not False:
        raise ValueError('not an open fixture')
    before, after = (root / 'programs/order_report.lean').read_text().split('def main ')
    src = 'module\nmeta import Generate\npublic section\n' + before + '\n#trial_fold off\ndef main ' + after
    report = scan(src, work, ['report'])
    if any(row['stockMatched'] or row['recordReplayMatched'] for row in report.values()):
        raise ValueError('revisit open report replay result')
    if not all(row['outsideQuiet'] for row in report.values()):
        raise ValueError('revisit open report quiet-list result')
    for rows in [cases, report]:
        for name in sorted(rows):
            print(json.dumps(rows[name]))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
