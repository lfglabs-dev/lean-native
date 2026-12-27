"""Trusted diagnostic only. Run from repo root with the project's built
LeanNative.Driver.ReplaceGate and its dependencies on LEAN_PATH. No timings.
The stdout JSONL describes fresh elaboration, not linked code or effect safety.
toolchainMono describes saved mono declarations reached from outsideQuiet names,
not the linked implementations. standardC is optional impure signature metadata,
not a runtime contract. Missing bodies and indirect targets remain unknown.
stockMatched is the production fresh-compilation comparison; false includes
unavailable replay. The original row also carries a two-sided shadowDecision;
it never authorizes installation, even if all observed checks agree.
moduleReplayMatched uses flat-record reconstruction and exported-level direct
imports. It does not imply a stock match, quiet behavior, or linked equivalence.
Only module fixtures are supported. visibility distinguishes default imports
from a separate import-all control. directPrivate uses the same direct imports
as moduleReplay but changes the Lean import level to private.
Only reconstruction callback failures have an error; subsequent misses include
compiler failures as well as comparison failures.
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
    rankings = {}
    control = False
    for line in out.decode().splitlines():
        if line.startswith('trial ') and line.endswith('csimp false'):
            continue
        row = json.loads(line)
        if 'rankEquation' in row:
            equation = row['rankEquation']
            paths, ranks = row['proofPaths'], row['siteRanks']
            if equation in rankings or not paths or len(paths) != len(ranks):
                raise ValueError(row)
            for path, rank in zip(paths, ranks):
                offers = rank['alternatives']
                if (rank['baseline'] is not None or rank['selected'] is not None
                        or rank['target'] != 'uncalibrated' or not path
                        or path not in [rules for rules, _ in offers]
                        or any(cost is not None for _, cost in offers)):
                    raise ValueError(row)
            rankings[equation] = {'proofPaths': paths, 'siteRanks': ranks}
            continue
        if 'monoControl' in row:
            probe = {x['name']: x for x in row['monoControl']}
            if (control or not row['diagnosticOnly'] or probe['MissingDiagnosticNode']['kind'] != 'missing'
                    or not probe['List.foldl._redArg']['indirect']):
                raise ValueError(row)
            control = True
            continue
        graph = {x['name']: x for x in row['toolchainMono']}
        pending = set(row['outsideQuiet'])
        visited = set()
        while pending:
            name = pending.pop()
            visited.add(name)
            node = graph[name]
            if node['kind'] not in {'missing', 'constructor', 'extern', 'body'}:
                raise ValueError(node)
            pending.update(set(node['named']) - visited)
        if set(graph) != visited or len(graph) != len(row['toolchainMono']):
            raise ValueError(row)
        root = row['root']
        if root.startswith('traced') and graph['dbgTrace']['kind'] != 'extern':
            raise ValueError(row)
        if root in ('report', 'report.trialFold'):
            leaves = {n for n, x in graph.items() if x['kind'] == 'extern' and not x['gateQuiet']}
            if leaves != {'Nat.mul', 'Array.mkEmpty', 'Array.toList', 'Array.push'}:
                raise ValueError(f'revisit external dependencies: {leaves}')
            expected_slots = {
                'Nat.mul': ('lean_nat_mul', [True, True], ['tobj', 'tobj'], 'tobj'),
                'Array.mkEmpty': ('lean_mk_empty_array_with_capacity', [True], ['tobj'], 'obj'),
                'Array.push': ('lean_array_push', [False, False], ['obj', 'tobj'], 'obj'),
                'Array.toList': ('lean_array_to_list', [False], ['obj'], 'tobj'),
            }
            for n in leaves:
                slots = graph[n]['standardC']
                if not slots or (slots['symbol'], slots['borrow'], slots['types'], slots['result']) != expected_slots[n]:
                    raise ValueError(f'revisit toolchain C signature: {n}: {slots}')
            if any(x['kind'] == 'missing' or x['indirect'] for x in graph.values()):
                raise ValueError(row)
        if root in rows or not row['diagnosticOnly']:
            raise ValueError(row)
        base = root.removesuffix('.trialFold')
        ctor = {'labelSum': 'Label.mk', 'nestedSum': 'Nested.mk'}.get(base)
        for mode in ('recordReplay', 'directPrivate', 'moduleReplay'):
            status, error = row[mode + 'Status'], row[mode + 'Error']
            if ctor:
                expected_result = ('reconstruction-failed', f'unsupported field: {ctor}')
            elif row[mode + 'Matched']:
                expected_result = ('matched', None)
            else:
                expected_result = ('unconfirmed-after-reconstruction', None)
            if (status, error) != expected_result:
                raise ValueError(f'unexpected replay reason: {row}')
        if row['directPrivateMatched'] != row['recordReplayMatched']:
            raise ValueError(f'revisit direct vs flattened private imports: {row}')
        rows[root] = row
    if not control or set(rows) != {n + suffix for n in expected for suffix in ['', '.trialFold']}:
        raise ValueError(rows)
    if set(rankings) != {rows[name]['equation'] for name in expected}:
        raise ValueError('unpaired site rankings')
    for name in expected:
        rows[name]['sourceRanking'] = rankings[rows[name]['equation']]
    return rows


def shadow_decision(original, trial):
    """Explain retention of the original. Never treat missing evidence as permission."""
    if (trial['root'] != original['root'] + '.trialFold'
            or trial['equation'] != trial['root'] + '.equation'
            or trial['equation'] != original['equation'] or trial['axioms'] != original['axioms']):
        raise ValueError('inconsistent proof endpoints or dependencies')
    reasons = []
    for row in (original, trial):
        for failed, reason in [(not row['stockMatched'], 'stock-unconfirmed'),
                               (row['outsideQuiet'], 'outside-quiet'),
                               (row['localIndirectBodies'], 'local-indirect'),
                               (any(n['kind'] == 'missing' for n in row['toolchainMono']), 'missing-mono'),
                               (any(n['indirect'] for n in row['toolchainMono']), 'mono-indirect')]:
            if failed:
                reasons.append({'root': row['root'], 'reason': reason})
    a, b = original['impureSignature'], trial['impureSignature']
    differences = [key for key in ('types', 'borrow', 'result') if a[key] != b[key]]
    return {'original': original['root'], 'alternative': trial['root'], 'equation': trial['equation'],
            'sourceRanking': original['sourceRanking'],
            'observedBlockers': reasons, 'impureSignatureDifferences': differences,
            'unestablished': ['executable-equivalence', 'linked-identity', 'profitability'],
            'baselineCost': None, 'alternativeCost': None, 'selected': original['root'],
            'installed': False}


def visibility_probe(src, work, baseline, targets):
    """Change only visibility in a separate diagnostic input, never in the benchmark."""
    if not src.startswith('module\n'):
        raise ValueError('expected module header')
    variant = src.replace('module\n', 'module\nimport all Init.Data.List.Impl\n', 1)
    expected = [n for n in baseline if not n.endswith('.trialFold')]
    rows = scan(variant, work, expected)
    for key, row in rows.items():
        prev = baseline[key]
        if row['moduleReplayMatched'] != prev['moduleReplayMatched']:
            raise ValueError(f'module comparison changed across visibility controls: {row}')
        if key.removesuffix('.trialFold') not in targets:
            if row != prev:
                raise ValueError(f'unexpected control change: {row}')
            continue
        removed = set(prev['calls']) - set(row['calls'])
        added = set(row['calls']) - set(prev['calls'])
        if len(removed) != 1 or added != {next(iter(removed)) + '._redArg'}:
            raise ValueError(f'revisit call delta: {row}')
        if not row['recordReplayMatched'] or row['stockMatched'] != key.startswith('prefixSum'):
            raise ValueError(f'revisit visibility replay: {row}')
    return rows


def check(work):
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    search = os.environ.get('LEAN_PATH', '')
    tools(work)
    os.environ['LEAN_PATH'] = search  # load the driver, not the trial-only oleans
    fixture = Path('benchmarks/fusion/CallCases.lean').read_text()
    cases = scan(fixture, work,
                 ['plain', 'traced', 'callback', 'subtotal', 'nestedSum', 'prefixSum',
                  'flaggedSum', 'labelSum', 'changed'])
    if 'Nat.sub' not in cases['changed']['calls'] or 'Nat.sub' in cases['changed.trialFold']['calls']:
        raise ValueError('revisit scoped csimp control')
    for name, row in cases.items():
        base = name.removesuffix('.trialFold')
        if row['stockMatched'] != (base in {'plain', 'traced', 'callback'}):
            raise ValueError(f'revisit stock comparison: {row}')
        added = base in {'subtotal', 'flaggedSum'} or name == 'changed.trialFold'
        if row['recordReplayMatched'] != (row['stockMatched'] or added):
            raise ValueError(f'revisit record comparison: {row}')
        if row['moduleReplayMatched'] != (row['recordReplayMatched'] or base == 'prefixSum'):
            raise ValueError(f'revisit module comparison: {row}')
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
    src = 'module\nmeta import Generate\npublic section\n' + before + '\n#trial_fold off rank_sites\ndef main ' + after
    report = scan(src, work, ['report'])
    if any(row['stockMatched'] or row['recordReplayMatched'] for row in report.values()):
        raise ValueError('revisit open report replay result')
    if not all(row['moduleReplayMatched'] for row in report.values()):
        raise ValueError('open report module replay failed')
    if not all(row['outsideQuiet'] for row in report.values()):
        raise ValueError('revisit open report quiet-list result')
    for rows, source, targets in [(cases, fixture, {'prefixSum'}), (report, src, {'report'})]:
        variant = visibility_probe(source, work, rows, targets)
        for mode, result in [('default', rows), ('import all Init.Data.List.Impl', variant)]:
            for name in sorted(result):
                row = {'visibility': mode, **result[name]}
                if not name.endswith('.trialFold'):
                    row['shadowDecision'] = shadow_decision(row, result[name + '.trialFold'])
                    del row['sourceRanking']
                print(json.dumps(row))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
