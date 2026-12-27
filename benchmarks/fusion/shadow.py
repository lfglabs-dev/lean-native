"""Offline discovery only. Run at repo root on trusted, standalone Lean sources.

python3 -B benchmarks/fusion/shadow.py benchmarks/ordinary/programs/*.lean
Each file gets an isolated module directory. No benchmark inputs are executed;
Lean elaboration itself can run code. A tool failure aborts, never counts as a miss.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def lean(env, *args):
    return subprocess.run(['lean', *args], env=env, check=True, text=True,
                          stdout=subprocess.PIPE, timeout=90).stdout


def scan(env, root, source):
    with tempfile.TemporaryDirectory(dir=root) as work:
        local = dict(env, LEAN_PATH=os.pathsep.join([work, env['LEAN_PATH']]))
        lean(local, '--root=' + str(source.parent), '-o', Path(work) / source.with_suffix('.olean').name, source)
        output = lean(local, '--run', 'benchmarks/fusion/Shadow.lean', source.stem)
        rows = [json.loads(line) for line in output.splitlines()]
        tags = {'declaration', 'wholeDefinition', 'skippedDefinition'}
        if any(len(tags.intersection(row)) != 1 for row in rows):
            raise ValueError(f'unknown or ambiguous row in {source}')
        sites = [s for s in rows if 'declaration' in s]
        whole = [s for s in rows if 'wholeDefinition' in s]
        if any(s['installed'] for s in whole):
            raise ValueError('unexpected installation')
        if any(s['installed'] or s['decision']['selected'] is not None or
               s['localEquationsReplayed'] != len(s['decision']['alternatives']) for s in sites):
            raise ValueError(f'unexpected shadow decision for {source}')
        return {'source': str(source), 'sites': sites, 'whole': whole,
                'skipped': [s for s in rows if 'skippedDefinition' in s]}


if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit('specify trusted standalone .lean files')
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        env = dict(os.environ, LEAN_PATH=work, LEAN_NUM_THREADS='1')
        (root / 'LeanNative/Rewrite').mkdir(parents=True)
        for name in ['Stages', 'OrderedOffers']:
            mod = Path('LeanNative/Rewrite') / name
            lean(env, '-o', root / mod.with_suffix('.olean'), mod.with_suffix('.lean'))
        lean(env, '--root=benchmarks/fusion', '-o', root / 'Proposal.olean', 'benchmarks/fusion/Proposal.lean')
        if sys.argv[1:] == ['--self-test']:
            probe = scan(env, root, Path(__file__).with_name('ShadowCases.lean').resolve())
            counts = sorted((s['status'], s['localEquationsReplayed']) for s in probe['sites'])
            reasons = {s['reason'] for s in probe['skipped']}
            expected = [('no_matching_producer_rule', 0), ('unmeasured', 1), ('unmeasured', 1), ('unmeasured', 2)]
            if counts != expected or reasons != {
                    'unsafe_or_partial', 'internal_definition'}:
                raise ValueError(f'unexpected replay or coverage: {probe}')
            paths = sorted(s['proposedPaths'] for s in probe['whole'])
            if paths != [[['Array.foldl_map']], [['List.foldl_map'], ['List.foldl_map']]]:
                raise ValueError(f'unexpected whole-definition replay: {probe}')
            print('shadow self-test passed')
            sys.exit(0)
        for path in dict.fromkeys(Path(p).resolve() for p in sys.argv[1:]):
            print(json.dumps(scan(env, root, path)), flush=True)
