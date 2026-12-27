"""Run from repo root. Trusted standalone smoke test, not a timing experiment."""
import json
import os
from pathlib import Path
import tempfile
from order_trial import tools, timed


def check(work):
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    tools(work)
    timed(['lean', 'benchmarks/fusion/ProofBudget.lean'], Path.cwd())
    source = Path('benchmarks/fusion/Batch.lean').read_text()
    # The proof experiment takes the ordinary Array chain, not loop lowering.
    # The independent ranker must see both prefixes plus the optional loop.
    probe = work / 'Rank.lean'
    probe.write_text('''module
meta import Generate
public section
def multi (xs : Array Nat) := ((xs.map Nat.succ).map Nat.succ).foldl Nat.add 0
#trial_fold off rank_sites
/-- error: rank_sites requires off -/
#guard_msgs in
#trial_fold on rank_sites
''')
    _, output, _ = timed(['lean', 'Rank.lean'], work)
    rows = [json.loads(line) for line in output.splitlines() if line.startswith(b'{')]
    path = ['Array.foldl_map'] * 2
    alternatives = [[path[:1], None], [path, None],
                    [path + ['LeanNative.Rewrite.OrderedOffers.lowerFold'], None]]
    if rows != [{'rankEquation': 'multi.trialFold.equation', 'proofPaths': [path],
                 'siteRanks': [{'target': 'uncalibrated', 'baseline': None,
                                'alternatives': alternatives, 'selected': None}]}]:
        raise ValueError(rows)
    for enabled in (False, True):
        mode = 'on' if enabled else 'off'
        d = work / mode
        d.mkdir()
        (d / 'Main.lean').write_text(source.replace('#trial_fold on', '#trial_fold ' + mode))
        _, out, _ = timed(['lean', '-c', 'main.c', 'Main.lean'], d)
        for msg in (b'skip blocked: trial name collision', b'skip old: rejected dependency old',
                    b'skip denied: rejected dependency hop',
                    b'trial first = first.trialFold; rules [[List.foldl_map]]',
                    b'trial second = second.trialFold; rules [[Array.foldl_map]]'):
            if out.count(msg) != 1:
                raise ValueError(out)
        _, _, body = (d / 'main.c').read_text().split('LEAN_EXPORT lean_object* _lean_main(')
        code = body.split('\n}', 1)[0]
        for name in ('first', 'second', 'blocked', 'denied'):
            target = name + ('_trialFold' if enabled and name in ('first', 'second') else '')
            other = name if target != name else name + '_trialFold'
            if f' = l_{target}(' not in code or f' = l_{other}(' in code:
                raise ValueError(f'{mode}: unexpected caller edge for {target}')
        timed(['leanc', '-O3', '-flto=thin', 'main.c', '-o', 'bench'], d)
        _, out, err = timed(['./bench', 'ab', 'c'], d)
        if out != b'(5, (5, (1, (5, 5))))\n' or err:
            raise ValueError((out, err))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
    print('batch smoke test passed')
