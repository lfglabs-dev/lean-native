#!/usr/bin/env bash
# Run from the repository root after building LeanNative and lean-native.
# Trusted open fixtures only. No timing benchmarks or automatic installation.
set -euo pipefail
export LEAN_NUM_THREADS=2 LEAN_ABORT_ON_PANIC=1
export LEAN_PATH="${LEAN_PATH:-$PWD/.lake/build/lib/lean:$PWD/.lake/packages/lean-sys/.lake/build/lib/lean}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B benchmarks/fusion/shadow.py --self-test
python3 -B benchmarks/fusion/batch.py
python3 -B benchmarks/fusion/pair.py
lean --run benchmarks/fusion/Caller.lean --linked
python3 -B benchmarks/fusion/calls.py > "$work/calls.jsonl"
python3 - "$work/calls.jsonl" <<'PY'
from collections import Counter
import json, sys
with open(sys.argv[1]) as f:
    rows = [json.loads(line) for line in f]
counts = Counter(r['visibility'] for r in rows)
expected = {'default': 20, 'import all Init.Data.List.Impl': 20}
if counts != expected or not all(r['diagnosticOnly'] is True for r in rows):
    raise SystemExit(f'unexpected fold diagnostic coverage: {counts}')
for mode in expected:
    decisions = [r['shadowDecision'] for r in rows if r['visibility'] == mode and 'shadowDecision' in r]
    if len(decisions) != 10 or any(d['installed'] is not False or d['selected'] != d['original']
                                   or d['baselineCost'] is not None or d['alternativeCost'] is not None
                                   for d in decisions):
        raise SystemExit('unexpected shadow decision')
    changed = {d['original'] for d in decisions if d['impureSignatureDifferences'] == ['borrow']}
    if changed != {'changed', 'flaggedSum', 'labelSum', 'nestedSum', 'plain', 'subtotal'}:
        raise SystemExit(f'revisit borrow differences: {changed}')
    for d in decisions:
        count = 2 if d['original'] == 'report' else 1
        if d['sourceRanking']['proofPaths'] != [['List.foldl_map']] * count:
            raise SystemExit(f'unexpected ranked proof paths: {d}')
    by_name = {d['original']: d['observedBlockers'] for d in decisions}
    if by_name['plain'] != [{'root': 'plain', 'reason': 'outside-quiet'}]:
        raise SystemExit('expected original-only quiet blocker')
    if {b['root'] for b in by_name['callback'] if b['reason'] == 'local-indirect'} != {'callback', 'callback.trialFold'}:
        raise SystemExit('expected both callback blockers')
print(f'fold diagnostic rows: {counts}')
PY
