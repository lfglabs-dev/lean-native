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
print(f'fold diagnostic rows: {counts}')
PY
