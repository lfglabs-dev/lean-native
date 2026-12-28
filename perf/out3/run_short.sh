#!/bin/bash
# The shortest run that still gives intervals, for an 8-core machine: under 5 hours in all.
# Usage: run_short.sh <work folder> <out folder> [program ...]     Safe to run again: finished work is kept.
# LIMIT (a timeout(1) duration, default 255m) stops the run; a report is still written from what is finished.
HERE=$(cd "$(dirname "$0")" && pwd); W=$(realpath -m "$1"); OUT=$(realpath -m "$2"); shift 2
export ROUNDS=11 PYTHONDONTWRITEBYTECODE=1 LEAN_NATIVE_TELEMETRY=off
export SKIP="bit_count nb_life.large"
export SKIP_REVS="feat"
export SKIP_VARIANTS="d918-thin r8954-thin C1-cpunative C2-ltooff C2-cpunative C1-dataflow D1 D1-ltooff D1-cpunative D2 D2-ltooff D2-cpunative C18-loop C23-loop"
export PATH="$PATH:${ELAN_HOME:-$HOME/.elan}/bin"
if ! timeout "${LIMIT:-255m}" bash "$HERE/run_all.sh" "$W" "$OUT" "$@"; then
  echo "!! not finished (time limit or error): checking and reporting what is there" >&2
  timeout 25m python3 -u "$HERE/perf.py" "$W" scale "$@"
  timeout 5m python3 -u "$HERE/perf.py" "$W" report "$OUT"
  exit 2
fi
