#!/bin/bash
# Reproduces the whole report on x86-64 or ARM64 Linux. See NEEDS.md for what the machine must have.
# Usage: run_all.sh <work folder> [out folder] [program ...]      (ROUNDS=16, CPU=<n>, BUILD_MEM_GB=<n> can be set)
# Safe to run again after an interruption: finished builds and timed cells are kept.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); W=$(realpath -m "$1"); OUT=$(realpath -m "${2:-$W/report}"); shift; [ $# -gt 0 ] && shift
export LEAN_NATIVE_TELEMETRY=off PYTHONDONTWRITEBYTECODE=1
export PATH="$PATH:${ELAN_HOME:-$HOME/.elan}/bin"

missing=
for c in elan lake git curl tar xz python3 clang ld.lld nm strip lscpu; do command -v "$c" >/dev/null || missing="$missing $c"; done
[ -z "$missing" ] || { echo "missing commands:$missing (see NEEDS.md)" >&2; exit 1; }
python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))' || { echo "python 3.11 or newer is needed" >&2; exit 1; }
elan toolchain list | grep -q 'lean4[:-]*v4\.37\.1' || elan toolchain install leanprover/lean4:v4.37.1

mkdir -p "$W"
bash "$HERE/build_compilers.sh" "$W"
P() { python3 -u "$HERE/perf.py" "$W" "$@"; }
P setup
P build "$@"
P time "$@"
P scale "$@"
P buildtime "$@"
P report "$OUT"
