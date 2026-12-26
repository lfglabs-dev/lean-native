#!/bin/sh
# Compiled bytes on this machine (it needs AVX-512) against `K.denote`; needs clang or gcc.
# test/run.sh [SEED [PROGRAMS]]; CC can be set. Run after `lake build`.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
${CC:-clang} -O1 -Wall test/harness.c -o "$tmp/harness"
lake env lean --run test/Cases.lean "$tmp/cases" "${1:-1}" "${2:-300}"
"$tmp/harness" "$tmp/cases"
echo "wrong code, 6 failures expected:"
lake env lean --run test/Cases.lean "$tmp/wrong" 1 wrong
if "$tmp/harness" "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
if [ "$code" != 1 ] || ! grep -q "^6 cases, 6 failures" "$tmp/log"; then
  echo "NOT passed: a wrong case was not reported"
  exit 1
fi
: > "$tmp/none"
if "$tmp/harness" "$tmp/none"; then echo "NOT passed: a file without cases was accepted"; exit 1; fi
echo passed
