#!/bin/sh
# The plans on this machine (it needs AVX-512), with the feature words of CPUs with and without it; needs clang.
# test/run.sh [SEED [COUNT]]; CC can be set. Run after `lake build cases`.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
${CC:-clang} -O1 -Wall ../entry/test/harness.c -o "$tmp/harness"
for kind in arrays words; do
  .lake/build/bin/cases "$tmp/cases" "${1:-1}" "${2:-100}" $kind > "$tmp/log"
  cat "$tmp/log"
  want=$(sed -n 's/^all: \([1-9][0-9]* cases, [1-9][0-9]* run\), [1-9].*/\1/p' "$tmp/log")
  [ -n "$want" ] || { echo "NOT passed: no cases"; exit 1; }
  if "$tmp/harness" "$tmp/cases" > "$tmp/log"; then code=0; else code=$?; fi
  cat "$tmp/log"
  if [ "$code" != 0 ] || ! grep -q "^$want .* 0 failures\$" "$tmp/log"; then echo "NOT passed: exit code $code, expected $want"; exit 1; fi
done
echo "6 cases, the first 4 of them wrong:"
.lake/build/bin/cases "$tmp/cases" 1 1 wrong
if "$tmp/harness" "$tmp/cases" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
bad=$(sed -n 's/^case \([0-9]*\): .*/\1/p' "$tmp/log" | tr '\n' ' ')
if [ "$code" != 1 ] || [ "$bad" != "0 1 2 3 " ]; then echo "NOT passed: expected the cases 0 to 3"; exit 1; fi
echo passed
