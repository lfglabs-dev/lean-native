#!/bin/sh
# Every form of `X86Lower.forms` on this processor against the CPU model: see HARDWARE.md. Run after `lake build`.
# test/hardware.sh [SEED [CASES-PER-FORM]]; CC can be set.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in popcnt avx512f avx512dq avx512vl; do
  grep -qw "$f" /proc/cpuinfo || { echo "this processor has no $f"; exit 2; }
done
${CC:-clang} -O1 -Wall test/hardware.c -o "$tmp/hardware"
mkfifo "$tmp/cases"
# The exit codes of both programs count.
lake env lean -j 1 --run test/Hardware.lean "${1:-1}" "${2:-512}" > "$tmp/cases" & cases=$!
if "$tmp/hardware" < "$tmp/cases" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
wait $cases
[ "$code" = 0 ] || { echo "NOT passed"; exit "$code"; }
echo "one wrong case for each form; every one has to be reported:"
lake env lean -j 1 --run test/Hardware.lean "${1:-1}" 1 wrong > "$tmp/wrong"
if "$tmp/hardware" < "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
tail -n 1 "$tmp/log"
if [ "$code" != 1 ] || ! grep -Eq '^([0-9]+) forms, 0 without cases, \1 with differences; \1 cases, \1 differences' "$tmp/log"; then
  echo "NOT passed: a wrong case was not reported"
  exit 1
fi
echo passed
