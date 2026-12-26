#!/bin/sh
# The plans under qemu, on a CPU with SVE and on one without it; needs clang, ld.lld and qemu-aarch64.
# test/run.sh [SEED [COUNT]]; QEMU and CC can be set. Run after `lake build cases`.
set -eu
cd "$(dirname "$0")/.."
qemu=${QEMU:-qemu-aarch64}; cc="${CC:-clang} --target=aarch64-linux-gnu -ffreestanding -fno-stack-protector"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
$cc -nostdlib -static -O1 -fuse-ld=lld -Wall ../entry/test/harness.c -o "$tmp/harness"
for kind in arrays words; do
  .lake/build/bin/cases "$tmp/cases" "${1:-1}" "${2:-100}" $kind > "$tmp/log"
  cat "$tmp/log"
  want=$(sed -n 's/^all: \([1-9][0-9]* cases, [0-9]* run\)$/\1/p' "$tmp/log")
  [ -n "$want" ] || { echo "NOT passed: no cases"; exit 1; }
  for cpu in max max,sve-default-vector-length=16 max,sve-default-vector-length=256 max,sve=off; do
    if [ "$kind $cpu" = "words max,sve=off" ]; then
      .lake/build/bin/cases "$tmp/cases" "${1:-1}" "${2:-100}" words-no-sve > "$tmp/log"
      grep -q "^all: $want\$" "$tmp/log" || { echo "NOT passed: other cases without SVE"; exit 1; }
    fi
    echo "CPU $cpu:"
    if "$qemu" -cpu $cpu "$tmp/harness" "$tmp/cases" > "$tmp/log"; then code=0; else code=$?; fi
    cat "$tmp/log"
    if [ "$code" != 0 ] || ! grep -q ": $want and .* 0 failures\$" "$tmp/log"; then echo "NOT passed: exit code $code, expected $want"; exit 1; fi
  done
done
echo "12 cases, 9 of them wrong:"
.lake/build/bin/cases "$tmp/cases" 1 1 wrong
if "$qemu" -cpu max "$tmp/harness" "$tmp/cases" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
bad=$(sed -n 's/^\(.*bit: \)*case \([0-9]*\): .*/\2/p' "$tmp/log" | tr '\n' ' ')
if [ "$code" != 1 ] || [ "$bad" != "0 1 2 3 4 5 7 9 11 " ]; then echo "NOT passed: expected the cases 0 to 5, 7, 9 and 11"; exit 1; fi
echo passed
