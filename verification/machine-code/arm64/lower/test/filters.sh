#!/bin/sh
# Checks and times the compiled filters, boxed and packed, next to the expert loop. Run after `lake build ArmLower` in the root.
# test/filters.sh [OUT]; CC can be set. On ARM64 Linux: QEMU=native CORE=n. Else QEMU is qemu-aarch64 (times mean nothing).
# OUT keeps the program: OUT N ITERS.
set -eu
cd "$(dirname "$0")/.."
root=$(cd ../../../.. && pwd)
qemu=${QEMU:-qemu-aarch64}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake -d "$root" env lean --run test/Filters.lean "$tmp/filters.s"
${CC:-clang} --target=aarch64-linux-gnu -O3 -static -Wall ${CFLAGS:-} test/filters.c "$tmp/filters.s" -o "$tmp/filters"
if [ $# -ge 1 ]; then cp "$tmp/filters" "$1"; fi
if [ "$qemu" = native ]; then
  : "${CORE:?set CORE, the core to run on}"
  for n in 0 1 3 4 15 16 17 63 64 65 1003; do taskset -c "$CORE" "$tmp/filters" $n 1 > "$tmp/log" || { cat "$tmp/log"; exit 1; }; done
  for n in 10000 1000000; do echo "$n numbers:"; taskset -c "$CORE" "$tmp/filters" $n 1001; done
else
  for cpu in max,sve-default-vector-length=16 max,sve-default-vector-length=32 max,sve-default-vector-length=64 max,sve=off; do
    for n in 0 1 3 4 15 16 17 31 32 63 64 65 80 1003 100000; do
      "$qemu" -cpu $cpu "$tmp/filters" $n 1 > "$tmp/log" || { echo "$cpu, $n numbers:"; cat "$tmp/log"; exit 1; }
    done
    echo "$cpu: right"
  done
fi
echo passed
