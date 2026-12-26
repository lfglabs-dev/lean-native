#!/bin/sh
# Checks and times vector loops with and without copies of the body. Run after `lake build ArmLower` in the root.
# test/loops.sh [OUT]; CC can be set. On ARM64 Linux: QEMU=native CORE=n. Else QEMU is qemu-aarch64: it gives no times, but
# the number of instructions of one call. OUT keeps the program: OUT N ITERS [LOOP].
set -eu
cd "$(dirname "$0")/.."
root=$(cd ../../../.. && pwd)
qemu=${QEMU:-qemu-aarch64}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake -d "$root" env lean --run test/Loops.lean "$tmp/loops.s"
${CC:-clang} --target=aarch64-linux-gnu -O3 -static -Wall ${CFLAGS:-} test/loops.c "$tmp/loops.s" -o "$tmp/loops"
if [ $# -ge 1 ]; then cp "$tmp/loops" "$1"; fi
if [ "$qemu" = native ]; then
  : "${CORE:?set CORE, the core to run on}"
  for n in 0 1 4 15 16 17 1003; do taskset -c "$CORE" "$tmp/loops" $n 1 > "$tmp/log" || { cat "$tmp/log"; exit 1; }; done
  for n in 4 8 16 20 64 1000 10000 1000000; do echo "$n numbers:"; taskset -c "$CORE" "$tmp/loops" $n 1001; done
  exit
fi
for cpu in max,sve-default-vector-length=16 max,sve-default-vector-length=32 max,sve-default-vector-length=64 max,sve=off; do
  for n in 0 1 3 4 7 8 15 16 17 31 32 33 63 64 65 1003 100000; do
    "$qemu" -cpu $cpu "$tmp/loops" $n 1 > "$tmp/log" || { echo "$cpu, $n numbers:"; cat "$tmp/log"; exit 1; }
  done
  echo "$cpu: right"
done
sizes="0 4 8 12 16 20 28 32 64 1000 10000"
echo "instructions of one call, for numbers:" $sizes
${NM:-llvm-nm} -S "$tmp/loops" | grep -E ' [Tt] (sum|map|compress32|compress64|packed|boxed)_[1n]$' | while read -r at size _ name; do
  line=$name
  for n in $sizes; do
    "$qemu" -cpu max,sve-default-vector-length=16 -one-insn-per-tb -d exec,nochain -dfilter "0x$at+0x$size" -D "$tmp/trace" \
      "$tmp/loops" $n 1 "$name" > /dev/null
    line="$line $(grep -c '^Trace' "$tmp/trace" || true)"
  done
  echo "$line"
done
echo passed
