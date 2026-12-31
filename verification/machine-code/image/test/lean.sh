#!/bin/sh
# The proved x86-64 sum in a Lean program, linked by `leanc`, run and checked. test/lean.sh DIR (made by test/link.sh).
set -eu
cd "$(dirname "$0")/.."
image=${IMAGE:-.lake/build/bin/image}; d=$1/x86_64; o=$1/lean; mkdir -p "$o"
lean -c "$o/main.c" test/lean_main.lean
for O in -O0 -O2 -O3; do
  leanc -c $O test/lean_stub.c -o "$o/stub.o"
  leanc -c $O "$o/main.c" -o "$o/main.o"
  for l in "" -no-pie; do
    leanc $l -Wl,-z,separate-loadable-segments "$o/main.o" "$o/stub.o" "$d/kernels.o" -o "$o/prog"
    [ "$("$o/prog")" = 30 ] || { echo "wrong result"; exit 1; }
    $image check "$o/prog" sum_u64 "$d/sum_u64.bin" lean_total "$o/stub.o"
  done
done
