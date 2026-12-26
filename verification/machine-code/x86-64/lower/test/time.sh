#!/bin/sh
# Time of `divisor_sum`, `sum_u64` and a loop that stores: compiled bytes against clang on the LLVM text of the same programs. Needs clang.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build LeanNative.Backend.LLVMAst.PP > "$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
lake env lean --run test/Text.lean "$tmp"
cc=${CC:-clang}
build() {
  name=$1; shift
  for p in divisor sum map; do
    sed "s/@divisor_sum/@divisor_$name/; s/@sum_u64/@sum_$name/; s/@map_u64/@map_$name/" "$tmp/$p.ll" > "$tmp/${p}_$name.ll"
    "$cc" -O3 "$@" -Wno-override-module -c "$tmp/${p}_$name.ll" -o "$tmp/${p}_$name.o"
  done
}
build base
build scalar -fno-vectorize -fno-slp-vectorize
build native -march=native
"$cc" -O2 test/time.c "$tmp"/*.o -o "$tmp/time"
"$cc" --version | head -1
grep -m1 "model name" /proc/cpuinfo
[ -z "${KEEP:-}" ] || cp "$tmp"/*.ll "$tmp"/*.o "$KEEP"
taskset -c "${CPU:-2}" "$tmp/time" "$tmp"
