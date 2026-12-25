#!/bin/sh
# Time of `divisor_sum`, compiled bytes against clang on the LLVM text of the same program. Needs clang.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build LeanNative.Backend.LLVMAst.PP > "$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
lake env lean --run test/Text.lean "$tmp"
cc=${CC:-clang}
one() { sed "s/@divisor_sum/@$1/" "$tmp/divisor.ll" > "$tmp/$1.ll"; shift; }
build() { name=$1; shift; one "$name"; "$cc" -O3 "$@" -Wno-override-module -c "$tmp/$name.ll" -o "$tmp/$name.o"; }
build base
build base_scalar -fno-vectorize -fno-slp-vectorize
build native -march=native
"$cc" -O2 test/time.c "$tmp"/*.o -o "$tmp/time"
"$cc" --version | head -1
[ -z "${KEEP:-}" ] || cp "$tmp"/*.ll "$tmp"/*.o "$KEEP"
taskset -c "${CPU:-2}" "$tmp/time" "$tmp/divisor.bin"
