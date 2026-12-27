#!/bin/sh
# The cost of CPUID and of the entry on this machine: test/time.sh. Run after `lake build` here and in ../../image.
set -eu
cd "$(dirname "$0")/.."
cc=${CC:-clang}
image=${IMAGE:-../../image/.lake/build/bin/image}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run test/Bytes.lean "$tmp"
"$image" object x86_64 "$tmp/k.o" filter_mod3="$tmp/filter_mod3.bin"
$cc -O2 -Wall test/time.c test/caller.c "$tmp/k.o" -o "$tmp/time"
"$tmp/time"
