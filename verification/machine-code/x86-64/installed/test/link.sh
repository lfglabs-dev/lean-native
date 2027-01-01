#!/bin/sh
# Lower two programs, link them into ordinary programs with libc (PIE and not), run those, check them, and change their bytes.
# test/link.sh DIR; CC can be set. Run after `lake build` here and in ../../image. Needs AVX-512, clang, lld, python3.
set -eu
cd "$(dirname "$0")/.."
image=../../image/.lake/build/bin/image; cc=${CC:-clang}
mkdir -p "$1"; dir=$(cd "$1" && pwd)
lake env lean --run test/Bytes.lean "$dir"
$image object x86_64 "$dir/kernels.o" sum_u64="$dir/sum_u64.bin" scale_u32="$dir/scale_u32.bin"
for kind in exec pie; do
  [ $kind = pie ] && c=-fPIE l=-pie || { c=-fno-pie; l=-no-pie; }
  for s in user main; do $cc -O2 -Wall $c -c test/$s.c -o "$dir/$s-$kind.o"; done
  $cc $l -fuse-ld=lld -Wl,-z,separate-loadable-segments "$dir/main-$kind.o" "$dir/user-$kind.o" "$dir/kernels.o" -o "$dir/$kind"
  out=$("$dir/$kind")  # on its own line, so that a crash ends the script
  echo "$kind: $out"
  for k in sum_u64 scale_u32; do $image check "$dir/$kind" $k "$dir/$k.bin" ${k%_*}_call,${k%_*}_jmp "$dir/user-$kind.o"; done
done
python3 -I test/tamper.py "$PWD/$image" "$dir"
