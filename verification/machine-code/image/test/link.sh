#!/bin/sh
# Link the kernels into programs with clang and lld (and GNU ld), run them: AArch64 under qemu, x86-64 natively.
# test/link.sh DIR; CC and QEMU can be set. Run after `lake build` here and in ../arm64/lower.
# DIR/{aarch64,x86_64}/ then holds the objects and programs.
set -eu
cd "$(dirname "$0")/.."
dir=$1; image=.lake/build/bin/image; cc=${CC:-clang}; qemu=${QEMU:-qemu-aarch64}
mkdir -p "$dir/aarch64" "$dir/x86_64"; dir=$(cd "$dir" && pwd)
(cd ../arm64/lower && lake env lean --run test/Bytes.lean "$dir")
mv "$dir/sum_u64.bin" "$dir/compact_u32.bin" "$dir/aarch64/"
# x86-64: the proved `Kernels.Sum.code` (origin/main) and `Kernels.Compact.code` (origin/main) of ../x86-64.
for k in sum compact_step; do n=$k; [ $k = sum ] && n=sum_u64
  python3 -I -c 'import sys; open(sys.argv[2], "wb").write(bytes.fromhex(open(sys.argv[1]).read()))' \
    test/${k}_x86_64.hex "$dir/x86_64/$n.bin"
done
grep -qw avx512f /proc/cpuinfo && avx=1 || { avx=; echo "x86_64 programs are linked but not run: no AVX-512"; }
for arch in aarch64 x86_64; do
  d=$dir/$arch
  [ $arch = aarch64 ] && { run=$qemu; c2=compact_u32; } || { run=; c2=compact_step; }
  $image object $arch "$d/kernels.o" sum_u64="$d/sum_u64.bin" $c2="$d/$c2.bin"
  for kind in exec pie; do
    [ $kind = pie ] && c=-fPIE l="-static-pie" t=DYN || c=-fno-pie l=-static t=EXEC
    for s in user main; do
      $cc --target=$arch-linux-gnu -O1 -ffreestanding -fno-stack-protector $c -I"$dir" -c test/$s.c -o "$d/$s-$kind.o"
    done
    $cc --target=$arch-linux-gnu -nostdlib -fuse-ld=lld -Wl,-z,separate-loadable-segments $l "$d/main-$kind.o" "$d/user-$kind.o" "$d/kernels.o" -o "$d/$kind"
    readelf -h "$d/$kind" | grep -q "Type: *$t " || { echo "$arch $kind: wrong file type"; exit 1; }
    [ $arch = x86_64 ] && [ -z "$avx" ] && continue
    $run "$d/$kind"
    echo "$arch $kind: 23 cases, 0 failures"
  done
done
# ordinary programs with libc
d=$dir/x86_64
if [ "$(uname -m)" = x86_64 ]; then
  for ld in lld bfd; do for kind in exec pie; do
    [ $kind = pie ] && c=-fPIE l=-pie || c=-fno-pie l=-no-pie
    $cc -DLIBC -O1 $c -I"$dir" -c test/main.c -o "$d/main-libc-$kind.o"
    [ $ld = lld ] && z=separate-loadable-segments || z=separate-code
    $cc $l -fuse-ld=$ld -Wl,-z,$z "$d/main-libc-$kind.o" "$d/user-$kind.o" "$d/kernels.o" -o "$d/libc-$ld-$kind"
    [ -z "$avx" ] && continue
    text=$("$d/libc-$ld-$kind") || { echo "x86_64 libc $ld $kind failed: $text"; exit 1; }
    echo "x86_64 libc $ld $kind: $text"
  done; done
fi
