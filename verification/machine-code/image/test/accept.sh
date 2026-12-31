#!/bin/sh
# Ordinary programs must be accepted: test/accept.sh DIR (made by test/link.sh). For every compiler, optimisation level,
# linker and kind of program: compile test/rich.c, link it with libc, run it, check it. Then test/rewrite.c, which is not run. What is not installed is left out and named.
# Left out: -fno-plt except for clang on AArch64 (it calls through a table, which is refused), -mcmodel=large except for gcc there.
# CC64: command of clang for AArch64 with a libc; GCC64: gcc for AArch64; MUSL: musl-gcc; SYSROOT64: libc for qemu.
set -eu
cd "$(dirname "$0")/.."
image=${IMAGE:-.lake/build/bin/image}; dir=$(cd "$1" && pwd); out=$dir/accept; mkdir -p "$out"
qemu=${QEMU:-qemu-aarch64}; all=0; ran=0; bad=0
grep -qw avx512f /proc/cpuinfo && avx=1 || avx=
try() { # arch name compiler
  arch=$1; name=$2; cc=$3; d=$dir/$arch
  if ! $cc --version >/dev/null 2>&1; then echo "not tested: $name"; return; fi
  for o in -O0 -O1 -O2 -O3 -Os "-O2 -fno-plt" "-O2 -ffunction-sections -fdata-sections -g" "-O2 -mcmodel=large" "-O2 -fstack-protector-all" "-O2 -fcf-protection=full" "-O2 -mbranch-protection=standard"; do
    for ld in lld bfd; do for kind in exec static pie static-pie shared-code; do
      case $kind in exec) c=-fno-pie l=-no-pie;; static) c=-fno-pie l=-static;; pie) c=-fPIE l=-pie;; static-pie) c=-fPIE l=-static-pie;; *) c=-fPIC l=-pie;; esac
      [ $ld = lld ] && z=separate-loadable-segments || z=separate-code
      [ "$o" = "-O2 -ffunction-sections -fdata-sections -g" ] && z="$z -Wl,--gc-sections"
      case "$o" in *no-plt) [ $arch$name = aarch64clang ] || continue;; *full) [ $arch = x86_64 ] || continue;; *standard) [ $arch = aarch64 ] || continue;; *large) [ $arch$name = aarch64gcc ] && [ $c = -fno-pie ] || continue;; esac
      p=$out/$arch-$name-$(echo "$o" | tr -d ' ')-$ld-$kind; what="$arch $name $o $ld $kind"
      $cc $o -DTAIL $c -c test/rich.c -o "$p.o" 2>/dev/null && $cc $o -DTAIL $c -c test/rich_main.c -o "$p-main.o" 2>/dev/null ||
        { echo "does not compile: $what"; continue; }
      $cc $o $l -fuse-ld=$ld -Wl,-z,$z "$p-main.o" "$p.o" "$d/kernels.o" -o "$p" 2>"$p.log" || { echo "does not link: $what: $(tail -1 "$p.log")"; continue; }
      if [ $arch = aarch64 ]; then run="$qemu -L ${SYSROOT64:-/usr/aarch64-linux-gnu}"; else run=; fi
      if [ $arch = aarch64 ] || [ -n "$avx" ] && [ $name != musl ]; then
        $run "$p" 2>&1 </dev/null | tail -1 | grep -qx ok && ran=$((ran + 1)) || { echo "WRONG RESULT: $what"; bad=$((bad + 1)); }
      fi
      all=$((all + 1))
      text=$($image check "$p" sum_u64 "$d/sum_u64.bin" rich,tail "$p.o") || { echo "REFUSED: $what: $text"; bad=$((bad + 1)); }
    done; done
  done
  # test/rewrite.c without libc, linked and not run; the variables are in the program or in a shared library
  for o in -O0 -O2 -Os; do for ld in lld bfd; do for kind in -no-pie -pie -static-pie library; do
    [ $ld = lld ] && z=separate-loadable-segments || z=separate-code
    p=$out/$arch-$name$o-$ld$kind-rewrite; what="$arch $name $o $ld $kind rewrite.c"; l=$kind
    $cc $o -fPIC -ffreestanding -c test/rewrite.c -o "$p-user.o" 2>/dev/null
    $cc $o -fPIC -ffreestanding -DDEFS -c test/rewrite.c -o "$p-defs.o" 2>/dev/null; defs=$p-defs.o
    if [ $kind = library ]; then
      l=-pie; defs=$p-defs.so
      $cc -shared -nostdlib -fuse-ld=$ld -Wl,-soname,librewrite.so "$p-defs.o" -o "$defs" 2>"$p.log" || { echo "does not link: $what (the library): $(tail -1 "$p.log")"; continue; }
    fi
    $cc $l -nostdlib -fuse-ld=$ld -Wl,-z,$z "$p-user.o" "$defs" "$d/kernels.o" -o "$p" 2>"$p.log" || { echo "does not link: $what: $(tail -1 "$p.log")"; continue; }
    all=$((all + 1))
    text=$($image check "$p" sum_u64 "$d/sum_u64.bin" total "$p-user.o") || { echo "REFUSED: $what: $text"; bad=$((bad + 1)); }
  done; done; done
}
try x86_64 clang "${CC:-clang}"
try x86_64 gcc gcc
try x86_64 musl "${MUSL:-musl-gcc}"
try aarch64 clang "${CC64:-clang --target=aarch64-linux-gnu}"
try aarch64 gcc "${GCC64:-aarch64-linux-gnu-gcc}"
echo "$all programs, $ran run, $bad wrong"
[ $bad = 0 ]
