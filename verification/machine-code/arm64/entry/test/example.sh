#!/bin/sh
# Makes Entry/Example.lean again: test/example.sh [DIR [OUT [other | boxed | objects]]]. With `boxed`, OUT is Entry/BoxedExample.lean;
# with `objects`, Entry/ObjectExample.lean. Needs clang and ld.lld (those of the Lean toolchain will do).
set -eu
cd "$(dirname "$0")/.."
tmp=${1:-$(mktemp -d)}
out=${2:-Entry/Example.lean}
image=${IMAGE:-../../image/.lake/build/bin/image}
lake env lean --run test/Bytes.lean "$tmp/filter.bin" ${3:-}
"$image" object aarch64 "$tmp/k.o" filter_mod3="$tmp/filter.bin"
clang --target=aarch64-linux-gnu -Os -ffreestanding -fno-stack-protector -fno-ident -fno-asynchronous-unwind-tables \
  -fomit-frame-pointer -fno-pie -c test/caller.c -o "$tmp/c.o"
clang --target=aarch64-linux-gnu -nostdlib -static -fuse-ld=lld -Wl,-T,test/small.ld -Wl,-z,max-page-size=65536 \
  -Wl,--build-id=none "$tmp/c.o" "$tmp/k.o" -o "$tmp/p"
python3 test/example.py "$tmp/p" "$tmp/c.o" "$tmp/filter.bin" ${3:-} > "$out"
