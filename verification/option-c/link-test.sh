#!/bin/bash
# The bytes that the reader returned (`code.bin`, after run.sh), linked and checked by `image`, which is Core Lean and knows no CPU model.
cd "$(dirname "$0")"; I=../machine-code/image/.lake/build/bin/image; E=../machine-code/x86-64/entry/test; W=$PWD/.lake/link; mkdir -p $W
$I object x86_64 $W/k.o filter_mod3=code.bin
for k in exec pie; do
  [ $k = pie ] && { c=-fPIE; l=-pie; } || { c=-fno-pie; l=-no-pie; }
  for f in caller main; do clang -O2 $c -c $E/$f.c -o $W/$f.o; done
  clang $l -fuse-ld=lld -Wl,-z,separate-loadable-segments $W/main.o $W/caller.o $W/k.o -o $W/$k && $W/$k
  $I check $W/$k filter_mod3 code.bin $W/caller.o
done
echo "one byte changed, then an object that does not call it; two refusals expected:"
python3 -I -c 'import sys
f=bytearray(open(sys.argv[1],"rb").read()); c=open(sys.argv[2],"rb").read(); assert f.count(c)==1; f[f.index(c)+100]^=1; open(sys.argv[3],"wb").write(f)' $W/pie code.bin $W/bad
$I check $W/bad filter_mod3 code.bin $W/caller.o; $I check $W/pie filter_mod3 code.bin $W/main.o
