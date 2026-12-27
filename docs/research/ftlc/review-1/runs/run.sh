#!/bin/bash
# usage: run.sh FTLC CHECKED_FTLC   (both built from FTLC 2233c557); writes to a temporary directory
F=$1; C=$2; D=$(cd "$(dirname "$0")" && pwd); P=$(mktemp -d); T=$(mktemp -d)
bash "$D/../../programs.sh" review-1 "$P" || exit 1; cd "$T" || exit 1   # $P holds the C programs
ir(){ $F -O2 --emit-ir "$P/$1" > x.ir; python3 -I "$D/irsum.py" x.ir "$2" "$3"; }
calls(){ python3 -I -c "
import json,sys
for f in json.load(open(sys.argv[1]))['functions']:
  if f['name']=='main': print('  not inlined:',[(c['at'],c['why']) for c in f['calls'] if c['callee']==sys.argv[2]]); print('  inlined:',[c['at'] for c in f['inlined'] if c['callee']==sys.argv[2]])" "$1" "$2"; }
echo "R1 two calls, one line / two lines"; for s in ol_one_line ol_two_lines; do $F -O2 $P/$s.c -o x --facts=x.json; echo " $s"; calls x.json h; done
echo "R2 the -Os refusal"; for o in O2 Os; do $F -$o $P/os.c -o x --facts=x.json; echo " -$o"; calls x.json g; done
echo "R3 linked file with and without --facts"; $F -O2 $P/dup.c -o a; $F -O2 $P/dup.c -o b --facts=x.json; cmp a b && echo "  identical"
echo "R4 FTLC_VERIFY_MEMO=1"; for o in O1 O2 O3 Os; do FTLC_VERIFY_MEMO=1 $F -$o $P/memo.c -o x > e 2>&1; echo "  -$o exit $?: $(grep -m1 internal e | cut -c1-200)"; done
echo "R5 checked build"; for s in memo rng r2; do for o in O2 Os; do $C -$o $P/$s.c -o x > e 2>&1; echo "  $s -$o exit $?"; done; done
echo "R6 redundant tests, calls of trap left (1 = test kept)"; ir r2.c lo_signed,lo_unsigned,lo_step3_signed,lo_step3_uns,rel_cast,rel_cast_s2,down_signed,const_s,const_u,const_ne,const_nest,half_shift,refine_only,refine_add 'Call @trap|Trap'
for cc in "gcc -O2" "gcc -O2 -fwrapv" "clang-18 -O2" "clang-18 -O2 -fwrapv"; do command -v ${cc%% *} >/dev/null || { echo "  $cc: not here"; continue; }; $cc -S $P/r2.c -o r.s 2>/dev/null; echo "  $cc keeps: $(awk '/^[a-z_0-9]+:/{n=$1} /(callq?|jmp|j[a-z]+)[ \t].*trap/{k[n]=1} END{for(i in k)printf "%s ",i}' r.s)"; done
echo "R7 scalar replacement"; ir sroa.c split,cold_escape,big264,ok256 'Alloca|Load|Store'
echo "R8 block limit: global accumulator, loop of N tests"; for n in 60 64; do $F -O2 --emit-ir $P/blk$n.c > x.ir; python3 -I -c "
import re
t=[x for x in re.split(r'\n(?=func )',open('x.ir').read()) if x.startswith('func f(')][0]
b=re.split(r'\n(?=b\d+:)',t)[1:]
print('  $n tests,',len(b),'blocks; accumulator store is in the', ['loop' if 'CondBr' in x else 'exit block' for x in b if 'Store.i64' in x])"; done
echo "R9 endless loop"; $F -O2 $P/endless.c -o x; timeout 3 ./x; echo "  x=0: exit $? (124 = still running)"; ./x a a; echo "  x=64: $?"
echo "R10 2^32 trips"; $F -O2 $P/wrap.c -o x; echo "  $(timeout 20 ./x) (expected 12884901888 40 12)"
echo "R11 shared body, lowered target"; $F -O2 -march=haswell -S $P/vfma.c -o x.s; FTLC_VERIFY_MEMO=1 $F -O2 -march=haswell $P/mac.c -o x; echo "  mac verify exit $?"; for s in cpy cpy1; do $F -O2 -march=haswell $P/$s.c -o x; echo "  $s ymm lines: $(objdump -D -b binary -m i386:x86-64 x | grep -c ymm)"; done
