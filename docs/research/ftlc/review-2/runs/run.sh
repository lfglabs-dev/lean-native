#!/bin/bash
# usage: run.sh FTLC CHECKED_FTLC   (both built from FTLC 2233c557); works in a temporary directory
# needs python3, gcc and (optional) clang-18
F=$1; C=$2; D=$(cd "$(dirname "$0")" && pwd); P=$(mktemp -d); T=$(mktemp -d)
bash "$D/../../programs.sh" review-2 "$P" || exit 1; cd "$T" || exit 1   # $P holds the C programs
ir(){ $F -O2 ${4:-} --emit-ir "$P/$1" > x.ir; python3 -I "$D/irsum.py" x.ir "$2" "$3" | sed 's/^/  /'; }
other(){ for cc in "gcc -O2" "clang-18 -O2"; do command -v ${cc%% *} >/dev/null || { echo "  $cc: not here"; continue; }; $cc -w -S "$P/$1" -o r.s; echo "  $cc, conditional jumps/calls/divisions:"; python3 -I "$D/asmsum.py" r.s "$2"; done; }
echo "R12 tail recursion"; ir tail.c sum,prod,bor,from5 'Call|CondBr'; other tail.c sum,prod,bor,from5
echo "R13 dead stores"; ir store.c one_block,two_blocks,loc64 'Store|Load'
echo "R14 constant loops, closed forms, unused loops"; ir loops.c c256,c257,linear,triangle,squares,geometric,xorsame,orsame,unused 'CondBr|Mul'; other loops.c linear,triangle,squares,geometric,xorsame,orsame,unused
ir more.c step1,step2,collatz 'CondBr'; other more.c step1,step2,collatz
echo "R15 values of R14 against gcc -O0"; $F -O2 $P/loopvals.c -o a; gcc -w -O0 $P/loopvals.c -o b; ./a > a.t; ./b > b.t; cmp a.t b.t && echo "  same ($(wc -l < a.t) lines)"
echo "R16 equality chains"; ir chain.c two,three,span64,span65,run3 'CondBr|Eq|Ult|Ule|And|Shr'
echo "R17 classifier to table"; ir chain.c cls 'CondBr|Load'; ir table.c inloop,straight,returns,few 'CondBr|Load|Select'; other table.c inloop,straight,returns,few; $F -O2 $P/table.c -o a; gcc -w -O0 $P/table.c -o b; ./a; x=$?; ./b; echo "  exit FTLC $x, gcc -O0 $?"
echo "R18 arithmetic, byte loads, struct results, never-returning calls, searched tables"; ir misc.c div7,div12s,le4,be4,bswap,mk2,mk3,use2,use3,afterdie,find7,find8 'Load|Store|Mul|Div|Bswap|Unreachable|CondBr'
echo "R19 redundant tests (calls of trap left)"; ir guard.c same,fresh,mask,conj 'Call|CondBr'; other guard.c same,fresh,mask,conj
echo "R20 inlining limit"; for n in 28 29 30 31; do python3 -I -c "
n=$n
print('typedef unsigned u;\nstatic u h(u x){ '+' '.join(f'x=(x^{2*k+3})*{2*k+7}u;' for k in range(n))+' return x; }\nint main(int c,char**v){ u a=h(c); volatile u z=a; return h(z+3); }')" > i$n.c; $F -O2 i$n.c -o x --facts=x.json; python3 -I -c "
import json
for f in json.load(open('x.json'))['functions']:
  if f['name']=='main': print('  steps $n: inlined',len(f['inlined']),'refused',[c['why'] for c in f['calls'] if c['callee']=='h'])"; done
echo "R21 hoisting, aliasing, constant argument, uninitialised read"; ir more.c hoistload,hoistdiv,cse,cse2,constarg,uninit 'Load|Div|MulHU|CondBr|Select'; echo "  with -fno-strict-aliasing"; ir more.c cse,cse2 'Load' -fno-strict-aliasing; other more.c hoistload,hoistdiv
echo "R22 profile"; $F -O2 --help 2>&1 | grep -i profile | head -3 | sed 's/^/  /'
sed 's/x\*3/x*7/' $P/prof.c > prof2.c; cp $P/prof.c prof1.c
$F -O2 -fprofile-generate=p.prof prof1.c -o x 2>&1 | sed 's/^/  /'; ./x; ls p.prof* 2>/dev/null | sed 's/^/  written: /'
for s in prof1 prof2; do echo "  use for $s.c"; FTLC_PGO_DEBUG=1 $F -O2 -fprofile-use=p.prof $s.c -o x 2>&1 | sed 's/^/    /' | cut -c1-200; done
echo "R23 checked build and exit values"; for s in tail store loops chain misc guard more table; do $C -O2 $P/$s.c -o a > e 2>&1; c=$?; gcc -w -O0 $P/$s.c -o b; timeout 5 ./a >a.t; x=$?; timeout 5 ./b >b.t; y=$?; echo "  $s: checked compiler exit $c; program FTLC $x, gcc -O0 $y, output $(cmp -s a.t b.t && echo same || echo DIFFERS)"; done
echo "R24 --diff-opt (same program at -O0 and -O3)"; for s in misc differ; do timeout 60 $F run --diff-opt $P/$s.c < /dev/null 2>&1 | sed 's/^/  /' | cut -c1-160; echo "  $s: exit ${PIPESTATUS[0]}"; done
rm -rf "$T" "$P"
