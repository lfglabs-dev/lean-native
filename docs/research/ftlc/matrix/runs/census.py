"""usage: python3 -I census.py A.ll ...     counts, in lowered text (before LLVM), places where proposals P1, P2, P6 could apply.
These are static upper bounds: a place that has the shape. They say nothing about how often the code runs."""
import re,sys,os
from collections import Counter
MAIN=lambda f: 'l_main_' in f or '_00main_' in f or f=='_lean_main'   # main itself and loops specialised in it
T=Counter(); per=[]
for path in sys.argv[1:]:
    s=open(path).read(); C=Counter(); fn={}
    for m in re.finditer(r'^define [^\n]*?@"?([^\s("]+)"?\(([^\n]*)\{\n(.*?)^\}',s,re.M|re.S):
        d={}
        for l in m[3].split('\n'):
            q=re.match(r'\s*(%\S+) = (.*)',l)
            if q: d[q[1]]=q[2]
        fn[m[1]]=(m[2],d,m[3])
    def src(d,v,seen):
        if v in seen: return set()
        seen.add(v); r=d.get(v)
        if r is None: return {'param' if v.startswith('%') else 'const'}
        if r.startswith('phi'):
            o=set()
            for x in re.findall(r'\[\s*([^,\s]+)\s*,',r): o|=src(d,x,seen)
            return o
        q=re.search(r'call [^@]*@"?([^\s("]+)',r)
        if q: return {'alloc'} if q[1] in('lean_native_rt_alloc_ctor','lean_native_rt_reuse_or_alloc_ctor') else {'call:'+q[1]}
        return {'other'}
    ret={}
    for f,(a,d,b) in fn.items():
        o=set()
        for x in re.findall(r'^\s*ret ptr (\S+)',b,re.M): o|=src(d,x,set())
        ret[f]=o
    for f,(a,d,b) in fn.items():
        for v,x in re.findall(r'@(lean_native_rt_ctor_get\w*)\(ptr (%[^,)\s]+)',b):
            o=src(d,x,set()); C['reads']+=1
            if o=={'alloc'}: C['read_of_own_alloc']+=1
            elif 'alloc' in o: C['read_of_joined_alloc']+=1
            elif len(o)==1 and (q:=next(iter(o))).startswith('call:') and q[5:] in fn:
                if ret[q[5:]]=={'alloc'}: C['read_of_result_always_fresh']+=1
                elif 'alloc' in ret[q[5:]]:
                    C['read_of_result_sometimes_fresh']+=1
                    if not MAIN(f): C['same_outside_main_']+=1
        C['allocs']+=len(re.findall(r'call [^@]*@lean_native_rt_(?:reuse_or_)?alloc_ctor',b))
        nat=re.findall(r'@lean_native_rt_nat_(sub|add|dec_lt|dec_eq|dec_le)\b',b)
        self_=('@'+f+'(' in b) or re.search(r'^\s*%\S+ = phi',b,re.M) is not None
        if self_ and ('sub' in nat or 'add' in nat) and ('dec_lt' in nat or 'dec_eq' in nat or 'dec_le' in nat):
            C['functions_with_nat_counter_shape']+=1
            if not MAIN(f): C['same_outside_main']+=1
        C['nat_mod_div']+=len(re.findall(r'@lean_native_rt_nat_(?:mod|div)\(',b)); C['word_rem_div']+=len(re.findall(r'= u(?:rem|div) ',b)); C['functions']+=1
    T+=C; per.append((os.path.basename(path)[:-3],C))
keys=['functions','allocs','reads','read_of_own_alloc','read_of_joined_alloc','read_of_result_always_fresh','read_of_result_sometimes_fresh','same_outside_main_','functions_with_nat_counter_shape','same_outside_main','nat_mod_div','word_rem_div']
print('program '+' '.join(keys))
for p,C in per: print(p,*[C[k] for k in keys])
print('TOTAL',*[T[k] for k in keys])
