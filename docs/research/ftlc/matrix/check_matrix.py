#!/usr/bin/env python3
"""Checks every cell of the matrix against the pinned sources and writes matrix.json and MATRIX.md.
usage: python3 -I check_matrix.py WORK   (WORK holds src/ftlc, src/lean-native, scratch/up/{llvm,gcc,go,wasmtime})
A "found" cell needs a line that matches its pattern. A "none" cell reruns its search: zero hits, or every hit is
listed and explained by the cell's note. Every further place (`refs` of the second review, `extra` of the lean-native
cells) needs its file, its line and its word within 3 lines. A "run" cell rests on a test program (fetched by
../programs.sh); it has no line and no search, so nothing is checked here. A match shows that the line is there; that
the line is the transformation was checked by reading. The script fails if one cell does not hold."""
import sys,re,os,json,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
W=sys.argv[1]
ROOT={'FTLC':W+'/src/ftlc/src/ir','LLVM':W+'/scratch/up/llvm/llvm/lib','GCC':W+'/scratch/up/gcc/gcc','Cranelift':W+'/scratch/up/wasmtime/cranelift','Go':W+'/scratch/up/go/src/cmd/compile/internal','lean-native':W+'/src/lean-native'}
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rows.py')).read())
bad=0;out=[]
def find(col,f,pat):
    if re.match(r'[0-9a-f]{8,40}:',f):   # a file of an open pull request, commit:path
        r=subprocess.run(['git','-C',ROOT[col],'show',f],capture_output=True,text=True)
        return next((n for n,l in enumerate(r.stdout.split('\n'),1) if re.search(pat,l)),None)
    p=os.path.join(ROOT[col],f)
    if not os.path.exists(p): return None
    for n,l in enumerate(open(p,errors='replace'),1):
        if re.search(pat,l): return n
def ref(col,f,line,word):   # None if the reference holds, else the reason
    p=os.path.join(ROOT[col],f)
    if not os.path.isfile(p): return 'NO-FILE'
    L=open(p,errors='replace').read().splitlines(); n=int(line)
    if not 1<=n<=len(L): return 'NO-LINE'
    if not any(word in l for l in L[max(0,n-4):n+3]): return 'NO-WORD'
def search(col,pat,sub):
    r=subprocess.run(['grep','-rEil','--exclude-dir=.lake','--exclude-dir=.git','--exclude=ChangeLog*',pat]+[os.path.join(ROOT[col],s) for s in sub],capture_output=True,text=True)
    if r.returncode>1: return ['ERROR '+r.stderr[:200]]
    return sorted(x[len(ROOT[col])+1:] for x in r.stdout.split())
# positive control: the folders of the usual searches must hold a pass that is known to be there
for col,pat,sub in [('FTLC','eliminate_tail_recursion',['.']),('LLVM','runOnAlloca',['Transforms']),('LLVM','computeKnownBits',['Analysis']),('LLVM','BuildUDIV',['CodeGen']),('GCC','perform_intra_sra',['.']),('Cranelift','struct EgraphPass',['codegen/src']),('Go','func prove\\(',['ssa','ssacompile']),('Go','func Umagic',['ssa']),('lean-native','def candidate',['LeanNative/Transform']),('lean-native','emitSafeDivRem',['LeanNative/Backend']),('lean-native','tryBuild',['LeanNative/Driver'])]:
    h=search(col,pat,sub)
    if not h or h[0].startswith('ERROR'): bad+=1; print('CONTROL',col,pat,h)
# negative control: wrong references must be refused, each for its own reason
for col,f,line,word,want in [('FTLC','no_such.cpp','1','x','NO-FILE'),('FTLC','narrow.cpp','99999','narrow','NO-LINE'),('FTLC','narrow.cpp','1','narrow_floats','NO-WORD')]:
    if ref(col,f,line,word)!=want: bad+=1; print('CONTROL-REF',f,line,word)
nref=0
for row in ROWS:
    rec={'id':row['id'],'family':row['family'],'filled_by':row.get('by','F1'),'cells':{}}
    for col in COLS:
        c=row[col]; o={'status':c[0]}
        if c[0]=='none':
            _,pat,sub,expl=c
            h=search(col,pat,sub)
            for x in sub:
                if not os.path.isdir(os.path.join(ROOT[col],x)): bad+=1; print('NO-FOLDER',col,x)
            o.update(search=pat,where=sub,hits=h,note=expl)
            if h and not expl: bad+=1; print('NONE-BUT-HITS',row['id'],col,pat,h[:6])
            if not h and expl.startswith('hits'): bad+=1; print('NOTE-WITHOUT-HITS',row['id'],col)
        elif c[0]=='run': o.update(test=c[1],note=c[3])   # seen in a run, place in the source not located
        else:
            _,f,pat,note=c
            n=find(col,f,pat)
            if n is None: bad+=1; print('NOT-FOUND',row['id'],col,f,pat)
            o.update(file=f,line=n,pattern=pat,note=note)
        if col=='lean-native': o['llvm_after_lowering']=row['after']
        rec['cells'][col]=o
    if 'merge' in row:
        rec['second_review']=row['merge']
    for col,f,line,word in row.get('refs',[])+row.get('extra',[]):
        nref+=1; e=ref(col,f,line,word)
        if e: bad+=1; print(e,row['id'],col,f,line,word)
        rec['cells'][col].setdefault('more_places',[]).append(dict(file=f,line=int(line),word=word))
    out.append(rec)
F2F=[r['second_review']['family'] for r in out if 'second_review' in r]; src=[r['family'] for r in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../loops/rows.json')))['rows']]
if sorted(F2F)!=sorted(src): bad+=1; print('FAMILIES',set(F2F)^set(src))
for k in ('id','family'):
    if len({r[k] for r in out})!=len(out): bad+=1; print('DUPLICATE',k)
print(len(out),'rows',len(out)*len(COLS),'cells',nref,'more places',bad,'failures')
def show(col,o):
    if o['status']=='none':
        s='none found' if col!='lean-native' else '**none**'
        s+=f" (`{o['search'].replace('|',chr(92)+'|')}`" + (f": {len(o['hits'])} files hit, {o['note'][5:]}" if o['hits'] else (': '+o['note'] if o['note'] else ''))+')'
    elif o['status']=='run': s=f"`{o['test']}`: {o['note']}"
    else:
        s={'default':'**default** ','unwired':'**not wired** ','branch':'**branch only** ','flag':'**behind a flag** ','partial':'part: ','yes':''}[o['status']]+f"`{o['file']}:{o['line']}`"+(' '+o['note'] if o['note'] else '')
    if 'more_places' in o:
        g={}
        for x in o['more_places']:
            if (x['file'],x['line'])!=(o.get('file'),o.get('line')): g.setdefault(x['file'],[]).append(str(x['line']))
        if g: s+='; more places: '+', '.join(f"`{f}:{','.join(n)}`" for f,n in g.items())
    if col=='lean-native': s+='. LLVM after us: '+o['llvm_after_lowering']
    return s
here=os.path.dirname(os.path.abspath(__file__))
json.dump({'schema':'ftlc-review.matrix.v1','revisions':REV,'roots':{k:v[len(W)+1:] for k,v in ROOT.items()},'rows':out},open(here+'/matrix.json','w'),indent=1)
with open(here+'/MATRIX.md','w') as f:
    f.write(HEAD)
    for r in out:
        f.write(f"\n### {r['id']} {r['family']}\n\n"+('' if r['filled_by']=='F1' else f"*{r['filled_by']}: {r['second_review']['decision']}.*\n\n")+'| | |\n|---|---|\n')
        for c in COLS: f.write(f"| {c} | {show(c,r['cells'][c])} |\n")
sys.exit(bad>0)
