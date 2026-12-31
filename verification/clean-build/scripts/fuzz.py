# fuzz.py <Main.olean> <honest stock.c> <work dir> <count> <seed>: random changes of the file; the clean process must end with 0 or 1
import sys,random,subprocess,os,struct,collections,shutil
src,honest,work,count,seed=sys.argv[1:]; count=int(count)
B='/var/lib/orb-node/work/b174628d-cbf0-47ff-95a5-83f3791cf4ca/lean-native/verification/clean-build/.lake/build/bin/clean-build'
r=random.Random(int(seed)); d=open(src,'rb').read(); h=open(honest,'rb').read()
env=dict(os.environ,LEAN_ABORT_ON_PANIC='1',LEAN_NUM_THREADS='2')
res=collections.Counter(); words=(len(d)-104)//8
base=struct.unpack_from('<Q',d,80)[0]
ptrs=[104+8*i for i in range(words) if base<=struct.unpack_from('<Q',d,104+8*i)[0]<base+len(d)]
for i in range(count):
    b=bytearray(d); kind=r.choice(['bit','word','pointer','pointer'])
    if kind=='bit': o=r.randrange(104,len(d)); b[o]^=1<<r.randrange(8)
    elif kind=='word': o=104+8*r.randrange(words); q=104+8*r.randrange(words); b[o:o+8]=d[q:q+8]
    else: o=r.choice(ptrs); lo=[p for p in ptrs if abs(p-o)<4000]; q=r.choice(lo); b[o:o+8]=d[q:q+8]
    if bytes(b)==d: res['no change']+=1; continue
    w=f'{work}/{i}'; os.makedirs(w,exist_ok=True); open(w+'/Main.olean','wb').write(b)
    try: p=subprocess.run([B,w+'/Main.olean',w+'/out'],capture_output=True,text=True,env=env,timeout=60); rc=p.returncode
    except subprocess.TimeoutExpired: rc='timeout'; p=None
    if rc==0:
        k='OK same C' if open(w+'/out/stock.c','rb').read()==h else 'OK other C'
    elif rc==1:
        k='REFUSED '+' '.join(next((l for l in p.stdout.splitlines() if l.startswith('REFUSED')),'REFUSED NO LINE').split()[1:3])[:14]
    else: k=f'BAD {rc}'
    res[kind+' '+k]+=1
    if k.startswith(('OK other','BAD')) or 'NO LINE' in k:
        print(i,kind,hex(o),k,(p.stderr[-200:] if p else '').replace('\n',' ') if k.startswith('BAD') else '',flush=True)
    else: shutil.rmtree(w)
for k,v in sorted(res.items()): print(v,k)
