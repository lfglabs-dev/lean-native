# around.py <clean-build binary> <work directory of vote3.sh> <new work directory>: what is around the deciding process is hostile: PATH,
# LEAN_PATH, LEAN_SYSROOT, ELAN_HOME, the current directory; it panics, is killed, cannot write, and its input changes while it runs. Prints a line for
# each and fails if one is not as it has to be. Not covered: LD_PRELOAD and the like, which act before the first line of any program.
import os,pathlib,random,shutil,signal,subprocess,sys,threading,time
exe,V,W=(pathlib.Path(a).resolve() for a in sys.argv[1:]); W.mkdir(); F=V/'forged'
names=['stock.c','module.json','fallbacks.json','order','claimed']; n=0; failed=[]
clean={'PATH':'/usr/bin:/bin','LEAN_NUM_THREADS':'4','LEAN_ABORT_ON_PANIC':'1','HOME':str(W)}
def out(): 
    global n; n+=1; return W/f'out{n}'
def files(o): return [(o/f).read_bytes() if (o/f).is_file() else None for f in names]
def verdict(r): return 'OK' if r.returncode==0 and r.stdout.splitlines()[-1:]==['OK'] else (r.stdout.splitlines() or [''])[0][:70] if r.returncode==1 else f'rc={r.returncode}'
def go(olean,env={},cwd=W,o=None,pre=[],gone=()):
    o=o or out()
    r=subprocess.run([*pre,str(exe),str(olean),str(o)],env={k:v for k,v in (clean|env).items() if k not in gone},cwd=cwd,capture_output=True,text=True)
    return verdict(r),files(o)
def row(name,good,what):
    print(f'{name} | {"as it has to be" if good else "FAILED"} | {what}',flush=True)
    if not good: failed.append(name)
honest=F/'honest/Main.olean'; other=F/'honest_marks/Main.olean'
v,ref=go(honest); assert v=='OK' and None not in ref,v
v,ref2=go(other); assert v=='OK' and ref2!=ref,v

canary=W/'canary'; fake=W/'fake'; (fake/'bin').mkdir(parents=True)
for x in 'lean leanc elan lake git nm clang cc ld sha256sum readlink test sh bash getconf'.split():
    (fake/'bin'/x).write_text(f'#!/bin/bash\necho {x} >> {canary}\n'); (fake/'bin'/x).chmod(0o755)
for x in ['Init','Std','Lean','Init/Prelude','Init/Core','Main']:
    for d in [fake/'lib/lean',fake/'toolchains/leanprover--lean4---v4.37.1/lib/lean',fake]:
        (d/x).parent.mkdir(parents=True,exist_ok=True); (d/(x+'.olean')).write_bytes(b'no olean')
(fake/'lean-toolchain').write_text('evil/lean4:v0\n')
hostile={'PATH':str(fake/'bin'),'LEAN_PATH':str(fake/'lib/lean'),'LEAN_SYSROOT':str(fake),'ELAN_HOME':str(fake),'LEAN':str(fake/'bin/lean'),'LEAN_CC':str(fake/'bin/cc')}
def around(name,env,cwd=W):
    v,got=go(honest,env,cwd); ran=canary.read_text().split() if canary.exists() else []
    if ran: canary.unlink()
    row(name,v=='OK' and got==ref and not ran,f'{v}, output {"the same" if got==ref else "other"}, started from PATH: {" ".join(sorted(set(ran))) or "nothing"}')
for k in ['PATH','LEAN_PATH','LEAN_SYSROOT','ELAN_HOME']: around(k,{k:hostile[k]})
around('directory with lean-toolchain and Init.olean',{},fake)
around('all of them',hostile,fake)

v,got=go(honest,gone=['LEAN_ABORT_ON_PANIC']); row('LEAN_ABORT_ON_PANIC not set',v.startswith('REFUSED USAGE') and not any(got),v)
v,got=go(F/'panic_name/Main.olean'); row('panic',v=='rc=-6' and not any(got),f'{v}, files written: {sum(x is not None for x in got)}')
o=out(); o.mkdir(); (o/'claimed').symlink_to('/dev/full'); v,_=go(honest,o=o); row('last file cannot be written',v.startswith('REFUSED'),v)

random.seed(1); t=time.time(); go(honest); whole=time.time()-t; ends={}; bad=0
for s in [signal.SIGKILL,signal.SIGTERM]*40:
    o=out(); p=subprocess.Popen([str(exe),str(honest),str(o)],env=clean,cwd=W,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
    # half of them close to the end, where the files are written
    time.sleep(whole*(random.random() if random.random()<0.5 else 0.75+0.3*random.random())); p.send_signal(s); text=p.communicate()[0]
    said='OK' in text.splitlines(); k=sum(x is not None for x in files(o))
    ends[(said,k)]=ends.get((said,k),0)+1; bad+=(said and files(o)!=ref) or (p.returncode==0 and not said)
row('killed',not bad and any(not s for s,_ in ends),'; '.join(f'{"OK" if s else "no OK"} and {k} files: {c}' for (s,k),c in sorted(ends.items())))

x=W/'changing.olean'; a,b=honest.read_bytes(),other.read_bytes(); x.write_bytes(a); stop=False
def writer():
    with open(x,'r+b',buffering=0) as f:
        while not stop:
            for c in (a,b):
                for i in range(0,len(c),4096): f.seek(i); f.write(c[i:i+4096])
                f.truncate(len(c))
w=threading.Thread(target=writer); w.start(); seen={}
try:
    for _ in range(60):
        v,got=go(x); k='first' if got==ref else 'second' if got==ref2 else 'refused' if v.startswith('REFUSED') and not any(got) else f'OTHER: {v}'
        seen[k]=seen.get(k,0)+1
finally: stop=True; w.join()
row('input changes while it is read',not any(k.startswith('OTHER') for k in seen),', '.join(f'{k}: {c}' for k,c in sorted(seen.items())))
if strace:=shutil.which('strace'):
    log=W/'trace'; go(honest,pre=[strace,'-f','-qq','-e','trace=execve,open,openat','-o',str(log)]); lines=log.read_text().splitlines()
    ran={l.split('"')[1] for l in lines if 'execve("' in l}-{str(exe)}; reads=sum(f'"{honest}"' in l for l in lines)
    row('traced',ran=={'/usr/bin/sha256sum'} and reads==1,f'starts {" ".join(sorted(ran))}; opens the input {reads} times')
else: print('traced | NOT RUN | no strace')
print(f'{len(failed)} not as they have to be'); sys.exit(bool(failed))
