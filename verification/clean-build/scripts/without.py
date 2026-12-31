# without.py <copy of this directory> <new work directory>: takes one check out at a time, in the copy, and runs the step 1 files. A test
# that still passes without its check tests nothing. For the last ones the forged files of `forge.sh` run instead. Also changes a digest, and puts a symbolic link into a copy of the library.
import pathlib,shutil,subprocess,sys
D,W=map(pathlib.Path,sys.argv[1:]); W.mkdir(); W=W.resolve(); D=D.resolve()
C=D/'CleanBuild'; exe=D/'.lake/build/bin/clean-build'
def edit(f,a,b):
    s=(C/f).read_text(); assert s.count(a)==1,(f,a,s.count(a)); (C/f).write_text(s.replace(a,b))
def step1(work):
    r=subprocess.run([str(D/'scripts/step1.sh'),str(exe),work],capture_output=True,encoding='utf-8',errors='replace')
    rows=[l.split(' | ') for l in r.stdout.splitlines()]; assert len(rows)==14,r.stderr
    return rows,[x[0] for x in rows if x[0]!='honest' and (x[1]=='accepted' or x[2]!='no foreign code')]
def forged(work):
    r=subprocess.run(['bash',str(D/'scripts/forge.sh'),work],capture_output=True,encoding='utf-8',errors='replace')
    rows=[l.split(' | ') for l in r.stdout.splitlines() if ' | OK | ' in l or ' | rc=' in l]; assert len(rows)==60,(len(rows),r.stdout[-1000:],r.stderr)
    ok=[x[0] for x in rows if x[1]=='OK']; run.before=run.before or ok
    return [['honest','accepted' if 'honest' in ok else 'refused','','']],[x for x in ok if x not in run.before]
def run(label,edits,tests=step1):
    run.n+=1
    keep={f:(C/f).read_text() for f,_,_ in edits}
    for e in edits: edit(*e)
    try:
        b=subprocess.run(['lake','-d',str(D),'build','clean-build','ordinary-dump','forge'],capture_output=True,text=True)
        assert b.returncode==0,b.stdout[-3000:]
        rows,bad=tests(str(W/str(run.n)))
        print(f'{label} | honest: {rows[0][1]}{"" if rows[0][1]=="accepted" else " "+rows[0][3][:90]} | tests that fail: {" ".join(bad) or "none"}',flush=True)
    finally:
        for f,s in keep.items(): (C/f).write_text(s)
run.n=0; run.before=[]
member='''    unless arts.contains i.module do refuse "TABLE" s!"imports {i.module}, which is no module of `Init` or `Std`"'''
digest='''    unless got == want do refuse "BASE"'''
link='''    unless (← guardIO "BASE" (IO.FS.realPath (lib / rel))) == lib / rel do refuse "BASE"'''
other=('Base.lean','=> s!"{d} {rel}"','=> s!"{if rel == "Init/Data/Nat/Basic.olean" then "0".pushn \'0\' 63 else d} {rel}"')
lib=W/'lib'; real=pathlib.Path(subprocess.run(['lean','--print-prefix'],capture_output=True,text=True).stdout.strip())/'lib/lean'
lib.mkdir()
for x in ['Init','Std']:
    shutil.copytree(real/x,lib/x)
    for s in ['.olean','.olean.server','.olean.private','.ir.sig','.ir']: shutil.copy(real/(x+s),lib/(x+s))
(lib/'Init/Core.olean').unlink(); (lib/'Init/Core.olean').symlink_to(real/'Init/Core.olean')
moved=('Base.lean','''guardIO "BASE" (IO.FS.realPath ((sysroot% : System.FilePath) / "lib" / "lean"))''',f'guardIO "BASE" (IO.FS.realPath "{lib}")')
no=lambda a:("Base.lean",a,a.replace("unless ","unless true || ",1))
run('as it is',[])
run('no list of modules',[no(member)])
run('no refusal of opaque constants: _unsafe_rec',[('Clean.lean','if i matches .opaqueInfo _ then stop "REC"','if false && i matches .opaqueInfo _ then stop "REC"')])
run('the same, and no equation asked of an opaque, as in the prototype',[('Clean.lean','if i matches .opaqueInfo _ then stop "REC" m!"{f} is opaque, and its code is {d.name}"','if i matches .opaqueInfo _ then continue')])
run('one entry for each name: not looked at',[('Claims.lean','if seen.contains n then throw','if false && seen.contains n then throw')])
run('one block for each extension: not looked at',[('Claims.lean','if blocks.contains ext then throw','if false && blocks.contains ext then throw')])
run('start-up marks not refused',[('Claims.lean','externAttr.ext.name, regularInitAttr.ext.name,','externAttr.ext.name,')])
run('a digest of the toolchain is another',[other])
run('the same, digests not compared',[other,no(digest)])
run('a file of the toolchain is a link',[moved])
run('the same, links not looked at',[moved,no(link)])
run('forged files, as it is',[],forged)
run('forged files, implemented_by set as the file says',[('Clean.lean','stop "ATTR" m!"{n}: implemented_by {g}{if info matches .opaqueInfo _ then ", and it is opaque" else ""}"','setEnv (← ofEx (Compiler.setImplementedBy (← getEnv) n g))')],forged)
run('forged files, start-up marks not refused',[('Claims.lean','externAttr.ext.name, regularInitAttr.ext.name, builtinInitAttr.ext.name,','externAttr.ext.name,')],forged)
