# without.py <copy of this directory> <new work directory> [regular expression: only the rows whose label it finds]: takes one check out at a time, in the copy, and runs the step 1 files. A test
# that still passes without its check tests nothing. Then the same with the forged files of `forge.sh`, with `vote3.sh` and with `around.py`. Also changes a digest, and puts a symbolic link into a copy of the library.
import pathlib,re,shutil,subprocess,sys
D,W=map(pathlib.Path,sys.argv[1:3]); only=re.compile(sys.argv[3] if len(sys.argv)>3 else '')
W.mkdir(); W=W.resolve(); D=D.resolve()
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
def vote3(work):
    r=subprocess.run([str(D/'scripts/vote3.sh'),str(exe),work],capture_output=True,encoding='utf-8',errors='replace')
    diff=[l for l in r.stdout.splitlines() if l[:2] in('< ','> ')]; assert 'unknown_extension | accepted' in r.stdout,r.stderr
    new={l[2:].split(' | ')[0]:l[2:] for l in diff if l[0]=='>'}; lost={l[2:].split(' | ')[0] for l in diff if l[0]=='<'}-set(new)
    through=[k for k,l in new.items() if ' | accepted' in l]; reason=[k for k in new if k not in through]
    return [['honest','as expected' if 'honest' not in new else 'refused','','']],through+[k+' (no line)' for k in sorted(lost)]+(['; refused for another reason:']+reason if reason else [])
def around(work):
    subprocess.run([str(D/'scripts/vote3.sh'),str(exe),work+'v'],capture_output=True)
    r=subprocess.run([sys.executable,'-I',str(D/'scripts/around.py'),str(exe),work+'v',work],capture_output=True,text=True)
    if 'not as they have to be' not in r.stdout: return [['honest','refused','',(r.stderr.splitlines() or [''])[-1]]],['(did not start)']
    return [['honest','accepted','','']],[l.split(' | ')[0]+',' for l in r.stdout.splitlines() if '| FAILED |' in l]
def decoder(work):
    r=subprocess.run([str(D/'scripts/decode_toolchain.sh')],capture_output=True,text=True)
    return [['toolchain','as Lean reads it' if r.returncode==0 else 'read in another way','','']],[] if r.returncode==0 else [(r.stdout.splitlines() or ['no output'])[-1]]
def run(label,edits,tests=step1):
    if not only.search(label): return
    run.n+=1
    keep={f:(C/f).read_text() for f,_,_ in edits}
    for e in edits: edit(*e)
    try:
        b=subprocess.run(['lake','-d',str(D),'build','clean-build','ordinary-dump','forge','check-decode'],capture_output=True,text=True)
        assert b.returncode==0,b.stdout[-3000:]
        rows,bad=tests(str(W/str(run.n)))
        print(f'{label} | honest: {rows[0][1]}{"" if rows[0][1] in ("accepted","as expected","as Lean reads it") else " "+rows[0][3][:90]} | tests that fail: {" ".join(bad) or "none"}',flush=True)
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
run('one entry for each name: not looked at',[('Clean.lean','if seen.contains n then stop','if false && seen.contains n then stop')])
run('one block for each extension: not looked at',[('Claims.lean','if blocks.contains ext then throw','if false && blocks.contains ext then throw')])
run('start-up marks not refused',[('Clean.lean','externAttr.ext.name, regularInitAttr.ext.name,','externAttr.ext.name,')])
run('a digest of the toolchain is another',[other])
run('the same, digests not compared',[other,no(digest)])
run('a file of the toolchain is a link',[moved])
run('the same, links not looked at',[moved,no(link)])
run('forged files, as it is',[],forged)
run('forged files, implemented_by set as the file says',[('Clean.lean','stop "ATTR" m!"{n}: implemented_by {g}{if info matches .opaqueInfo _ then ", and it is opaque" else ""}"','setEnv (← ofEx (Compiler.setImplementedBy (← getEnv) n g))')],forged)
run('forged files, start-up marks not refused',[('Clean.lean','externAttr.ext.name, regularInitAttr.ext.name, builtinInitAttr.ext.name,','externAttr.ext.name,')],forged)

rec=('Clean.lean','if (Compiler.isUnsafeRecName? m).isSome then stop','if false && (Compiler.isUnsafeRecName? m).isSome then stop')
skip=('Clean.lean','if (← get).equations.any (·.1 == n) then return','if (← get).done.contains u || !c.compiled.contains n then return')
left=('Clean.lean','unless (← get).equations.any (·.1 == f) do stop "REC"','unless true || (← get).equations.any (·.1 == f) do stop "REC"')
run('vote 3, as it is',[],vote3)
run('vote 3, `_unsafe_rec` allowed in a group',[rec],vote3)
run('vote 3, `_unsafe_rec` passed over as before',[skip,left],vote3)
run('vote 3, both',[rec,skip,left],vote3)
opaque='if i matches .opaqueInfo _ then stop "REC" m!"{f} is opaque, and its code is {d.name}"'
run('vote 3, `_unsafe_rec` of an opaque constant taken as in the prototype',[('Clean.lean',opaque,'if i matches .opaqueInfo _ then modify (fun s => { s with equations := s.equations.push (f, [], mkConst ``True) }); continue'),('Clean.lean','for (f, levels, value) in (← get).equations do equationHolds','for (f, levels, value) in (← get).equations do unless value.isConstOf ``True do equationHolds')],vote3)
run('vote 3, export names used',[('Clean.lean','  if let some prio := c.instances.find? n then','  if let some (_, e) := c.claims.exports.find? (·.1 == n) then setEnv (← ofEx (exportAttr.setParam (← getEnv) n e))\n  if let some prio := c.instances.find? n then')],vote3)
run('vote 3, an `_unsafe_rec` that is not partial',[('Clean.lean','unless d.safety == .partial do','unless true || d.safety == .partial do')],vote3)
run('vote 3, inline marks set without asking',[('Clean.lean','unless ← mayInline n kind do','unless true || (← mayInline n kind) do')],vote3)
run('vote 3, `specialize` set without asking',[('Clean.lean','unless ps.all (· < arity)','unless true || ps.all (· < arity)')],vote3)
run('vote 3, start-up marks not refused',[('Clean.lean','externAttr.ext.name, regularInitAttr.ext.name, builtinInitAttr.ext.name,','externAttr.ext.name,')],vote3)
run('vote 3, unknown extensions not told',[('Main.lean','for (n, k) in claims.others do','for (n, k) in claims.others.filter (fun (n, _) => known.any (·.name == n)) do')],vote3)
gate='../../../LeanNative/Driver/ReplaceGate.lean'
run('around, as it is',[],around)
run('around, sha256sum from PATH',[(gate,'cmd := "/usr/bin/sha256sum", args := #["--"] ++ part, inheritEnv := false','cmd := "sha256sum", args := #["--"] ++ part')],around)
run('around, the toolchain that the environment names',[('Base.lean','let lib ← guardIO "BASE" (IO.FS.realPath ((sysroot% : System.FilePath) / "lib" / "lean"))','let lib ← guardIO "BASE" (do IO.FS.realPath (((← IO.getEnv "LEAN_SYSROOT").map System.FilePath.mk |>.getD sysroot%) / "lib" / "lean"))')],around)
run('around, the ingest looks for the toolchain itself',[('Main.lean','LeanNative.IR.toolchainLibCache.set (some lib)','pure ()')],around)
run('around, search path of the environment',[('Main.lean','searchPathRef.set [lib]','initSearchPath (sysroot% : System.FilePath)')],around)
run('around, paths of the modules not given to Lean, search path of the environment',[('Main.lean','searchPathRef.set [lib]','initSearchPath (sysroot% : System.FilePath)'),('Base.lean',' (arts := arts)','')],around)
run('around, a panic goes on',[(gate,'unless (← IO.getEnv "LEAN_ABORT_ON_PANIC") == some "1" do','unless true do')],around)
run('around, files written without asking for the error',[('Main.lean','h.putStr text; h.flush','h.putStr text')],around)
run('around, OK said first',[('Main.lean','  match ← LeanNative.Replace.Gate.answer','  IO.println "OK"; (← IO.getStdout).flush\n  match ← LeanNative.Replace.Gate.answer')],around)
run('around, input read twice',[('Main.lean','  if d.isModule then','  let (_, d, _) ← match Decode.module (← IO.FS.readBinFile olean) with\n    | .ok r => pure r\n    | .error e => refuse "TABLE" e\n  if d.isModule then')],around)
(lib/'Init/Core.olean').unlink(); (lib/'Init/Core.olean').write_bytes((real/'Init/Core.olean').read_bytes()+b'\0')
run('one more byte in a file of the toolchain',[moved])
run('the same, digests not compared',[moved,no(digest)])
tool=W/'sum'; q='?'*64; tool.write_text(f"#!/bin/bash\n/usr/bin/sha256sum \"$@\" | /usr/bin/sed -E 's/^.{{64}}(.*Init.Core.olean)$/{q}\\1/'\n"); tool.chmod(0o755)
ask=(gate,'cmd := "/usr/bin/sha256sum"',f'cmd := "{tool}"')
run('digest `?` in the list',[('Base.lean','=> s!"{d} {rel}"','=> s!"{if rel == "Init/Data/Nat/Basic.olean" then "?" else d} {rel}"')])
run('the digest of one file is `?`, when the list is made and when it is compared',[ask])
run('the same, the form of a digest not looked at',[ask,(gate,'unless ds.size == part.size && ds.all isDigest do','unless ds.size == part.size do')])
run('decoder, as it is',[],decoder)
run('decoder, one kind of binder read as another',[('Decode.lean','| 2 => return .strictImplicit','| 2 => return .implicit')],decoder)
run('decoder, another layout of a definition',[('Decode.lean','let safety ← match ← byte v 4 with','let safety ← match ← byte v 4 1 with')],decoder)
