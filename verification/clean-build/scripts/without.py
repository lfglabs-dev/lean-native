# without.py <copy of this directory> <new work directory> [regular expression: only the rows whose label it finds]: takes one check out at a time, in the copy, and runs the step 1 files. A test
# that still passes without its check tests nothing. Then the same with the forged files of `forge.sh`, with `forged.sh vote3`, `forged.sh gaps`, `forged.sh claims`, `forged.sh effects` and `forged.sh apart`, with `claimed.sh`,
# with `units.lean`, with the comparison of the decoder and with `around.py`. Fails if a row marked as `needed` has no test that fails, or if a row could not be measured. Also changes a digest, and puts a symbolic link into a copy of the library.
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
def listed(command,work,size):
    r=subprocess.run(command,capture_output=True,encoding='utf-8',errors='replace')
    assert f', {size} expected, ' in r.stdout,(r.stdout[-1000:],r.stderr[-1000:])
    other={m[1]:m[2] for m in re.finditer(r'^NOT AS EXPECTED: (.*)\n  expected: .*\n  now:      (.*)$',r.stdout,re.M)}
    through=[k for k,l in other.items() if re.search(r'\baccepted\b',l)]; reason=[k for k in other if k not in through]
    honest=[k for k in other if k.startswith('honest')]
    return [['honest','as expected' if not honest else 'refused','','']],through+(['; refused, and it should not be, or for another reason:']+reason if reason else [])
def vote3(work): return listed([str(D/'scripts/forged.sh'),'vote3',str(exe),work],work,33)
def gaps(work): return listed([str(D/'scripts/forged.sh'),'gaps',str(exe),work],work,60)
def claims(work): return listed([str(D/'scripts/forged.sh'),'claims',str(exe),work],work,39)
def effects(work): return listed([str(D/'scripts/forged.sh'),'effects',str(exe),work],work,70)
def apart(work): return listed([str(D/'scripts/forged.sh'),'apart',str(exe),work],work,14)
def claimed(work): return listed(['bash','-c','"$0"/scripts/claimed.sh "$2" "$1" "$0"/programs/claimed/*.lean > "$1".rows; python3 -I "$0"/scripts/expect.py "$1".rows "$0"/programs/claimed/expected.txt',str(D),work,str(exe)],work,22)
def recursion(work): return listed(['bash','-c','\"$0\"/scripts/programs.sh \"$1\" \"$0\"/programs/recursion/*.lean > \"$1\".rows; python3 -I \"$0\"/scripts/expect.py \"$1\".rows \"$0\"/programs/recursion/expected.txt',str(D),work],work,38)
def reasons(work): return listed(['bash','-c','bash "$0"/scripts/forge.sh "$1" > "$1".rows; python3 -I "$0"/scripts/expect.py "$1".rows "$0"/attacks/victim.expected.txt',str(D),work],work,60)
def source(work):
    one=work+'.expected'; pathlib.Path(one).write_text(''.join(l for l in open(D/'attacks/expected.txt') if l.startswith('src_macro_attr ')))
    return listed(['bash','-c','"$0"/scripts/programs.sh "$1" "$0"/attacks/src_macro_attr.lean > "$1".rows; python3 -I "$0"/scripts/expect.py "$1".rows "$2"',str(D),work,one],work,1)
def units(work):
    r=subprocess.run(['lake','env','lean','scripts/units.lean'],cwd=D,capture_output=True,text=True)
    bad=[f'units.lean:{n}' for n in re.findall(r'units.lean:(\d+):\d+: error',r.stdout)]
    assert bool(bad)==(r.returncode!=0),r.stdout+r.stderr
    return [['units','accepted','','']],bad
def around(work):
    subprocess.run([str(D/'scripts/forged.sh'),'vote3',str(exe),work+'v'],capture_output=True)
    r=subprocess.run([sys.executable,'-I',str(D/'scripts/around.py'),str(exe),work+'v',work],capture_output=True,text=True)
    if 'not as they have to be' not in r.stdout: return [['honest','refused','',(r.stderr.splitlines() or [''])[-1]]],['(did not start)']
    return [['honest','accepted','','']],[l.split(' | ')[0]+',' for l in r.stdout.splitlines() if '| FAILED |' in l]
def decoder(work):
    r=subprocess.run([str(D/'scripts/decode_toolchain.sh')],capture_output=True,text=True)
    return [['toolchain','as Lean reads it' if r.returncode==0 else 'read in another way','','']],[] if r.returncode==0 else [(r.stdout.splitlines() or ['no output'])[-1]]
def run(label,edits,tests=step1,needed=False):
    if not only.search(label): return
    run.n+=1
    keep={f:(C/f).read_text() for f,_,_ in edits}
    try:
        for e in edits: edit(*e)
        b=subprocess.run(['lake','-d',str(D),'build','clean-build','ordinary-dump','forge','check-decode'],capture_output=True,text=True)
        assert b.returncode==0,b.stdout[-3000:]
        rows,bad=tests(str(W/str(run.n)))
        print(f'{label} | honest: {rows[0][1]}{"" if rows[0][1] in ("accepted","as expected","as Lean reads it") else " "+rows[0][3][:90]} | tests that fail: {" ".join(bad) or "none"}',flush=True)
        if needed and not bad: run.untested.append(label)
    except AssertionError as e: print(f'{label} | NOT MEASURED: {str(e)[-1500:]!r}',flush=True); run.untested.append(label)
    finally:
        for f,s in keep.items(): (C/f).write_text(s)
run.n=0; run.before=[]; run.untested=[]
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
def starts(*names): return ('Clean.lean','def withoutEffect : List Name := [','def withoutEffect : List Name := ['+' '.join(f'"{n}",' for n in names))
later=['Lean.regularInitAttr','Lean.builtinInitAttr']
run('as it is',[])
run('no list of modules',[no(member)])
run('no refusal of opaque constants: _unsafe_rec',[('Clean.lean','if i matches .opaqueInfo _ then stop "REC"','if false && i matches .opaqueInfo _ then stop "REC"')])
run('the same, and no equation asked of an opaque, as in the prototype',[('Clean.lean','if i matches .opaqueInfo _ then stop "REC" m!"{f} is opaque, and its code is {d.name}"','if i matches .opaqueInfo _ then continue')])
run('one entry for each name: not looked at',[('Clean.lean','if seen.contains n then stop','if false && seen.contains n then stop')])
run('one block for each extension: not looked at',[('Claims.lean','if blocks.contains ext then throw','if false && blocks.contains ext then throw')])
run('start-up marks not refused',[starts(*later)])
run('a digest of the toolchain is another',[other])
run('the same, digests not compared',[other,no(digest)])
run('a file of the toolchain is a link',[moved])
run('the same, links not looked at',[moved,no(link)])
run('forged files, as it is',[],forged)
run('forged files, implemented_by set as the file says',[('Clean.lean','stop "ATTR" m!"{n}: implemented_by {g}{if info matches .opaqueInfo _ then ", and it is opaque" else ""}"','setEnv (← ofEx (Compiler.setImplementedBy (← getEnv) n g))')],forged)
run('forged files, start-up marks not refused',[starts(*later)],forged)

skip=('Clean.lean','if (← get).equations.any (·.1 == n) then return','if (← get).done.contains u || !c.compiled.contains n then return')
left=('Clean.lean','unless (← get).equations.any (·.1 == f) do stop "REC"','unless true || (← get).equations.any (·.1 == f) do stop "REC"')
run('vote 3, as it is',[],vote3)
run('vote 3, `_unsafe_rec` passed over as before',[skip,left],vote3)
opaque='if i matches .opaqueInfo _ then stop "REC" m!"{f} is opaque, and its code is {d.name}"'
run('vote 3, `_unsafe_rec` of an opaque constant taken as in the prototype',[('Clean.lean',opaque,'if i matches .opaqueInfo _ then modify (fun s => { s with equations := s.equations.push (f, [], mkConst ``True) }); continue'),('Clean.lean','for (f, levels, value) in (← get).equations do equationHolds','for (f, levels, value) in (← get).equations do unless value.isConstOf ``True do equationHolds')],vote3)
run('vote 3, an `_unsafe_rec` that is not partial',[('Clean.lean','unless d.safety == .partial do','unless true || d.safety == .partial do')],vote3)
run('vote 3, inline marks set without asking',[('Clean.lean','unless ← mayInline n kind do','unless true || (← mayInline n kind) do')],vote3)
run('vote 3, `specialize` set without asking',[('Clean.lean','unless ps.all (· < arity)','unless true || ps.all (· < arity)')],vote3)
run('vote 3, start-up marks not refused',[starts(*later)],vote3)
def need(label,edit,tests): run(label,[edit] if isinstance(edit,tuple) else edit,tests,True)
CL='Clean.lean'
lists=(CL,'unless madeAgain.contains n || withoutEffect.contains n do stop','unless true || madeAgain.contains n || withoutEffect.contains n do stop')
need('vote 3, extensions on no list accepted',lists,vote3)

run('gaps, as it is',[],gaps)
need('gap 1, constants of the file that nothing makes: not asked',(CL,'for (n, _) in c.consts do agree n','for (n, _) in c.consts do if (← get).done.contains n then agree n'),gaps)
need('gap 1, constants that only Lean makes: not asked',(CL,'for (n, _) in env.toKernelEnv.constants.map₂.toList do agree n','pure ()'),gaps)
need('gap 2, a type owns every constant so far',(CL,'record v.name (types.flatMap withCode)','record v.name <| (c.consts.toList.map (·.1)).filter (← getEnv).contains'),gaps)
need('gap 2, any other name allowed for new code',(CL,'unless ofOwn own n do stop','unless true || ofOwn own n do stop'),source)
need('gap 2, an ending without its number',(CL,'if numbered then s.startsWith e && isNumber (s.drop e.length).copy else','if numbered then s.startsWith e else'),units)
need('gap 2, `spec_` without looking for whom',(CL,'isNumber (s.drop 5).copy && (behind p.components).any (ofOwn own)','isNumber (s.drop 5).copy'),units)
need('gap 3, what differs is only noted',(CL,'unless unsafe sameButNames c mine do stop','unless true || unsafe sameButNames c mine do stop'),gaps)
need('gap 3, compared with `==` as before',(CL,'unless unsafe sameButNames c mine do stop','let as (e : Expr) := e.instantiateLevelParams c.levelParams (mine.levelParams.map mkLevelParam)\n  unless as c.type == mine.type && c.value?.map as == mine.value? do stop'),gaps)
for what,a,b in [
    ('marks of binders','      unless i == j do return false\n      todo := (todo.push (t, s)).push (a, b)','      todo := (todo.push (t, s)).push (a, b)'),
    ('the kind of a `let`','      unless i == j do return false\n      todo := ((todo','      todo := ((todo'),
    ('bound variables','| .bvar i, .bvar j => unless i == j do return false','| .bvar _, .bvar _ => pure ()'),
    ('levels','let level (u v : Level) : Bool := u == v.instantiateParams qs us','let level (_ _ : Level) : Bool := true'),
    ('names of constants','unless n == m && us.length == vs.length &&','unless us.length == vs.length &&'),
    ('literals','| .lit l, .lit k => unless l == k do return false','| .lit _, .lit _ => pure ()'),
    ('remarks','unless sameData d e do return false','unless true || sameData d e do return false'),
    ('projections','unless n == m && i == j do return false','unless n == m do return false'),
    ('type of a projection','unless n == m && i == j do return false','unless i == j do return false'),
    ('all that is no term','rest a == rest b && ps.length','ps.length'),
    ('how many level parameters','ps.length == qs.length && ps.eraseDups','ps.eraseDups'),
    ('level parameters that occur twice','ps.eraseDups.length == ps.length && ',''),
    ('rules of a recursor','| .recInfo r => r.rules.map (·.rhs)\n    | _ => []','| _ => []')]:
    need(f'gap 3, not compared: {what}',(CL,a,b),units)
DE='Decode.lean'
need('gap 3, a remark that occurs twice: the last counts',(DE,'if out.contains k then throw','if false && out.contains k then throw'),gaps)
need('gap 3, a remark of a kind that is not read: left out',(DE,'      | _ => throw s!"the remark {k} has a value of a kind that is not read"','      | _ => continue'),gaps)
need('gap 3, a remark with syntax: left out',(DE,'| 5 => pure (.ofSyntax .missing)','| 5 => continue'),gaps)
need('gap 4, extensions on no list accepted',lists,gaps)
need('gap 5, a csimp entry without a theorem of the file: passed over',(CL,'let some (.thmInfo i) := c.consts[t]? | stop "ATTR" m!"csimp {t}, which is no theorem of the file"','let some (.thmInfo i) := c.consts[t]? | continue'),gaps)
need('gap 5, a statement of another shape: passed over',(CL,'let some (_, .const f\' _, .const g\' _) := i.type.eq? | stop "ATTR" m!"csimp {t}: its statement is not that a constant equals a constant"','let some (_, .const f\' _, .const g\' _) := i.type.eq? | continue'),gaps)
need('gap 5, names of the entry not compared with the theorem',(CL,"unless f == f' && g == g' do stop","unless true || f == f' && g == g' do stop"),gaps)
need('gap 5, axioms of the theorem not looked at',(CL,'unless (← collectAxioms n).all allowedAxioms.contains do stop','unless true || (← collectAxioms n).all allowedAxioms.contains do stop'),gaps)
run('claims, as it is',[],claims)
need('claims, names that only the compiler of the toolchain knows',('Main.lean','if (base.getModuleIdxFor? c.name).isSome then','if (base.find? c.name).isSome then'),claims)
need('claims, code under a name of the toolchain',(CL,'if (c.base.getModuleIdxFor? n).isSome then stop','if false && (c.base.getModuleIdxFor? n).isSome then stop'),claims)
world='if let some m := takesApart c.consts.contains e then stop "WORLD"'
need('claims, the world of an action',(CL,world,'if let some m := (none : Option Name) then stop "WORLD"'),claims)
need('apart, what takes a cell apart: not looked for',(CL,world,'if let some m := (none : Option Name) then stop "WORLD"'),apart)
for what,a,b,t in [
    ('the world','[`ST.Internal, ``ST.RefPointed].any','[``ST.RefPointed].any',units),
    ('the type of all cells','[`ST.Internal, ``ST.RefPointed].any','[`ST.Internal].any',units),
    ('names below a cell','cells.any fun (t, uses) => t.isPrefixOf m','(cells.take 0).any fun (t, uses) => t.isPrefixOf m',units),
    ('references','(``ST.Ref, ["get"','(``Std.Mutex, ["get"',units),
    ('promises','(``IO.Promise, ["new"','(``Std.Mutex, ["new"',units),
    ('private names','let m := privateToUserName n','let m := n',units),
    ('a function of the file with such a name','!own n && cells.any','cells.any',units),
    ('a projection as a term','| .proj t .. => cells.any (·.1 == t)','| .proj .. => false',units)]:
    need(f'apart, one arm less: {what}',(CL,a,b),t)
need('a name of recursion code without an equation',(CL,'unless (← get).equations.any (·.1 == f) do stop "REC"','unless true || (← get).equations.any (·.1 == f) do stop "REC"'),claims)
need('point 6, a definition that is partial',(CL,'if info.isPartial || info.isUnsafe then stop "REC"','if info.isUnsafe then stop "REC"'),claims)
need('a definition that is `unsafe`',(CL,'if info.isPartial || info.isUnsafe then stop "REC"','if info.isPartial then stop "REC"'),claims)
need('point 6, a pair of csimp with a scope',('Claims.lean','unless (← tagOf e) == 0 do throw','unless true || (← tagOf e) == 0 do throw'),claims)
need('point 6, the list of names not compared',(DE,'unless given == constants.map (·.name) do throw','unless true || given == constants.map (·.name) do throw'),claims)
need('point 6, the trees of names not compared',(DE,'unless ← isTree tree (.ofArrays names values) do throw','unless true || (← isTree tree (.ofArrays names values)) do throw'),claims)
need('point 6, the tree of constants not compared',(DE,'for (tree, names, values) in [(xs[5]!, given, places), ','for (tree, names, values) in ['),claims)
need('point 6, the tree of code alone not compared',(DE,'(xs[5]!, given, places), (xs[6]!, extra, extra.map fun _ => .small 0)]','(xs[5]!, given, places)]'),claims)
gate='../../../LeanNative/Driver/ReplaceGate.lean'
run('effects, as it is',[],effects)
need('point 3, a group whose functions do not call each other',(CL,'if let some (f, g) := apart group then','if let some (f, g) := (none : Option (Name × Name)) then'),reasons)
need('point 10, `Init` not asked for',('Base.lean','unless imports.any (·.module == `Init) do','unless true || imports.any (·.module == `Init) do'),effects)
need('the equation of a recursion not proved',(CL,'| .error why => stop "REC" m!"no proof','| .error why => if true then pure () else stop "REC" m!"no proof'),reasons)
small='if let some n := shown? c then stop "EFFECT"'
need('point 2, effects beside an equation: not looked for',(CL,small,'if let some n := (none : Option Name) then stop "EFFECT"'),effects)
need('point 2, a pair of csimp is no equation',(CL,'if c.claims.csimp.isEmpty && !c.consts','if !c.consts'),effects)
need('point 2, a second body is no equation',(CL,'if c.claims.csimp.isEmpty && !c.consts.toList.any (fun (n, _) => (Compiler.isUnsafeRecName? n).isSome) then','if c.claims.csimp.isEmpty then'),effects)
need('point 2, without an equation refused too',(CL,'if c.claims.csimp.isEmpty && !c.consts.toList.any (fun (n, _) => (Compiler.isUnsafeRecName? n).isSome) then','if false then'),effects)
need('point 2, the toolchain not looked into',(CL,'match c.consts[n]? <|> c.base.find? n with\n      | none | some (.thmInfo _)','match c.consts[n]? with\n      | none | some (.thmInfo _)'),effects)
need('point 2, the replacement that only a theorem names',(CL,' ++ c.claims.csimp.map (·.2.1)) fun n',') fun n'),effects)
need('point 2, theorems looked into',(CL,'      | none | some (.thmInfo _) => .ok #[]\n      | some i => .ok (mentions i)','      | none => .ok #[]\n      | some i => .ok (mentions i)'),effects)
names='[``dbgTrace, ``dbgTraceIfShared, ``dbgStackTrace]'
for n in ['dbgTraceIfShared, ``',', ``dbgStackTrace','dbgTrace, ``']: need(f'point 2, one name less: {n.strip(", `")}',(CL,names,names.replace(n if n[0]==',' else '``'+n[:-2],'',1)),units)
need('a function that changes time only is refused again: `dbgSleep`',(CL,names,names.replace(']',', ``dbgSleep]')),effects)
run('claimed, as it is',[],claimed)
may='unless d.safety == .safe || (Compiler.isUnsafeRecName? n).isSome do throw n'
other3='if (getExternAttrData? env n).isSome || (Compiler.getImplementedBy? env n).isSome || n == ``withPtrEq then throw n'
for what,a,b,t in [
    ('nothing looked for','if let some m := beyond? (← getEnv) n then','if let some m := (none : Option Name) then',claimed),
    ('a body in C',other3,other3.replace('(getExternAttrData? env n).isSome || ',''),units),
    ('`implemented_by`',other3,other3.replace('(Compiler.getImplementedBy? env n).isSome || ',''),units),
    ('`withPtrEq`',other3,other3.replace(' || n == ``withPtrEq',''),claimed),
    ('unsafe and partial definitions',may,'pure ()',units),
    ('what a definition uses','return d.value.getUsedConstants ++ ','return ',claimed),
    ('the replacement of a csimp pair','((Compiler.CSimp.ext.getState env).map.find? n).toArray.map (·.toDeclName)','#[]',claimed),
    ('the second body','      #[Compiler.mkUnsafeRecName n].filter env.contains','      #[]',units),
    ('which types','if plain.contains n || isClass env n || v.type.getForallBody.isProp then return #[] else throw n','return #[]',claimed),
    ('the type of a constructor','| some (.ctorInfo v) => return #[v.induct]','| some (.ctorInfo _) => return #[]',units),
    ('the types of a recursor','| some (.recInfo v) => return v.all.toArray','| some (.recInfo _) => return #[]',units),
    ('constants without a body','  | _ => throw n\n\n/-- The functions that the claim','  | _ => return #[]\n\n/-- The functions that the claim',claimed),
    ('only words','unless words && n.toString.toName == n do','unless n.toString.toName == n do',claimed),
    ('a name that its text does not give back','unless words && n.toString.toName == n do','unless words do',units),
    ('axioms','note "not claimed, a proof in it rests on an axiom" n; return false','pure ()',units)]:
    need(f'claimed, not asked: {what}',(CL,a,b),t)
for what,a,b,t in [
    ('functions of the runtime','if runtime n then return #[]','if quiet n then return #[]',claimed),
    ('types','if plain.contains n || isClass','if isClass',claimed),
    ('classes','plain.contains n || isClass env n ||','plain.contains n ||',claimed),
    ('propositions',' || v.type.getForallBody.isProp then',' then',claimed)]:
    need(f'claimed, not allowed any more: {what}',(CL,a,b),t)
asked='unless (i.value?.map (recursion (← getEnv) c.consts)).getD false do'
need('point 3, recursion that the term does not have',(CL,asked,'unless true || (i.value?.map (recursion (← getEnv) c.consts)).getD false do'),effects)
need('point 3, every recursor is a recursion',(CL,'|| isBRecOnRecursor env n then true','|| isBRecOnRecursor env n || (env.find? n matches some (.recInfo _)) then true'),effects)
need('point 3, a helper that is recursive itself',(CL,'else !consts.contains (Compiler.mkUnsafeRecName n) && (','else ('),effects)
for n,a,b in [('WellFounded.fix','[``WellFounded.fix, ','['),('WellFounded.Nat.fix','``WellFounded.Nat.fix, ',''),('Lean.Order.fix','``Lean.Order.fix, ',''),('Lean.Order.lfp_monotone',', ``Lean.Order.lfp_monotone]',']'),('brecOn',' || isBRecOnRecursor env n then',' then'),
('proj','.lam _ _ b _ | .proj _ _ b =>','.lam _ _ b _ =>')]:
    need(f'point 3, a recursion that Lean makes is not seen: {n}',(CL,a,b),recursion)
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
A='Claims.lean'
for what,a,b in [
    ('csimp, both functions exchanged','return (← name xs[0]!, ← name xs[1]!, ← name xs[2]!)','return (← name xs[1]!, ← name xs[0]!, ← name xs[2]!)'),
    ('number of a field','return (n, ← name xs[0]!, ← nat xs[2]!)','return (n, ← name xs[0]!, ← nat xs[1]!)'),
    ('priority of an instance','c.instances.push (← name n, ← nat xs[2]!)','c.instances.push (← name n, 1000)'),
    ('line and column','return (n, ← nat stop[0]!, ← nat stop[1]!)','return (n, ← nat stop[1]!, ← nat stop[0]!)'),
    ('arguments of `specialize`','return (n, ← (← array a).mapM nat)','return (n, (← (← array a).mapM nat).reverse.push 0)'),
    ('how many entries','c := { c with others := c.others.push (ext, es.size) }','c := { c with others := c.others.push (ext, 1) }')]:
    need(f'gap 6, entries read in another way: {what}',(A,a,b),decoder)
print(f'{run.n} rows, needed and without a test that fails, or not measured: {run.untested or "none"}'); sys.exit(bool(run.untested))
