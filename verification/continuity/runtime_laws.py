"""The register of runtime laws: `runtime-laws.json` is the source, `docs/runtime-laws.md` is made from it.

One row for each statement about the C runtime that a theorem of the main package takes as a premise. A row is an ASSUMPTION. The
commands are those of `proof_map.py`:

  --check            no compiler: each field of a structure has its row, the Lean text is the one that was read, the page
  --check-premises   with Lean: the same for the elaborated statements, and who uses each law
  --write            writes the page again
  --write-uses       with Lean: writes again who uses each law, then the page

`statement` and `source` are the SHA-256 of the statement as Lean prints it with all types, and of its text without comments. No
command writes them: read the new statement, correct the row, then copy the value from the message."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLE = HERE / 'runtime-laws.json'
PAGE = 'docs/runtime-laws.md'
SCHEMA = 'continuity.runtime-laws.v1'
PREFIX = 'lean_native_rt_'
ANSWER = 'runtime laws'  # the name of the line that `LEAN` prints
# The structures, each field of which is a law, and the definitions that are one law. The list is here and not in the JSON file:
# otherwise a structure could leave the register by a change of the data alone.
STRUCTURES = {
    'LeanNative.Proofs.Ingest.ShimAgree': 'LeanNative/Proofs/Ingest/IngestSimHeap.lean',
    'LeanNative.Proofs.Passes.ArrayShim.ArrayShimSpec': 'LeanNative/Proofs/Passes/ArrayShim.lean',
    'LeanNative.Proofs.Passes.RangeSpecRules.RangeShimSpec': 'LeanNative/Proofs/Passes/RangeSpecRules.lean',
    'LeanNative.Proofs.Lowering.RtSim.RtLawsOn': 'LeanNative/Proofs/Lowering/RtLaws.lean',
}
DEFINITIONS = {
    'LeanNative.Proofs.Passes.ScalarSetter.SetterSpec': 'LeanNative/Proofs/Passes/ScalarSetter.lean',
    'LeanNative.Proofs.Passes.UnpackExt.ObjSetterSpec': 'LeanNative/Proofs/Passes/UnpackExt.lean',
    'LeanNative.Proofs.Passes.UnpackLoopsPass.UnpackLawful': 'LeanNative/Proofs/Passes/UnpackWitness.lean',
}
KINDS = {
    'behaviour of C': 'what the C function does with arguments of the domain',
    'domain clause': 'it also says for which arguments the outside semantics `ext` has a result; C does not decide that',
    'invariant of the representation': 'a condition on the relation between a heap and the memory',
    'namespace check': 'a condition on the names in a module; it says nothing about C',
}

# Runs behind the template of `proof_map.py`, in the same process.
LEAN = r'''
/-! The register of runtime laws, `runtime_laws.py`. -/

def lawStructures : List Name := [LAW_STRUCTURES]
def lawDefs : List Name := [LAW_DEFS]

/-- Everything that holds one of the laws, or a structure of them. -/
def holdsLaws (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => lawStructures.contains n || lawDefs.contains n || bundles.contains n

/-- The names of the laws: each field of each structure, then the definitions. -/
def lawNames : MetaM (Array Name) := do
  let env ← getEnv
  return (lawStructures.flatMap fun s => (getStructureFields env s).toList.map (s ++ ·)).toArray ++ lawDefs

/-- The theorem that a helper made by the elaborator belongs to. -/
def written (n : Name) : Name :=
  let rec strip (fuel : Nat) (m : Name) : Name := match fuel with
    | 0 => m
    | fuel + 1 => if m.isInternalDetail then strip fuel m.getPrefix else m
  let base := strip 9 (privateToUserName n)
  match privatePrefix? n with
  | some p => base.replacePrefix .anonymous p
  | none => base

/-- The laws that this proof itself applies. A field counts where it is taken out of the structure, by its projection or by
a case split that uses it, and a definition where a hypothesis of that form gets an argument. What only hands the laws on is no
use, and neither is a theorem that gives laws: its conclusion holds some. -/
def applied (names : Array Name) (c : ConstantInfo) : MetaM (Array Name) := do
  let env ← getEnv
  let some value := c.value? (allowOpaque := true) | return #[]
  let given (e : Expr) : MetaM Bool := forallTelescope e fun _ b => return holdsLaws b
  if ← given c.type then return #[]
  let parent := written c.name
  if parent != c.name then
    if let some p := env.find? parent then if ← given p.type then return #[]
  let used := value.getUsedConstants
  let direct := used.any fun n => names.contains n || lawStructures.contains n.getPrefix || bundles.contains n.getPrefix
  -- a structure that is taken apart by a primitive projection is a hypothesis, so the type names it
  unless direct || holdsLaws c.type do return #[]
  forallTelescope c.type fun xs _ => do
    let mut hyps : Array (Expr × Name) := #[]
    for x in xs do
      if let some n := (← inferType x).getAppFn.constName? then if lawDefs.contains n then hyps := hyps.push (x, n)
    let out ← IO.mkRef (#[] : Array Name)
    let add (n : Name) : MetaM Unit := out.modify fun a => if a.contains n then a else a.push n
    (value.beta xs).forEach fun e => do
      match e with
      | .const n _ => if names.contains n && !lawDefs.contains n then add n
      | .proj s i _ => if lawStructures.contains s then add (s ++ (getStructureFields env s)[i]!)
      | .app .. =>
        let f := e.getAppFn
        for (x, n) in hyps do if f == x then add n
        let some n := f.constName? | return
        if e.getAppArgs.any fun a => hyps.any (·.1 == a) then
          -- a case split on the hypothesis: the function takes it under another form
          let mut t := (← getConstInfo n).type
          for a in e.getAppArgs do
            let .forallE _ d b _ := t | break
            for (x, l) in hyps do
              if x == a then if let some h := d.getAppFn.constName? then if h != l then add l
            t := b
        if bundles.contains n.getPrefix then
          -- a field of a bundle that is one of the definitions, with an argument after the bundle itself
          if let some i := env.getProjectionFnInfo? n then
            if e.getAppNumArgs > i.numParams + 1 then
              let head ← forallBoundedTelescope (← getConstInfo n).type (some (i.numParams + 1)) fun _ b => return b.getAppFn.constName?
              if let some d := head then if lawDefs.contains d then add d
        let s := n.getPrefix
        if lawStructures.contains s && (n == s ++ `casesOn || n == s ++ `rec) then
          let fields := getStructureFields env s
          let .inductInfo i ← getConstInfo s | return
          -- parameters, motive, and in either order the structure and the one case
          if e.getAppNumArgs == i.numParams + 3 then
            let mut minor := e.getAppArgs[i.numParams + if n == s ++ `rec then 1 else 2]!
            for f in fields do
              match minor with
              | .lam _ _ b _ =>
                if b.hasLooseBVar 0 then add (s ++ f)
                minor := b
              | _ => add (s ++ f)
      | _ => return
    out.get

/-- The laws that the proof of a theorem reaches through the theorems and definitions of the project. -/
partial def reach (own : Std.HashMap Name (Array Name)) (n : Name) : StateT (Std.HashMap Name (Array Name)) MetaM (Array Name) := do
  if let some r := (← get)[n]? then return r
  unless ← ofProject n do return #[]
  modify (·.insert n #[])
  let some c := (← getEnv).find? n | return #[]
  let mut r := own.getD n #[]
  let used := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  for d in used do for l in ← reach own d do unless r.contains l do r := r.push l
  modify (·.insert n r)
  return r

/-- One line: each law with its statement, and the theorems that apply it; each theorem of the map with the laws it reaches. -/
def register (theorems : List String) : MetaM Unit := do
  let env ← getEnv
  let names ← lawNames
  let moduleOf (n : Name) : String := (env.getModuleIdxFor? n).elim "" fun i => toString env.header.moduleNames[i.toNat]!
  let mut own : Std.HashMap Name (Array Name) := {}
  for (n, c) in env.constants.fold (fun a n c => if c.hasValue (allowOpaque := true) && !names.contains n then a.push (n, c) else a) (#[] : Array (Name × ConstantInfo)) do
    if lawStructures.contains n.getPrefix && n.isInternalDetail || lawStructures.any (fun s => n == s ++ `casesOn || n == s ++ `recOn) then continue
    unless ← ofProject n do continue
    let a ← applied names c
    unless a.isEmpty do own := own.insert n a
  let mut laws : Array Json := #[]
  for l in names do
    let some c := env.find? l | throwError "{l} is missing"
    let is ← if lawDefs.contains l then pure s!"{← whole c.type} := {← whole c.value!}" else whole c.type
    let users := own.toList.filter (·.2.contains l) |>.map (written ·.1) |>.eraseDups
    let mut code : Array String := #[]
    for (n, a) in own.toList do
      if a.contains l then
        let c ← getConstInfo n
        for d in c.type.getUsedConstants ++ (c.value! (allowOpaque := true)).getUsedConstants do
          let m := moduleOf d
          if m.startsWith "LeanNative.Transform." || m == "LeanNative.Backend.LLVMLower" || m == "LeanNative.IR.LCNFIngest" then
            unless code.contains m do code := code.push m
    laws := laws.push (Json.mkObj [("name", toString l), ("whole", s!"{c.levelParams} {is}"),
      ("users", toJson ((users.map fun u => [toString (privateToUserName u), moduleOf u]).toArray.qsort (·.toString < ·.toString))), ("code", toJson (code.qsort (· < ·)))])
  let (reached, _) ← (theorems.mapM fun (t : String) => return (t, toJson ((← reach own t.toName).map toString |>.qsort (· < ·)))).run {}
  IO.println (Json.mkObj [("name", "runtime laws"), ("kind", "register"), ("laws", .arr laws), ("reached", Json.mkObj reached)]).compress

run_meta register [THEOREMS]
'''


def lean() -> str:
    names = lambda xs: ', '.join('`' + x for x in xs)
    return LEAN.replace('LAW_STRUCTURES', names(STRUCTURES)).replace('LAW_DEFS', names(DEFINITIONS))


def digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def load() -> dict:
    return json.loads(TABLE.read_text(encoding='utf-8'))


def dump(register: dict) -> str:
    return json.dumps(register, indent=1, ensure_ascii=False) + '\n'


def short(law: str) -> str:
    """The anchor on the page: `RangeShimSpec.unbox`, or `SetterSpec`."""
    return '.'.join(law.split('.')[-1 if law in DEFINITIONS else -2:])


def sources(root: Path, source) -> dict[str, str]:
    """Law -> its Lean text on one line. `source` is the class `Source` of `proof_map.py`."""
    out = {}
    for name, file in [*STRUCTURES.items(), *DEFINITIONS.items()]:
        found = source.of(root / file).decls.get(name, [])
        if [kind for kind, _, _ in found] != ['structure' if name in STRUCTURES else 'def']:
            continue
        text = found[0][2]
        if name in DEFINITIONS:
            out[name] = ' '.join(text.split())
            continue
        parts = re.split(r"^  (?=[A-Za-z_][\w'?!]*\b[^\n]*:)", text, flags=re.M)
        for part in parts[1:]:
            out[f"{name}.{re.match(r'[^\s:({\[]+', part)[0]}"] = ' '.join(part.split())
    return out


def laws_of(premise: dict, names: list[str]) -> list[str]:
    """The laws that a premise of the map stands for: one field of `RtLawsOn`, or a whole structure or definition."""
    one = f"{premise['in']}.{premise['name']}"
    if one in names:
        return [one]
    head = premise['type'].split(' ', 1)[0]
    return [n for n in names if n == head or n.rsplit('.', 1)[0] == head]


def check(register: dict, root: Path, data: dict, source) -> list[str]:
    """Without a compiler. `data` is the map, whose laws must point to the rows."""
    if register.get('schema') != SCHEMA:
        return [f'the schema is not {SCHEMA}']
    errors, rows, texts = [], register['rows'], sources(root, source)
    for name in [*STRUCTURES, *DEFINITIONS]:
        if not any(t == name or t.rsplit('.', 1)[0] == name for t in texts):
            errors.append(f'{name}: not found in {(STRUCTURES | DEFINITIONS)[name]}')
    listed = [r['law'] for r in rows]
    errors += [f'{n}: a law without a row' for n in texts if n not in listed]
    errors += [f'{n}: a row, but no such law' for n in listed if n not in texts]
    errors += [f'{n}: more than one row' for n in sorted(set(listed)) if listed.count(n) > 1]
    if sorted(listed) == sorted(texts) and listed != list(texts):
        errors.append('the rows stand in another order than the laws')
    shims = (root / 'runtime/lean_native_rt.c').read_text(encoding='utf-8')

    def stands(name: str, ref: dict, symbol: str, kinds: tuple):
        path = root / ref['file']
        if not path.is_file():
            errors.append(f"{name}: no file {ref['file']}")
        elif path.suffix == '.py':
            if not re.search(rf'^def {re.escape(symbol)}\b', path.read_text(encoding='utf-8'), re.M):
                errors.append(f"{name}: no function {symbol} in {ref['file']}")
        elif not source.of(path).find(symbol, kinds):
            errors.append(f"{name}: no {kinds[0]} {symbol} in {ref['file']}")

    for row in rows:
        name = row['law']
        if name in texts and row['source'] != digest(texts[name]):
            errors.append(f'{name}: the Lean text is not the one that this row was written for; read it again, then set `source` to {digest(texts[name])}')
        errors += [f'{name}: {key} is empty' for key in ('says', 'domain', 'close', 'since') if not row.get(key)]
        if row['kind'] not in KINDS:
            errors.append(f"{name}: unknown kind {row['kind']}")
        if not row['c'] and not row.get('no_c'):
            errors.append(f'{name}: names no C function and does not say why')
        errors += [f'{name}: runtime/lean_native_rt.c has no function {c}' for c in row['c'] if not re.search(rf'\b{re.escape(c)}\(', shims)]
        errors += [f'{name}: the statement names {c}, the row does not' for c in sorted(set(re.findall(rf'"({PREFIX}\w+)"', texts.get(name, ''))))
                   if c not in row['c']]
        for o in row['outside']:
            if not o.get('says'):
                errors.append(f'{name}: a counterexample without a text')
            if 'theorem' in o:
                stands(name, o, o['theorem'], ('theorem', 'lemma'))
        for t in row['tests']:
            stands(name, t, t['symbol'], ('def', 'abbrev', 'theorem'))
        for theorem, module in row['users']:
            path = root / (module.replace('.', '/') + '.lean')
            if not path.is_file() or theorem not in source.of(path).decls:
                errors.append(f'{name}: no {theorem} in {module}; run proof_map.py --write-uses')
        errors += [f'{name}: {t} is not in map.json; run proof_map.py --write-uses' for t in row['theorems'] if t not in data['theorems']]
    # The map points to the rows, so that a law is described in one place.
    wanted = {(p['law'], short(n) if p['in'] else short(n).split('.')[0]) for t in data['theorems'].values() if t['package'] == 'main'
              for p in t['premises'] for n in laws_of(p, listed)}
    for law, anchor in sorted(wanted):
        links = re.findall(r'\]\(runtime-laws\.md#([^)]+)\)', data['laws'][law]['states'])
        if anchor not in links and anchor.split('.')[0] not in links:
            errors.append(f'law {law} of map.json does not point to {anchor} in the register')
    anchors = {short(n) for n in listed} | {short(n).split('.')[0] for n in listed}
    for a in re.findall(r'\(runtime-laws\.md#([^)]+)\)', json.dumps(data, ensure_ascii=False)):
        if a not in anchors:
            errors.append(f'map.json points to {a}, which is not in the register')
    return list(dict.fromkeys(errors))


def uses(answer: dict, data: dict) -> dict[str, dict]:
    """The computed part of each row, from the line that Lean printed."""
    names = [law['name'] for law in answer['laws']]
    has = {t: {n for p in entry['premises'] for n in laws_of(p, names)} for t, entry in data['theorems'].items() if entry['package'] == 'main'}
    return {law['name']: {'users': law['users'], 'code': law['code'],
                          'theorems': sorted(t for t, ls in has.items() if law['name'] in ls and law['name'] in answer['reached'].get(t, ()))}
            for law in answer['laws']}


def compare(register: dict, answer: dict | None, data: dict) -> list[str]:
    """Against the compiled laws."""
    if answer is None:
        return ['Lean gave no answer about the laws']
    rows, errors, computed = {r['law']: r for r in register['rows']}, [], uses(answer, data)
    for law in answer['laws']:
        name = law['name']
        if name not in rows:
            errors.append(f'{name}: a law without a row')
            continue
        if rows[name]['statement'] != digest(law['whole']):
            errors.append(f"{name}: the statement is not the one that this row was written for; read it again, then set `statement` to {digest(law['whole'])}")
        errors += [f'{name}: `{key}` is not what Lean gives; run proof_map.py --write-uses' for key, now in computed[name].items() if rows[name][key] != now]
    errors += [f'{n}: a row, but Lean finds no such law' for n in rows if n not in computed]
    return errors


def page(register: dict) -> str:
    rows = register['rows']
    code = lambda xs: ', '.join(f'`{x}`' for x in xs)
    out = ['# Register of runtime laws', '',
           '<!-- Made by verification/continuity/proof_map.py --write from verification/continuity/runtime-laws.json. -->', '',
           '**Each row is an assumption. No row is proved of the linked C code.** The theorems of the [map](proof-continuity-map.md) take these '
           'statements about the C runtime as premises. Here each field of each structure has one row, and the map points to it.', '',
           f'{len(rows)} laws, by kind:', '']
    out += [f"- **{k}** ({sum(r['kind'] == k for r in rows)}): {v}." for k, v in KINDS.items()]
    out += ['', '- *Outside the domain* gives examples for which the statement would be false, or that C leaves undefined. The Lean theorem is named where '
            'there is one; the other examples come from reading the C code or from single runs.',
            '- *Used by* and *final theorems* are computed from the compiled proofs. *Used by* names each theorem whose own proof takes the law out of '
            'its structure; a theorem that only passes the structure on is not there. A *final theorem* is one of the map that has the '
            'law among its premises and reaches such a use.',
            '- *Compiler code* names the modules of the passes and of the code generator that those proofs speak about.',
            '- A test shows single runs. It proves nothing.',
            '- The check finds each change of a statement. It does not follow the definitions that a statement uses.', '',
            '| Law | Kind | C functions | Used by | Final theorems | PR |', '|---|---|---|---|---|---|']
    for r in rows:
        out.append(f"| [`{short(r['law'])}`](#{short(r['law'])}) | {r['kind']} | {code(c.removeprefix(PREFIX) for c in r['c']) or r['no_c']} | "
                   f"{len(r['users'])} | {len(r['theorems'])} | {', '.join(f'#{n}' for n in r['since'])} |")
    for name, file in [*STRUCTURES.items(), *DEFINITIONS.items()]:
        last = name.split('.')[-1]
        out += ['', f'## <a id="{last}"></a>`{last}`', '', f'`{name}` in `{file}`.']
        for r in rows:
            if r['law'] != name and r['law'].rsplit('.', 1)[0] != name:
                continue
            if name in STRUCTURES:
                out += ['', f"### <a id=\"{short(r['law'])}\"></a>`{short(r['law'])}`"]
            out += ['', r['says'], '', f"- **Kind:** {r['kind']}.", f"- **C functions:** {code(r['c']) or r['no_c']}."]
            out.append(f"- **Domain:** {r['domain']}")
            for o in r['outside']:
                out.append('- **Outside the domain:** ' + (f"`{o['theorem']}` in `{o['file']}`: " if 'theorem' in o else '') + o['says'])
            out.append('- **Used by:** ' + ('; '.join(f"`{t}`" for t in sorted({u.split('.')[-1] for u, _ in r['users']})) or 'no theorem') + '.')
            out.append('- **Final theorems:** ' + (code(sorted({t.split('.')[-1] for t in r['theorems']})) or 'none in the map') + '.')
            out.append('- **Compiler code:** ' + (code(r['code']) or 'none') + '.')
            out += [f"- **Test:** `{t['symbol']}` in `{t['file']}`: {t['what']}." for t in r['tests']] or ['- **Test:** none.']
            out.append(f"- **Since:** {', '.join(f'#{n}' for n in r['since'])}.")
            out.append(f"- **How to remove or narrow it:** {r['close']}")
    return '\n'.join(out) + '\n'
