"""`x86-entry offer` and `accept` alone: gate.py HELPER LEAN SYSROOT LIB, where LIB has the compiled root package.

1. Programs that `build-exe` would not hand over. 2. Proof modules that `offer` would not write: `accept` has to refuse them."""
import hashlib, json, os, shutil, subprocess, sys, tempfile

F = 'def f (xs : Array UInt32) : Array UInt32 := xs.filter '
PLAIN = F + '(fun x => x % 3 == 0)'
MKF = 'def mkF (n : UInt32) : Array UInt32 → Array UInt32 := fun xs => xs.filter (fun x => x % n == 0)\ndef f := mkF 3'
IMAGE = 'image'
SKIP = ('open Lean Elab Tactic\nset_option debug.skipKernelTC true in\ntheorem %s := by\n'
        '  run_tac do (← getMainGoal).assign (mkConst ``True.intro)\n')
# writes a proof module with the same imports as a real one; the kernel has not seen the theorem
FORGE = '''import Lean
open Lean
def main (args : List String) : IO Unit := do
  let [sysroot, dir, specs, lemma] := args | throw (.userError "args")
  searchPathRef.set [sysroot ++ "/lib/lean", dir, specs]
  let env ← importModules #[`Main, `Entry.Spec] {}
  let type := mkApp3 (mkConst ``Eq [1]) (← IO.ofExcept (env.find? `f |>.map (·.type) |>.getDM (.error "f"))) (mkConst `f)
    (mkApp (mkConst `Entry.PlanName.denote) (mkConst `Entry.PlanName.filterMod3))
  let add (env : Environment) (name : Name) (value : Expr) : IO Environment :=
    match env.addDeclCore 0 1000 (.thmDecl { name, levelParams := [], type, value }) none (doCheck := false) with
    | .ok env => return env
    | .error _ => throw (.userError "not added")
  let env ← if lemma == "" then add env `EntryProof.equation (mkConst ``True.intro) else do
    add (← add env `a (mkConst ``True.intro)) `EntryProof.equation (mkConst `a)
  writeModule (env.setMainModule `EntryProof) (dir ++ "/EntryProof.olean")
'''
# name: (program, start of the reason of the refusal)
PROGRAMS = {
    'plain': (PLAIN, IMAGE),
    'false_axiom': ('axiom a : (3 : UInt32) = 5\ndef good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good',
                    'a is not a definition'),
    'false_theorem': ('import Lean\n' + SKIP % 'a : (3 : UInt32) = 5' +
                      'def good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good',
                      '(kernel) declaration type mismatch'),
    'unsafe': ('unsafe ' + PLAIN, 'f is unsafe or partial'),
    'spec_name': ('def Entry.multiplesOf3 (xs : Array UInt32) : Array UInt32 := xs\ndef f := Entry.multiplesOf3',
                  'import Entry.Spec failed, environment already contains \'Entry.multiplesOf3\' from Main'),
    'opaque': ('opaque f : Array UInt32 → Array UInt32', 'f is not a definition'),
    'helper': ('def test (x : UInt32) : Bool := x % 3 == 0\n' + F + 'test', IMAGE),
    'inline_helper': ('@[inline] def test (x : UInt32) : Bool := x % 3 == 0\n' + F + 'test', IMAGE),
    # what the definition does not say and the compiled code does
    'trace': (F + '(fun x => dbgTrace "t" fun _ => x % 3 == 0)', 'code: reaches dbgTrace'),
    'closure': (MKF, 'code: f is not written with one parameter'),
    'constant': ('def f : Array UInt32 := #[3, 6]', 'not a function from one array of words to another'),
    'two_arrays': ('def f (xs ys : Array UInt32) : Array UInt32 := (xs ++ ys).filter (fun x => x % 3 == 0)',
                   'not a function from one array of words to another'),
    'no_array': ('def f (x : UInt32) : Array UInt32 := #[x].filter (fun x => x % 3 == 0)',
                 'not a function from one array of words to another'),
    'other_type': ('def f (xs : Array UInt64) : Array UInt64 := xs.filter (fun x => x % 3 == 0)', None),
    'absent': ('def g := 0', 'f is not in the program'),
    'import_lean': ('import Lean\n' + PLAIN, 'gate: '),
    'module': ('module\n@[expose] public section\n' + PLAIN, 'missing data file for module Main'),
}
E = 'theorem EntryProof.equation : f = Entry.PlanName.denote .filterMod3 := '
MOD5 = F + '(fun x => x % 5 == 0)'
# name: (program, proof module after its imports, start of the reason); the statement of `EntryProof.equation` is false for MOD5
PROOFS = {
    'good': (PLAIN, E + 'rfl', IMAGE),
    # true equations; `accept` alone has to see the effects and the closure
    'trace': (F + '(fun x => dbgTrace "t" fun _ => x % 3 == 0)', E + 'rfl', 'code: reaches dbgTrace'),
    'panic': ('def test (x : UInt32) : Bool := if x % 3 == 0 then true else panic! "no"\n' + F + 'test',
              'theorem t (x : UInt32) : test x = (x % 3 == 0) := by\n  show (if x % 3 == 0 then true else false) = _\n  cases x % 3 == 0 <;> rfl\n' +
              E + 'funext fun xs => congrArg (fun p => xs.filter p) (funext t)', 'code: reaches '),
    'capacity': (F + '(fun x => (Array.mkEmpty (2 ^ 70) : Array UInt32).size == 0 && x % 3 == 0)', E + 'rfl', 'code: reaches Array.mkEmpty'),
    'csimp': ('def loud (α) (p : α → Bool) (xs : Array α) (i : Nat) (j : Nat) : Array α := dbgTrace "t" fun _ => xs.filter p i j\n'
              '@[csimp] theorem same : @Array.filter = loud := rfl\n' + PLAIN, E + 'rfl', 'gate: ATTR'),
    'implemented_by': ('def loud (x : UInt32) : Bool := dbgTrace "t" fun _ => x % 3 == 0\n@[implemented_by loud] def test (x : UInt32) : Bool := '
                       'x % 3 == 0\n' + F + 'test', E + 'rfl', 'gate: ATTR'),
    # the attribute changes the code of `f`, and the toolchain alone does not know it
    'other_code': ('@[specialize] def keep (p : UInt32 → Bool) (xs : Array UInt32) : Array UInt32 := xs.filter p\n'
                   'def f (xs : Array UInt32) : Array UInt32 := keep (fun x => x % 3 == 0) xs', E + 'rfl', 'code: not what the toolchain makes'),
    'extern': ('@[extern "puts"] def test (x : UInt32) : Bool := x % 3 == 0\n' + F + 'test', E + 'rfl', 'gate: ATTR'),
    'closure': (MKF, E + 'rfl', 'code: f is not written with one parameter'),
    'sorry': (MOD5, E + 'sorry', 'gate: '),
    'axiom': (MOD5, 'axiom a : f = Entry.PlanName.denote .filterMod3\n' + E + 'a', 'gate: '),
    'native': (PLAIN, 'theorem t : (3 : Nat) = 3 := by native_decide\n' + E + 'have := t; rfl', 'gate: '),
    'no_kernel': (MOD5, SKIP % 'EntryProof.equation : f = Entry.PlanName.denote .filterMod3', 'gate: '),
    'no_kernel_lemma': (MOD5, SKIP % 'a : f = Entry.PlanName.denote .filterMod3' + E + 'a', 'gate: '),
    'forged': (MOD5, None, 'gate: '),
    'forged_lemma': (MOD5, None, 'gate: '),
    'other_statement': (MOD5, 'theorem EntryProof.equation : f = f := rfl', 'gate: '),
    'other_function': (MOD5, 'def g := Entry.multiplesOf3\ntheorem EntryProof.equation : g = Entry.PlanName.denote .filterMod3 := rfl', 'gate: '),
    'hypothesis': (MOD5, 'theorem EntryProof.equation (h : f = Entry.PlanName.denote .filterMod3) : f = Entry.PlanName.denote .filterMod3 := h', 'gate: '),
    'definition': (PLAIN, 'def EntryProof.equation : f = Entry.PlanName.denote .filterMod3 := rfl', None),
    'other_name': (PLAIN, 'theorem EntryProof.other : f = Entry.PlanName.denote .filterMod3 := rfl', 'gate: '),
    'proof_digest': (PLAIN, E + 'rfl', 'gate: '),
    'main_digest': (PLAIN, E + 'rfl', 'gate: '),
    'spec_changed': (MOD5, E + 'rfl', 'gate: '),
    'other_side': (PLAIN, 'theorem EntryProof.equation : f = fun xs => xs.filter (fun x => x % 3 == 0) := rfl',
                   'gate: SHAPE'),
    # true, but not about a plan
    'no_plan': (PLAIN, 'theorem EntryProof.equation : f = Entry.multiplesOf3 := rfl', 'Entry.multiplesOf3 names no plan'),
    'own_plan': (MOD5, 'def d (_ : Entry.PlanName) := f\ntheorem EntryProof.equation : f = d .filterMod3 := rfl', 'gate: SHAPE'),
    'own_name': (PLAIN, 'def p : Entry.PlanName := .filterMod3\ntheorem EntryProof.equation : f = Entry.PlanName.denote p := rfl', 'gate: SHAPE'),
}


# Writes the compiled code of each function of Main.olean twice.
TWICE = '''import Lean
open Lean
def main (args : List String) : IO Unit := do
  let (d, _) ← readModuleData args[0]!
  let twice := d.entries.map fun (n, es) => (n, if n == `Lean.Compiler.LCNF.monoExt then es ++ es else es)
  if twice.all (fun (n, es) => n != `Lean.Compiler.LCNF.monoExt || es.isEmpty) then throw (IO.userError "no code in the file")
  saveModuleData args[1]! `Main { d with entries := twice }
'''


def sha256(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def compile_(lean, tmp, name, source, path):
    with open(f'{tmp}/{name}.lean', 'w') as f:
        f.write(source + '\n')
    p = subprocess.run([lean, '-o', f'{tmp}/{name}.olean', f'{name}.lean'], cwd=tmp, capture_output=True, text=True,
                       env={**os.environ, 'LEAN_PATH': path})
    if p.returncode:
        sys.exit(f'NOT passed: the source of {name} is wrong: {p.stdout}{p.stderr}')


def forge(lean, sysroot, tmp, specs, lemma):
    with open(f'{tmp}/Forge.lean', 'w') as f:
        f.write(FORGE)
    p = subprocess.run([lean, '--run', f'{tmp}/Forge.lean', sysroot, tmp, specs, lemma], capture_output=True, text=True)
    if p.returncode:
        sys.exit(f'NOT passed: Forge.lean: {p.stdout}{p.stderr}')


def answer(helper, tmp, command):
    p = subprocess.run([helper, command, tmp], capture_output=True, text=True, env={**os.environ, 'LEAN_ABORT_ON_PANIC': '1'})
    return f'exit code {p.returncode}: {p.stderr}' if p.returncode else None


def verdict(tmp):
    got = json.load(open(f'{tmp}/accepted.json'))
    return IMAGE if got['functions'] else got['refused'][0]['reason']


def main():
    helper, lean, sysroot, lib = map(os.path.abspath, sys.argv[1:])
    package = os.path.dirname(os.path.dirname(helper))
    failed = 0

    def say(name, got, want):
        nonlocal failed
        print(f'{name}: {got}')
        # a crash is never what is wanted
        if got.startswith('exit code') or (got == IMAGE if want is None else not got.startswith(want)):
            failed += 1
            print(f'FAIL {name}: expected {want}')

    def request(tmp):
        with open(f'{tmp}/request.json', 'w') as f:
            json.dump({'sysroot': sysroot, 'lib': lib, 'main': f'{tmp}/Main.olean', 'declared': ['l_f'],
                       'functions': [{'decl': 'f', 'symbol': 'l_f', 'ordinary': 'l_f__ordinary', 'owned': True}]}, f)

    for name, (source, want) in PROGRAMS.items():
        with tempfile.TemporaryDirectory() as tmp:
            compile_(lean, tmp, 'Main', source, '')
            request(tmp)
            say(name, answer(helper, tmp, 'offer') or answer(helper, tmp, 'accept') or verdict(tmp), want)
    with tempfile.TemporaryDirectory() as tmp:
        compile_(lean, tmp, 'Main', PLAIN, '')
        with open(f'{tmp}/Twice.lean', 'w') as f:
            f.write(TWICE)
        p = subprocess.run([lean, '--run', f'{tmp}/Twice.lean', f'{tmp}/Main.olean', f'{tmp}/Twice.olean'], capture_output=True, text=True)
        if p.returncode:
            sys.exit(f'NOT passed: Twice.lean: {p.stdout}{p.stderr}')
        os.replace(f'{tmp}/Twice.olean', f'{tmp}/Main.olean')
        request(tmp)
        say('code_twice', answer(helper, tmp, 'offer') or answer(helper, tmp, 'accept') or verdict(tmp), 'code: a function has two compiled codes')
    for name, (source, proof, want) in PROOFS.items():
        with tempfile.TemporaryDirectory() as tmp:
            use = helper
            if name == 'spec_changed':
                # the compiled `Entry.Spec` beside the program is another one, for which the equation is true
                use = f'{tmp}/package/bin/x86-entry'
                os.makedirs(f'{tmp}/package/bin')
                os.makedirs(f'{tmp}/package/lib/lean/Entry')
                shutil.copy(helper, use)
                compile_(lean, tmp, 'Spec', 'inductive Entry.PlanName where | filterMod3\n'
                         'def Entry.PlanName.denote : Entry.PlanName → Array UInt32 → Array UInt32 | .filterMod3 => fun xs => xs.filter (fun x => x % 5 == 0)', '')
                shutil.move(f'{tmp}/Spec.olean', f'{tmp}/package/lib/lean/Entry/Spec.olean')
            specs = f'{tmp}/package/lib/lean' if use != helper else f'{package}/lib/lean'
            compile_(lean, tmp, 'Main', source, '')
            if proof is None:
                forge(lean, sysroot, tmp, specs, 'a' if name == 'forged_lemma' else '')
            head = ('import Lean\n' if name.startswith('no_kernel') else '') + 'import Main\nimport Entry.Spec\n'
            if proof is not None:
                compile_(lean, tmp, 'EntryProof', head + proof, f'{tmp}:{specs}')
            request(tmp)
            digests = {n: '0' * 64 if name == n + '_digest' else sha256(f'{tmp}/{f}.olean') for n, f in (('main', 'Main'), ('proof', 'EntryProof'))}
            with open(f'{tmp}/offer.json', 'w') as f:
                json.dump({'mainSha256': digests['main'], 'refused': [], 'found': [
                    {'fn': 'f', 'file': f'{tmp}/EntryProof.olean',
                     'sha256': digests['proof'], 'thm': 'EntryProof.equation'}]}, f)
            say('proof ' + name, answer(use, tmp, 'accept') or verdict(tmp), want)
    print(f'{len(PROGRAMS) + 1} programs, {len(PROOFS)} proofs, {failed} failures')
    sys.exit(1 if failed else 0)


main()
