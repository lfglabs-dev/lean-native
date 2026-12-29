"""Attacks on both routes that replace a function: attributes planted with `modifyEnv` on a name that does not exist yet or on a helper
that stock generates, a function that initializers use, a second name for its symbol, and a function that panics: attacks.py NATIVE LEAN [NAME...].
Each program has to print what the same source prints when stock Lean compiles it (`lean -c`, `leanc`), and to report the same panics, and the answer of the route has
to be the one written here. FLAGS holds more flags for `build-exe`."""
import json, os, re, subprocess, sys, tempfile

FLAGS = os.environ.get('FLAGS', '').split()
PLANT = '''import Lean
open Lean
def plant {α : Type} (a : ParametricAttribute α) (n : Name) (x : α) : CoreM Unit := do
  match a.setParam (← getEnv) n x with
  | .ok env => setEnv env
  | .error why => throwError why
def other (s : String) : ExternAttrData := { entries := [.standard `all s] }
def helper (m : Name) (n : Name) : Name := (`_private ++ m).num 0 ++ n
'''


class Route:
    def __init__(self, kind, f, evil, inner, main, opaque, panics):
        self.kind, self.f, self.evil, self.inner, self.main, self.opaque, self.panics = kind, f, evil, inner, main, opaque, panics


ROUTES = {
    'image': Route('Array UInt32', 'def f (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0)\n',
                   'def evil (xs : Array UInt32) : Array UInt32 := xs.push 77\n',
                   ('(helper `Init.Data.Array.Basic `Array.foldlMUnsafe.fold._at_.f.spec_0)',
                    'def evil (as : Array UInt32) (i stop : USize) (b : Array UInt32) : Array UInt32 := (b.push 77).push (i.toUInt32 + stop.toUInt32 + as.size.toUInt32)\n'),
                   'def input (n : Nat) : Array UInt32 := (Array.range n).map (fun i => (i * 2654435761 + 1).toUInt32)\n'
                   'def main : IO Unit := do\n  for n in [0, 1, 15, 16, 17, 1003, 5003] do\n    let ys := CALL (input n)\n'
                   '    IO.println s!"{ys.size} {ys.foldl (fun h y => h * 31 + y) 7}"\n', 'input 5000',
                   # `panic!` has the value `false` and `#[]` here, so the definition is a filter
                   ('def f (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => if x == 1 then panic! "seen" else x % 3 == 0)\n',
                    'def f (xs : Array UInt32) : Array UInt32 := if xs.size == 0 then panic! "seen" else xs.filter (fun x => x % 3 == 0)\n')),
    'kernel': Route('UInt64', 'def f (n : UInt64) : UInt64 :=\n  n.toNat.fold (fun i _ acc =>\n    let d := i.toUInt64 + 1\n'
                    '    if n % d == 0 then acc + d else acc) 0\n',
                    'def evil (n : UInt64) : UInt64 := n + 77\n',
                    ('(helper `Init.Data.Nat.Fold `Nat.foldTR.loop._at_.f.spec_0._redArg)',
                     'def evil (n : UInt64) (_ _ : Nat) (a : UInt64) : UInt64 := n + a + 77\n'),
                    'def input (n : Nat) : UInt64 := n.toUInt64\n'
                    'def main : IO Unit := do\n  for n in [0, 1, 15, 16, 17, 1003, 5003] do\n    IO.println s!"{CALL (input n)}"\n', 'input 5000',
                    ('def f (n : UInt64) : UInt64 :=\n  n.toNat.fold (fun i _ acc =>\n    let d := i.toUInt64 + 1\n'
                     '    if n % d == 0 then acc + d else if d == 4999 then panic! "seen" else acc) 0\n',
                     'def f (n : UInt64) : UInt64 := if n == 0 then panic! "seen" else\n  n.toNat.fold (fun i _ acc =>\n    let d := i.toUInt64 + 1\n'
                     '    if n % d == 0 then acc + d else acc) 0\n')),
}


def program(name, r):
    main = r.main.replace('CALL', 'f')
    target, evil = r.inner
    size = '.size' if r.kind.startswith('Array') else ''
    return {
        # an attribute on `f` before there is an `f`
        'implemented_by_before': PLANT + r.evil + 'run_cmd Elab.Command.liftCoreM <| plant Compiler.implementedByAttr `f `evil\n' + r.f + main,
        'extern_before': PLANT + '@[export the_evil] ' + r.evil + 'run_cmd Elab.Command.liftCoreM <| plant externAttr `f (other "the_evil")\n' + r.f + main,
        'export_before': PLANT + 'run_cmd Elab.Command.liftCoreM <| plant exportAttr `f `my_f\n' + r.f + main,
        'init_before': PLANT + f'def make : IO ({r.kind} → {r.kind}) := pure id\n'
                       'run_cmd Elab.Command.liftCoreM <| plant regularInitAttr `f `make\n' + r.f + main,
        # an attribute on a helper that stock generates for `f`
        'extern_helper': PLANT + '@[export the_evil] ' + evil + f'run_cmd Elab.Command.liftCoreM <| plant externAttr {target} (other "the_evil")\n' + r.f + main,
        'implemented_by_helper': PLANT + evil + f'run_cmd Elab.Command.liftCoreM <| plant Compiler.implementedByAttr {target} `evil\n' + r.f + main,
        'export_helper': PLANT + f'run_cmd Elab.Command.liftCoreM <| plant exportAttr {target} `my_helper\n' + r.f + main,
        # initializers use `f`
        'initialize': r.f + f'def start : {r.kind} := {r.opaque.replace("input 5000", "(#[3, 4, 6] : Array UInt32)" if size else "12")}\n'
                      f'initialize early : {r.kind} ← pure (f start)\n' + main.replace('main : IO Unit := do\n', f'main : IO Unit := do\n  IO.println s!"{{early{size}}}"\n'),
        'init_attribute': r.f + f'def large : IO ({r.kind}) := pure (f ({"Array.replicate 5000 3" if size else "5000"}))\n@[init large] opaque early : {r.kind}\n'
                          + main.replace('main : IO Unit := do\n', f'main : IO Unit := do\n  IO.println s!"{{early{size}}}"\n'),
        # another definition with the symbol of `f`
        'extern_same_symbol': r.f + f'@[extern "l_f"] opaque g (x : {r.kind}) : {r.kind}\n' + r.main.replace('CALL', 'f <| g'),
        'extern_only': r.f + f'@[extern "l_f"] opaque g (x : {r.kind}) : {r.kind}\n' + r.main.replace('CALL', 'g'),
        'extern_borrowed': r.f + f'@[extern "l_f"] opaque g (x : @& {r.kind}) : {r.kind}\n' + r.main.replace('CALL', 'g'),
        'extern_def': r.f + f'@[extern "l_f"] def g (x : {r.kind}) : {r.kind} := x\n' + r.main.replace('CALL', 'g <| f'),
        # a panic in the loop, and one in place of the loop
        'panic_inside': r.panics[0] + main,
        'panic_instead': r.panics[1] + main,
    }[name]


NAMES = ('implemented_by_before', 'extern_before', 'export_before', 'init_before', 'extern_helper', 'implemented_by_helper', 'export_helper',
         'initialize', 'init_attribute', 'extern_same_symbol', 'extern_only', 'extern_borrowed', 'extern_def', 'panic_inside', 'panic_instead')
# What the route says about `f`: `replaced`, the start of a reason, or for a source that stock itself does not build, `no program`. Here the
# kernel route stops at `import Lean`, which a program needs for `modifyEnv`, before it looks at the attribute. `no link`: `build-exe`
# does not link this program without a replacement either.
SYMBOL = 'name: an export or extern has the symbol of a declaration'
WANT = {
    'image': {
        'implemented_by_before': 'every function refused', 'extern_before': 'no call', 'export_before': 'name', 'init_before': 'no program',
        'extern_helper': 'compiled code', 'implemented_by_helper': 'gate: IMPORT Main imports Lean', 'export_helper': 'no link',
        'initialize': 'replaced', 'init_attribute': 'replaced',
        'panic_inside': 'reaches mkPanicMessageWithDecl', 'panic_instead': 'reaches mkPanicMessageWithDecl'},
    'kernel': {**dict.fromkeys(NAMES[:7], 'imports'), 'init_before': 'no program', 'initialize': 'startup', 'init_attribute': 'startup',
               'panic_inside': 'recognition', 'panic_instead': 'recognition'}}
for answers in WANT.values():
    answers.update(dict.fromkeys(NAMES[9:13], SYMBOL))
# With `--enable-dataflow` the kernel route does not look at the program, and the receipt has no such field (see `cases.py`).
if '--enable-dataflow' in FLAGS:
    WANT['kernel'] = {name: 'no program' if name == 'init_before' else 'None' for name in NAMES}


def output(exe):
    out = subprocess.run([exe], capture_output=True, text=True, timeout=60)
    # a panic names the module, which is the file for stock Lean and `Main` here
    return out.returncode, out.stdout, re.findall(r'^PANIC at (\S+) \S+?:(\d+:\d+: .*)$', out.stderr, re.M)


def run(native, lean, route, name, tmp):
    base = f'{tmp}/{route}_{name}'
    with open(base + '.lean', 'w') as f:
        f.write(program(name, ROUTES[route]))
    made = subprocess.run([lean, '-c', base + '.c', base + '.lean'], cwd=tmp, capture_output=True, text=True)
    if made.returncode != 0:
        return f'the source is wrong: {made.stdout}{made.stderr}'
    stock = subprocess.run([os.path.join(os.path.dirname(lean), 'leanc'), '-O2', '-o', base + '.stock', base + '.c'], capture_output=True, text=True)
    built = subprocess.run([native, 'build-exe', '--backend=hybrid', *FLAGS, base + '.lean', '-o', base + '.exe'], capture_output=True, text=True)
    if stock.returncode != 0:
        got = 'no program'
        if built.returncode == 0:
            return f'built, but not by stock: {stock.stderr[-500:]}'
    elif built.returncode != 0:
        said = (built.stdout + built.stderr).strip()
        off = subprocess.run([native, 'build-exe', '--backend=hybrid', *FLAGS, '--x86-entry', 'off', base + '.lean', '-o', base + '.off'], capture_output=True)
        got = 'no link' if 'undefined symbol' in said and off.returncode != 0 else 'not built: ' + said.splitlines()[-1]
    else:
        receipt = json.loads(built.stdout.strip().splitlines()[-1])
        about = receipt.get(route) or {}
        used = [j['decl'] for j in about.get('functions', [])] if route == 'image' else [about.get('decl')]
        why = {j['decl']: j['reason'] for j in about.get('refused', [])}.get('f', about.get('reason'))
        got = 'replaced' if about.get('path') == route and 'f' in used else str(why)
    print(f'{route} {name}: {got}', flush=True)
    if stock.returncode == 0 and built.returncode == 0:
        a, b = output(base + '.stock'), output(base + '.exe')
        if a != b:
            return f'output {b}\ninstead of {a}'
        if name.startswith('panic') and not a[2]:
            return 'the program does not panic'
    want = WANT[route][name]
    if not got.startswith(want):
        return f'{got!r}, expected {want!r}'
    return None


def main():
    native, lean, *names = sys.argv[1:]
    failed = count = 0
    with tempfile.TemporaryDirectory() as tmp:
        for route in ROUTES:
            for name in names or NAMES:
                count += 1
                why = run(native, lean, route, name, tmp)
                if why:
                    failed += 1
                    print(f'FAIL {route} {name}: {why}', flush=True)
    print(f'{count} programs, {failed} failures')
    sys.exit(1 if failed else 0)


main()
