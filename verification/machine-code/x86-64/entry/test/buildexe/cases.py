"""Programs for `lean-native build-exe`: which functions get the image, with which reason the others do not, and that every program
prints what the interpreter of Lean prints: cases.py NATIVE LEAN [NAME...]. FLAGS holds more flags for `build-exe`."""
import json, os, subprocess, sys, tempfile

FLAGS = os.environ.get('FLAGS', '').split()
MAIN = '''
def main : IO Unit := do
  for n in [0, 1, 15, 16, 17, 1003, 2047, 2048, 5003] do
    let xs := (Array.range n).map (fun i => (i * 2654435761 + 1).toUInt32)
    let ys := f xs
    IO.println s!"{xs.size} {ys.size} {ys.foldl (fun h y => h * 31 + y) 7} {xs.foldl (fun h y => h * 31 + y) 7}"
'''
F = 'def f (xs : Array UInt32) : Array UInt32 := '


def test(p, before='', after=''):
    return before + F + f'xs.filter ({p})\n' + after + MAIN


SUM = '@[noinline] def sum (n : UInt64) : UInt64 :=\n  (List.range n.toNat).foldl (fun a i => let x := UInt64.ofNat i; a + x * x) 0\n'
# the proved kernel that `Driver/KernelRoute.lean` puts in for it
DIVISORS = ('def divisors (n : UInt64) : UInt64 :=\n  n.toNat.fold (fun i _ acc =>\n    let d := i.toUInt64 + 1\n'
            '    if n % d == 0 then acc + d else acc) 0\n')
# the field `kernel` of the receipt: an image goes first, and a program does not get both. The kernel route does not look at a
# program that is built with `--enable-dataflow`, and then the receipt has no such field, unless there is an image
KERNEL = {'image_not_kernel': ('ordinary', 'image'), 'kernel_not_image': (None, None) if '--enable-dataflow' in FLAGS else ('kernel', None)}
DEEP = 'abbrev Deep : Nat → Type\n  | 0 => Array UInt32 → Array UInt32\n  | n + 1 => Deep n\n'
IMAGE = 'image'
TOO_DEEP = ('search: maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\n'
            'use `set_option diagnostics true` to get diagnostic information')
NONE = 'no function from Array UInt32 to Array UInt32'
# name: (source, answer about `f` or, if a dict, about each function)
CASES = {
    # the same test, written in other ways
    'plain': (test('fun x => x % 3 == 0'), IMAGE),
    'dot': (test('· % 3 == 0'), IMAGE),
    'prop': (test('fun x => x % 3 = 0'), IMAGE),
    'swapped': (test('fun x => 0 == x % 3'), IMAGE),
    'not_ne': (test('fun x => !(x % 3 != 0)'), IMAGE),
    'less': (test('fun x => x % 3 < 1'), IMAGE),
    'nat': (test('fun x => x.toNat % 3 == 0'), IMAGE),
    'if': (test('fun x => if x % 3 == 0 then true else false'), IMAGE),
    'div': (test('fun x => x / 3 * 3 == x'), IMAGE),
    'mod6': (test('fun x => x % 6 == 0 || x % 6 == 3'), IMAGE),
    'let': (F + 'let three := 3; let p := fun x => x % three == 0; xs.filter p\n' + MAIN, IMAGE),
    'own_test': (test('good', 'def good (x : UInt32) : Bool := x % 3 == 0\n'), IMAGE),
    'own_constant': (test('fun x => x % d == 0', 'def d : UInt32 := 3\n'), IMAGE),
    'abbrev': ('abbrev Words := Array UInt32\ndef f (xs : Words) : Words := xs.filter (fun x => x % 3 == 0)\n' + MAIN, IMAGE),
    # the same function under other names and in other places
    'private': ('private ' + test('fun x => x % 3 == 0'), {'_private.Main.0.f': 'name: reserved'}),
    'namespace': (('namespace My.Own\n' + F + 'xs.filter (· % 3 == 0)\nend My.Own\nopen My.Own' + MAIN), {'My.Own.f': IMAGE}),
    'two': (test('fun x => x % 3 == 0', 'def g (xs : Array UInt32) : Array UInt32 := xs.filter (· % 3 = 0)\n').replace('f xs\n', 'g (f xs)\n'),
            {'f': IMAGE, 'g': IMAGE}),
    'one_of_two': (test('fun x => x % 3 == 0', 'def g (xs : Array UInt32) : Array UInt32 := xs.filter (· % 5 = 0)\n').replace('f xs\n', 'g (f xs)\n'),
                   {'f': IMAGE, 'g': 'a filter with a test that no entry has'}),
    'closure': (test('fun x => x % 3 == 0').replace('f xs\n', '(#[xs, xs].map f)[1]!\n'), IMAGE),
    'startup': (test('fun x => x % 3 == 0', after='def early : Nat := (f #[3, 4, 6]).size\n').replace('{xs.size}', '{early} {xs.size}'), IMAGE),
    'task': (test('fun x => x % 3 == 0').replace('f xs\n', '(Task.spawn fun _ => f xs).get\n'), IMAGE),
    # other functions
    'mod5': (test('fun x => x % 5 == 0'), 'a filter with a test that no entry has'),
    'rest1': (test('fun x => x % 3 == 1'), 'a filter with a test that no entry has'),
    'almost': (test('fun x => x % 3 == 0 && x != 4294967295'), 'a filter with a test that no entry has'),
    'size': (test('fun x => x % 3 == 0 && xs.size != 1003'), 'a filter with a test that no entry has'),
    'part': (F + 'xs.filter (fun x => x % 3 == 0) 1\n' + MAIN, 'not a filter'),
    'twice': (F + '(xs.filter (fun x => x % 3 == 0)).push 3\n' + MAIN, 'not a filter'),
    'loop': (F + 'Id.run do\n  let mut ys := #[]\n  for x in xs do\n    if x % 3 == 0 then ys := ys.push x\n  return ys\n' + MAIN, 'not a filter'),
    # definitions of the program that the search has to read and leave alone. Lean makes `Shape.dot.elim`, whose type depends on its argument
    'inductive': (test('fun x => x % 3 == 0', 'inductive Shape where\n  | dot (n : UInt32)\n  | line (a b : UInt32)\n'
                       'def area : Shape → UInt32\n  | .dot n => n\n  | .line a b => a * b\n').replace('f xs\n', '(f xs).push (area (.line 3 4))\n'), IMAGE),
    'family': (test('fun x => x % 3 == 0', 'def pick (F : Bool → Type) (b : Bool) (x : F b) : F b := x\n').replace(
        'f xs\n', 'pick (fun _ => Array UInt32) true (f xs)\n'), IMAGE),
    'by_match': (test('fun x => x % 3 == 0', '@[reducible] def If (b : Bool) : Type := match b with | true => UInt32 | false => Unit\n'
                      'def pick (b : Bool) : If b := match b with | true => (3 : UInt32) | false => ()\n').replace(
        'f xs\n', '(f xs).push (pick true : UInt32)\n'), IMAGE),
    # the search ends with an error that plain `try` lets through
    'deep_type': (DEEP + 'set_option maxRecDepth 100000 in\ndef deep : Deep 3000 := fun xs => xs\n' + test('fun x => x % 3 == 0'), TOO_DEEP),
    'u64': (test('fun x => x % 3 == 0').replace('UInt32', 'UInt64'), NONE),
    # a test that looks right
    'own_beq': (test('fun x => x % 3 == 0', 'instance (priority := high) : BEq UInt32 := ⟨fun a b => a.toNat % 2 == b.toNat⟩\n'), 'a filter with a test that no entry has'),
    'own_mod': (test('fun x => x % 3 == 0', 'instance (priority := high) : HMod UInt32 UInt32 UInt32 := ⟨fun a _ => a % 5⟩\n'), 'a filter with a test that no entry has'),
    'own_filter': ('def Array.filter\' (p : UInt32 → Bool) (xs : Array UInt32) : Array UInt32 := (xs.filter p).pop\n' + F +
                   'xs.filter\' (fun x => x % 3 == 0)\n' + MAIN, {'f': 'reaches Array.pop'}),
    'spec_name': (test('fun x => x % 3 == 0', 'def Entry.multiplesOf3 (xs : Array UInt32) : Array UInt32 := xs.filter (· % 5 == 0)\n').replace(
        'f xs\n', 'Entry.multiplesOf3 (f xs)\n'),
                  dict.fromkeys(('f', 'Entry.multiplesOf3'), "import Entry.Spec failed, environment already contains 'Entry.multiplesOf3' from Main")),
    # effects, and code that is not the definition
    'trace': (test('fun x => dbgTrace "seen" fun _ => x % 3 == 0'), 'reaches dbgTrace'),
    'panic': (test('fun x => if x == 5 then panic! "five" else x % 3 == 0'), None),
    'implemented_by': ('def g (xs : Array UInt32) : Array UInt32 := xs.pop\n@[implemented_by g] ' + test('fun x => x % 3 == 0'), {'f': None}),
    'test_implemented_by': ('def g (x : UInt32) : Bool := x % 3 == 1\n@[implemented_by g] def good (x : UInt32) : Bool := x % 3 == 0\n' + test('good'), 'compiled code'),
    'export': ('@[export my_f] ' + test('fun x => x % 3 == 0'), 'name'),
    'unsafe': (test('fun x => x % 3 == 0', 'unsafe def g (x : UInt32) : Bool := x % 3 == 0\n').replace('def f', 'unsafe def f', 1).replace('def main', 'unsafe def main'), NONE),
    'inline': ('@[inline] ' + test('fun x => x % 3 == 0'), None),
    'unused': (test('fun x => x % 3 == 0').replace('f xs\n', 'xs.pop\n'), 'no call'),
    'axiom': (test('good', 'axiom a : (3 : UInt32) = 5\ndef good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n'), None),
    'no_kernel': (test('good', 'import Lean\nset_option debug.skipKernelTC true in\ntheorem a : (3 : UInt32) = 5 := by\n  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)\n'
                               'def good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n', ).replace('def f', 'def f', 1), None),
    # symbols
    'taken': ('@[export filter_mod3] def g (x : UInt32) : UInt32 := x + 1\n' + test('fun x => x % 3 == 0').replace('f xs\n', '(f xs).push (g 2)\n'),
              'the program has the name filter_mod3'),
    # with `--dataflow-workers`: no function for the threads, so the build is the one without the flag; and one that has such a function
    'workers_refused': (test('fun x => x % 3 == 0'), IMAGE),
    'image_not_kernel': (test('fun x => x % 3 == 0', DIVISORS).replace('f xs\n', '(f xs).push (divisors xs.size.toUInt64).toUInt32\n'), IMAGE),
    'kernel_not_image': (test('fun x => x % 5 == 0', DIVISORS).replace('f xs\n', '(f xs).push (divisors xs.size.toUInt64).toUInt32\n'), None),
    'workers': (test('fun x => x % 3 == 0', SUM).replace('f xs\n', '(f xs).push (sum 1000).toUInt32\n'), '--dataflow-workers'),
}


def about(image, names):
    """The answer about each function."""
    got = {j['decl']: IMAGE for j in image.get('functions', [])}
    got.update({j['decl']: j['reason'] for j in image.get('refused', [])})
    return {n: got.get(n, image.get('reason')) for n in names}


def run(native, lean, name, tmp):
    source, want = CASES[name]
    path, exe = f'{tmp}/{name}.lean', f'{tmp}/{name}'
    with open(path, 'w') as f:
        f.write(source)
    plain = subprocess.run([lean, '--run', path], capture_output=True, text=True)
    if plain.returncode != 0:
        return f'the source is wrong: {plain.stdout}{plain.stderr}'
    flags = ['--enable-dataflow', '--dataflow-workers=4'] if name.startswith('workers') else []
    built = subprocess.run([native, 'build-exe', '--backend=hybrid', *FLAGS, *flags, path, '-o', exe], capture_output=True, text=True)
    if name.startswith('workers') and '--lto=thin' in FLAGS:  # a rule of the driver, with or without an image
        print(f'{name}: not built, --dataflow-workers requires --lto=off', flush=True)
        return None if built.returncode != 0 and 'requires --lto=off' in built.stderr else 'built with --lto=thin'
    if built.returncode != 0:
        return f'not built: {built.stdout}{built.stderr}'
    receipt = json.loads(built.stdout.strip().splitlines()[-1])
    kernel = receipt.get('kernel') or {}
    if name in KERNEL and (kernel.get('path'), kernel.get('reason')) != KERNEL[name]:
        return f'kernel: {kernel}'
    image = {'path': 'ordinary'} if kernel.get('path') == 'kernel' else receipt['image']
    want = want if isinstance(want, dict) else {'f': want}
    got = about(image, want)
    print(f'{name}: {got}', flush=True)
    for n in want:
        if want[n] is None and got[n] == IMAGE or want[n] is not None and got[n] != want[n]:
            return f'{n}: {got[n]!r}, expected {want[n]!r}'
    if (image['path'] == IMAGE) != (IMAGE in got.values()) or (image['path'] == IMAGE) != ('executable_sha256' in image):
        return f'path {image["path"]}'
    out = subprocess.run([exe], capture_output=True, text=True)
    if (out.returncode, out.stdout) != (0, plain.stdout):
        return f'output {out.returncode}:\n{out.stdout}instead of\n{plain.stdout}'
    return None


def main():
    native, lean, *names = sys.argv[1:]
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name in names or CASES:
            why = run(native, lean, name, tmp)
            if why:
                failed += 1
                print(f'FAIL {name}: {why}', flush=True)
    print(f'{len(names or CASES)} programs, {failed} failures')
    sys.exit(1 if failed else 0)


main()
