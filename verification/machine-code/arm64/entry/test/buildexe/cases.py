"""Programs for `lean-native build-exe`: which functions get the image, with which reason the others do not, and that every program
prints what the interpreter of Lean prints: cases.py NATIVE LEAN [NAME...]

NATIVE is a `lean-native` for AArch64, or a script that runs one. The programs run under QEMU, a command (default qemu-aarch64) with
QEMU_ARGS, without SVE and with vectors of 128, 256 and 512 bits."""
import concurrent.futures, json, os, subprocess, sys, tempfile

QEMU = [os.environ.get('QEMU', 'qemu-aarch64'), *os.environ.get('QEMU_ARGS', '').split()]
CPUS = ['max,sve=off'] + [f'max,sve-default-vector-length={n}' for n in (16, 32, 64)]
MAIN = '''
def main : IO Unit := do
  for n in [0, 1, 15, 16, 17, 1003] do
    let xs := (Array.range n).map (fun i => (i * 2654435761 + 1).toUInt32)
    let ys := f xs
    IO.println s!"{xs.size} {ys.size} {ys.foldl (fun h y => h * 31 + y) 7} {xs.foldl (fun h y => h * 31 + y) 7}"
'''
F = 'def f (xs : Array UInt32) : Array UInt32 := '


def test(p, before='', after=''):
    return before + F + f'xs.filter ({p})\n' + after + MAIN


def small(source, n):
    """The same program with words of `n` bits."""
    return source.replace('UInt32', f'UInt{n}')


def total(body, m=64, n=32, before=''):
    """A program with a function that gives a word of `m` bits, on an array of words of `n` bits."""
    return before + f'''def f (xs : Array UInt{n}) : UInt{m} := {body}
def main : IO Unit := do
  for k in [0, 1, 15, 16, 17, 1003] do
    let xs : Array UInt{n} := (Array.range k).map (fun i => (i * 2654435761 % 4294967311).toUInt{n})
    IO.println s!"{{k}} {{f xs}} {{xs.size}}"
'''


FOR = 'Id.run do\n  let mut s := 0\n  for x in xs do\n    %s\n  return s'
SUM = '@[noinline] def sum (n : UInt64) : UInt64 :=\n  (List.range n.toNat).foldl (fun a i => let x := UInt64.ofNat i; a + x * x) 0\n'
IMAGE = 'image'
# the reason of `Entry/Count.lean`, which goes on with the numbers
FEWER = "LLVM's code may need fewer instructions"
# the plan of `x % 3 == 0`
NAME = 'emit_u32_ATErv3_0_v'
CHAIN = 'not a chain of filters and maps of the whole array'
NONE = 'no function on an array of words'
NOT_ADDS = 'not a loop over the whole array that adds'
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
    'mod6': (test('fun x => x % 6 == 0 || x % 6 == 3'), FEWER),
    'let': (F + 'let three := 3; let p := fun x => x % three == 0; xs.filter p\n' + MAIN, IMAGE),
    'own_test': (test('good', 'def good (x : UInt32) : Bool := x % 3 == 0\n'), IMAGE),
    'own_constant': (test('fun x => x % d == 0', 'def d : UInt32 := 3\n'), IMAGE),
    'abbrev': ('abbrev Words := Array UInt32\ndef f (xs : Words) : Words := xs.filter (fun x => x % 3 == 0)\n' + MAIN, IMAGE),
    # the same function under other names and in other places
    'private': ('private ' + test('fun x => x % 3 == 0'), {'_private.Main.0.f': IMAGE}),
    'namespace': (('namespace My.Own\n' + F + 'xs.filter (· % 3 == 0)\nend My.Own\nopen My.Own' + MAIN), {'My.Own.f': IMAGE}),
    'two': (test('fun x => x % 3 == 0', 'def g (xs : Array UInt32) : Array UInt32 := xs.filter (· % 3 = 0)\n').replace('f xs\n', 'g (f xs)\n'),
            {'f': IMAGE, 'g': IMAGE}),
    'one_of_two': (test('fun x => x % 3 == 0', 'def g (xs : Array UInt32) : Array UInt32 := xs.filter (· % 5 = 0)\n').replace('f xs\n', 'g (f xs)\n'),
                   {'f': IMAGE, 'g': IMAGE}),
    'closure': (test('fun x => x % 3 == 0').replace('f xs\n', '(#[xs, xs].map f)[1]!\n'), IMAGE),
    'startup': (test('fun x => x % 3 == 0', after='def early : Nat := (f #[3, 4, 6]).size\n').replace('{xs.size}', '{early} {xs.size}'), IMAGE),
    'task': (test('fun x => x % 3 == 0').replace('f xs\n', '(Task.spawn fun _ => f xs).get\n'), IMAGE),
    # other functions
    'mod5': (test('fun x => x % 5 == 0'), IMAGE),
    'rest1': (test('fun x => x % 3 == 1'), IMAGE),
    'almost': (test('fun x => x % 3 == 0 && x != 4294967295'), IMAGE),
    'size': (test('fun x => x % 3 == 0 && xs.size != 1003'), 'a filter with a test that uses List.length'),
    'part': (F + 'xs.filter (fun x => x % 3 == 0) 1\n' + MAIN, 'a filter of a part of the array'),
    'twice': (F + '(xs.filter (fun x => x % 3 == 0)).push 3\n' + MAIN, CHAIN),
    'loop': (F + 'Id.run do\n  let mut ys := #[]\n  for x in xs do\n    if x % 3 == 0 then ys := ys.push x\n  return ys\n' + MAIN, CHAIN),
    'u64': (test('fun x => x % 3 == 0').replace('UInt32', 'UInt64'), 'elements that are not in the array itself'),
    'u8': (small(test('fun x => x % 3 == 0'), 8), IMAGE),
    'u16': (small(test('fun x => x / 7 < 1000 && x != 3'), 16), FEWER),
    'u8_map': (small(F + 'xs.map (fun x => x * 77 + 200)\n' + MAIN, 8), IMAGE),
    'u8_not': (small(F + 'xs.map (fun x => ~~~x / 3 - x)\n' + MAIN, 8), IMAGE),
    'u8_shift': (small(F + '(xs.map (fun (x : UInt32) => (x <<< 9) + ((x + 250) >>> 1))).filter (· > 7)\n' + MAIN, 8), FEWER),
    'u16_map': (small(F + 'xs.map (fun x => if x * x < 40000 then x - 1 else x * 3)\n' + MAIN, 16), IMAGE),
    'u8_nat': (small(test('fun x => x.toNat % 10 = 3'), 8), FEWER),
    'u8_wide': (small(F + 'xs.filter (fun x => x.toUInt64 * 1000 > 70000)\n' + MAIN, 8), 'a filter with a test that uses UInt64'),
    'u8_through': ('def f (xs : Array UInt8) : Array UInt8 := xs.map (fun x => (x.toUInt32 * 77 / 256 + 300).toUInt8)\n' + small(MAIN, 8), IMAGE),
    'u8_there': ('def g (xs : Array UInt8) : Array UInt32 := (xs.map (fun x => x.toUInt32 * 70001)).filter (· % 3 != 1)\n'
                 'def f (xs : Array UInt32) : Array UInt32 := g ((xs.map (·.toUInt8)).filter (· < 200))\n' + MAIN, {'f': FEWER, 'g': FEWER}),
    'to_u16': ('def g (xs : Array UInt32) : Array UInt16 := (xs.filter (· % 2 == 0)).map (fun x => ((~~~x.toUInt16 : UInt16) <<< (17 : UInt16)) + x.toUInt8.toUInt16)\n'
               'def f (xs : Array UInt32) : Array UInt32 := (g xs).map (·.toUInt32)\n' + MAIN, {'f': FEWER, 'g': FEWER}),
    'deep': (F + 'xs.map (fun x => if x < 9 then x &&& 255 else x % 1000)\n' + MAIN, IMAGE),
    'by_byte': (F + 'xs.map (fun x => if x.toUInt8 < 9 ∨ x.toUInt8.toNat = 77 then x.toUInt8.toUInt32 else (x.toNat &&& 1000).toUInt32)\n' + MAIN, IMAGE),
    'u8_to_u64': ('def f (xs : Array UInt8) : Array UInt64 := xs.map (·.toUInt64)\n' + MAIN.replace('.toUInt32)\n    let ys', '.toUInt8)\n    let ys')
                  .replace('{xs.foldl (fun h y => h * 31 + y) 7}', ''), 'a map to other elements'),
    'u8_trace': (small(test('fun x => dbgTrace "seen" fun _ => x % 3 == 0'), 8), 'reaches dbgTrace'),
    'and_or': (test('fun x => (x > 100 && x &&& 7 != 3) || !(x ^^^ 5 ≤ 9)'), FEWER),
    'props': (test('fun x => 100 < x ∧ ¬ (x &&& 1 = 0) ∨ x.toNat = 3'), FEWER),
    'min': (test('fun x => min x 1000 == max x 7 || x - 5 < x * x'), FEWER),
    'shifts': (test('fun x => x <<< 3 >>> 35 == x >>> 40'), IMAGE),
    'dvd': (test('fun x => 7 ∣ x.toNat'), IMAGE),
    'match': (test('fun x => match x with | 1 => true | 7 => false | y => y / 8 > 200'), FEWER),
    'by_zero': (test('fun x => x / 0 == x % 0'), IMAGE),
    'always': (test('fun _ => true'), IMAGE),
    'filters': (F + '(xs.filter (· % 3 == 0)).filter (· % 5 != 0)\n' + MAIN, FEWER),
    'map': (F + 'xs.map (fun x => x * 3 + 1)\n' + MAIN, IMAGE),
    'map_filter': (F + '(xs.map (fun x => x / 3)).filter (· % 2 == 0)\n' + MAIN, FEWER),
    'filter_map': (F + '(xs.filter (· % 2 == 0)).map (fun x => if x > 99 then x ^^^ 1 else ~~~x)\n' + MAIN, FEWER),
    'by_two': (test('fun x => (x + 1) % (x / 2) == 0'), IMAGE),
    'overflow': (test('fun x => (x.toNat + 1) % 3 == 0'), 'a filter with a test that uses Nat.add'),
    'other_elements': (F + '(xs.map (·.toUInt64)).map (·.toUInt32)\n' + MAIN, None),
    # a test that looks right
    'own_beq': (test('fun x => x % 3 == 0', 'instance (priority := high) : BEq UInt32 := ⟨fun a b => a.toNat % 2 == b.toNat⟩\n'), FEWER),
    'own_mod': (test('fun x => x % 3 == 0', 'instance (priority := high) : HMod UInt32 UInt32 UInt32 := ⟨fun a _ => a % 5⟩\n'), IMAGE),
    'own_filter': ('def Array.filter\' (p : UInt32 → Bool) (xs : Array UInt32) : Array UInt32 := (xs.filter p).pop\n' + F +
                   'xs.filter\' (fun x => x % 3 == 0)\n' + MAIN, {'f': 'reaches Array.pop'}),
    'spec_name': (test('fun x => x % 3 == 0', 'def Entry.emit (xs : Array UInt32) : Array UInt32 := xs.filter (· % 5 == 0)\n').replace(
        'f xs\n', 'Entry.emit (f xs)\n'),
                  {'f': IMAGE, 'Entry.emit': 'Entry.emit has the name of another function'}),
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
    'partial': ('partial def last (x : UInt32) : UInt32 := if x < 3 then x else last (x - 3)\n' + test('fun x => last (x % 64) == 0'), None),
    'partial_f': ('partial def f (xs : Array UInt32) : Array UInt32 := if xs.size > 5000 then f xs.pop else xs.filter (· % 3 == 0)\n' + MAIN, None),
    'extern': ('@[extern c inline "#1 + #2"] def twist (a b : UInt32) : UInt32 := a - b\n' + test('fun x => twist x 1 % 3 == 0'), None),
    'extern_f': ('def g (xs : Array UInt32) : Array UInt32 := xs.pop\n@[extern c inline "lean_array_pop(#1)"] ' + test('fun x => x % 3 == 0'), None),
    'csimp': ('def good (x : UInt32) : Bool := x % 3 == 0\ndef g (x : UInt32) : Bool := x % 3 == 1\naxiom same : @good = @g\n@[csimp] theorem good_g : @good = @g := same\n'
              + test('good'), None),
    'csimp_f': (test('fun x => x % 3 == 0', after='def g (xs : Array UInt32) : Array UInt32 := xs.pop\naxiom same : @f = @g\n@[csimp] theorem f_g : @f = @g := same\n'), None),
    # symbols
    'taken': (f'@[export {NAME}] def g (x : UInt32) : UInt32 := x + 1\n' + test('fun x => x % 3 == 0').replace('f xs\n', '(f xs).push (g 2)\n'),
              f'the program has the name {NAME}'),
    # sums
    'sum': (total('xs.foldl (fun s x => s + x.toUInt64) 0'), IMAGE),
    'sum_call': (total('xs.sum', 32), IMAGE),
    'sum_first': (total('xs.foldl (fun s x => x.toUInt64 + s) 12345678901234'), IMAGE),
    'sum_for': (total(FOR % 's := s + x * x', 32), IMAGE),
    'sum_if': (total(FOR % 'if x % 3 == 0 then s := s + 1'), IMAGE),
    'sum_continue': (total(FOR % 'if x % 3 == 0 then continue\n    s := s + x.toUInt64'), IMAGE),
    'sum_two': (total(FOR % 's := s + x.toUInt64\n    s := s - 5'), IMAGE),
    'sum_chain': (total('((xs.filter (· % 2 == 0)).map (· / 2)).foldl (fun s x => s + x.toUInt64) 0'), IMAGE),
    'sum_nat': (total('xs.foldl (fun s x => s + x.toNat.toUInt64) 0'), IMAGE),
    'sum_u8': (total('xs.foldl (· + ·) 0', 8, 8), IMAGE),
    'sum_u8_wide': (total('xs.foldl (fun s x => s + x.toUInt64) 0', 64, 8), IMAGE),
    'sum_other': (total('(xs.map (·.toUInt32 * 1000)).foldl (fun s x => s + x.toUInt64) 0', 64, 8), IMAGE),
    'sum_bytes': (total('((xs.map (·.toUInt8)).filter (· > 100)).foldl (fun s x => s + x.toUInt32) 7', 32), IMAGE),
    'sum_u16': (total('xs.foldl (fun s x => if x > 300 then s + x.toUInt32 else s) 0', 32, 16), IMAGE),
    'sum_own': (total('xs.foldl add 0', before='def add (s : UInt64) (x : UInt32) : UInt64 := s + x.toUInt64\n'), IMAGE),
    'sum_u64': (total('xs.foldl (· + ·) 0', 64, 64), 'elements that are not in the array itself'),
    'sum_small': (total('xs.foldl (fun s x => s + x.toUInt8) 0', 8, 32), 'a sum with fewer bits than the elements'),
    'sum_part': (total('xs.foldl (fun s x => s + x.toUInt64) 0 1'), 'a loop over a part of the array'),
    'sum_start': (total('xs.foldl (fun s x => s + x.toUInt64) xs.size.toUInt64'), 'a loop whose first value is not a constant'),
    'sum_horner': (total('xs.foldl (fun s x => s * 31 + x) 0', 32), None),
    'sum_sub': (total('xs.foldl (fun s x => x - s) 0', 32), 'a loop that subtracts its variable'),
    'sum_twice': (total('xs.foldl (fun s x => s + s + x) 0', 32), 'a loop that uses its variable twice'),
    'sum_last': (total('xs.foldl (fun _ x => x) 0', 32), 'a loop that does not add to its variable'),
    'sum_test': (total('xs.foldl (fun s x => if s > 9 then s else s + x) 0', 32), None),
    'sum_break': (total(FOR % 'if x == 0 then break\n    s := s + x.toUInt64'), None),
    'sum_return': (total(FOR % 'if x == 77 then return s\n    s := s + x.toUInt64'), None),
    'sum_trace': (total('xs.foldl (fun s x => dbgTrace "seen" fun _ => s + x.toUInt64) 0'), 'reaches dbgTrace'),
    'sum_panic': (total('xs.foldl (fun s x => if x == 5 then panic! "five" else s + x.toUInt64) 0'), None),
    'sum_implemented_by': (total('xs.foldl add 0', before='def g (s : UInt64) (x : UInt32) : UInt64 := s + x.toUInt64 + 1\n@[implemented_by g] '
                                 'def add (s : UInt64) (x : UInt32) : UInt64 := s + x.toUInt64\n'), 'compiled code'),
    'sum_abbrev': (total('xs.foldl (fun s x => s + x.toUInt64) 0', before='abbrev Row := Array UInt32\nabbrev Total := UInt64\n').replace(
        'def f (xs : Array UInt32) : UInt64', 'def f (xs : Row) : Total'), IMAGE),
    'sum_own_add': (total('xs.foldl (fun s x => s + x.toUInt64) 0', before='instance (priority := high) : HAdd UInt64 UInt64 UInt64 := ⟨fun a b => a.sub b⟩\n'), None),
    # loops with another operation than `+`
    'max': (total('xs.foldl max 0', 32), IMAGE),
    'min_wide': (total('xs.foldl (fun s x => min (x.toUInt64 * 3) s) 12884901888'), IMAGE),
    'max_if': (total('xs.foldl (fun s x => if x > s then x else s) 0', 32), IMAGE),
    'min_for': (total(FOR.replace(':= 0', ':= 4294967295') % 'if x < s then s := x', 32), IMAGE),
    'max_test': (total(FOR % 'if x % 3 == 0 && s < x then s := x', 32), IMAGE),
    'max_continue': (total(FOR % 'if x > 2000000000 then continue\n    s := max s x', 32), IMAGE),
    'xor': (total('xs.foldl (· ^^^ ·) 0', 32), IMAGE),
    'xor_hash': (total(FOR % 's := s ^^^ (x ^^^ x >>> (15 : UInt32)) * 739982445', 32), IMAGE),
    'and': (total('xs.foldl (fun s x => s &&& (x ||| 1)) 4294967295', 32), IMAGE),
    'or_u8': (total('xs.foldl (fun s x => x ||| s) 0', 8, 8), IMAGE),
    'xor_u16': (total('xs.foldl (fun s x => s ^^^ x.toUInt64 * 65537) 0', 64, 16), IMAGE),
    'max_chain': (total('((xs.filter (· % 2 == 0)).map (· / 3)).foldl max 0', 32), FEWER),
    'xor_bytes': (total('(xs.map (·.toUInt8)).foldl (fun s x => s ^^^ x.toUInt32) 0', 32), IMAGE),
    'max_own': (total('xs.foldl larger 0', 32, before='def larger (a b : UInt32) : UInt32 := if a < b then b else a\n'), IMAGE),
    'size_filter': (total('(xs.filter (· % 3 == 0)).size.toUInt32', 32), IMAGE),
    'countP': (total('UInt64.ofNat (xs.countP (· < 1000000))'), IMAGE),
    'max_abbrev': (total('xs.foldl max 0', 32, before='abbrev Input := Array UInt32\n').replace('(xs : Array UInt32)', '(xs : Input)'), IMAGE),
    'for_abbrev': (total(FOR % 's := max s x', 32, before='abbrev Input := Array UInt32\n').replace('(xs : Array UInt32)', '(xs : Input)'), IMAGE),
    # the elements get the name of the result
    'max_named': (total('xs.foldl max 0', 32, before='abbrev Output := UInt32\n').replace(': UInt32 := xs', ': Output := xs'), IMAGE),
    'xor_named': (total('xs.foldl (fun s x => if x < 9 then s ^^^ x * 3 else s) 0', 32, before='abbrev Output := UInt32\n').replace(': UInt32 := xs', ': Output := xs'), IMAGE),
    'sum_named': (total('xs.foldl (· + ·) 0', 32, before='abbrev Output := UInt32\n').replace(': UInt32 := xs', ': Output := xs'), IMAGE),
    'filter_named': ('abbrev W := UInt32\ndef f (xs : Array W) : Array W := (xs.filter (fun x => x % 3 == 0)).map (· / 2)\n' + MAIN, IMAGE),
    'size_known': (total('(xs.map (· + 1)).size.toUInt32', 32), 'a number of elements that is known'),
    'max_own_max': (total('xs.foldl max 0', 32, before='instance (priority := high) : Max UInt32 := ⟨fun a b => a + b⟩\n'), IMAGE),
    'max_wrong': (total('xs.foldl (fun s x => if x > s then x + 1 else s) 0', 32), None),
    'max_part': (total('xs.foldl max 0 1', 32), 'a loop over a part of the array'),
    'max_next': (total('xs.foldl (fun s x => max (s + 1) x) 0', 32), None),
    'max_break': (total(FOR % 'if x == 0 then break\n    s := max s x', 32), None),
    'max_trace': (total('xs.foldl (fun s x => dbgTrace "seen" fun _ => max s x) 0', 32), 'reaches dbgTrace'),
    'xor_then': (total('xs.foldl (fun s x => max s x ^^^ x) 0', 32), None),
    'product': (total('xs.foldl (fun s x => s * x) 1', 32), None),
    'max_u64': (total('xs.foldl max 0', 64, 64), 'elements that are not in the array itself'),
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
    if name.startswith('extern'):
        # the interpreter has no such code: the program without the image
        made = subprocess.run([native, 'build-exe', '--backend=lake-llvm', path, '-o', exe], capture_output=True, text=True)
        if made.returncode != 0:
            return f'not built: {made.stdout}{made.stderr}'
        plain = subprocess.run([*QEMU, '-cpu', CPUS[0], exe], capture_output=True, text=True)
    else:
        plain = subprocess.run([lean, '--run', path], capture_output=True, text=True)
    if plain.returncode != 0:
        return f'the source is wrong: {plain.stdout}{plain.stderr}'
    built = subprocess.run([native, 'build-exe', '--backend=hybrid', path, '-o', exe], capture_output=True, text=True)
    if built.returncode != 0:
        return f'not built: {built.stdout}{built.stderr}'
    image = json.loads(built.stdout.strip().splitlines()[-1])['image']
    want = want if isinstance(want, dict) else {'f': want}
    got = about(image, want)
    print(f'{name}: {got}', flush=True)
    for n in want:
        same = str(got[n]).startswith(FEWER) if want[n] == FEWER else got[n] != IMAGE if want[n] is None else got[n] == want[n]
        if not same:
            return f'{n}: {got[n]!r}, expected {want[n]!r}'
    if (image['path'] == IMAGE) != (IMAGE in got.values()) or (image['path'] == IMAGE) != ('executable_sha256' in image):
        return f'path {image["path"]}'
    for cpu in CPUS:
        out = subprocess.run([*QEMU, '-cpu', cpu, exe], capture_output=True, text=True)
        if (out.returncode, out.stdout) != (0, plain.stdout):
            return f'{cpu}: output {out.returncode}:\n{out.stdout}instead of\n{plain.stdout}'
    return None


def main():
    native, lean, *names = sys.argv[1:]
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        names = names or list(CASES)
        pool = concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS', '6')))
        for name, why in zip(names, pool.map(lambda name: run(native, lean, name, tmp), names)):
            if why:
                failed += 1
                print(f'FAIL {name}: {why}', flush=True)
    print(f'{len(names)} programs, {failed} failures')
    sys.exit(1 if failed else 0)


main()
