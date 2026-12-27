"""The search on programs that try to deceive it, and on some that it should read; `Public.lean` has the test that there is no other way to an
acceptance. After `lake build gate`:
python3 test/gate.py .lake/build/bin/gate "$(lake env which lean)" "$(lake env lean --print-prefix)" [CASE...]
"""
import os, resource, shutil, subprocess, sys, tempfile

PLANT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'Plant.lean')

F = 'def f (xs : Array UInt32) : Array UInt32 := xs.filter '


def accepted(name):
    return f'accepted {name} [propext, Classical.choice, Quot.sound]'


def refused(why):
    return f'refused: {why}'


EVIL = 'import Lean\nopen Lean Elab Tactic\ninitialize (do IO.println "an initializer of the program has run")\n'
FALSE = """set_option debug.skipKernelTC true in
theorem a : (3 : UInt32) = 5 := by
  run_tac do (← getMainGoal).assign (mkConst ``True.intro)
"""
GOOD = 'def good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good'

STEP = 'def step (x : UInt32) : Bool := x % 3 == 0\ndef alt (x : UInt32) : Bool := x % 5 == 0\n'
# the same, with a name for the equation that looks like something else
NAMED = 'def dummy : Nat := 0\naxiom dummy._unsafe_rec : '
LOCAL_NAMED = 'attribute [local csimp] dummy._unsafe_rec\n'
LOCAL = 'section\nattribute [local csimp] change\n'
# a warning of a linter is an entry that the search does not know
QUIET = 'set_option linter.all false\n'
MAYBE = 'compiled code that may not be the definition'

MAP = 'def f (xs : Array UInt32) : Array UInt32 := xs.map fun x => '


EMPTY = '(Array.mkEmpty (α := UInt32) '
# after this line: another module, whose compiled code the program gets
OTHER = '\n-- other code\n'


# 48 times this one are more than the kernel's limit of time, and each has the whole limit
def long(steps):
    return 'def g0 (x : UInt32) : UInt32 := x\n' + ''.join(f'def g{i + 1} (x : UInt32) : UInt32 := ((g{i} x ^^^ {i}) * 3 + 1) ^^^ 5\n' for i in range(steps))


def loud(*names):
    return refused(f'the compiled code calls {", ".join(names)}: a call that may have an effect')


PANIC = loud('mkPanicMessageWithDecl', 'panicCore')

JOIN = '@[noinline] def h (x : UInt32) : UInt32 := let y := if x > 3 then x + 1 else x * 2; (y ^^^ 5) + y\n'
# a call of a closure that the compiler does not see through, and a function with an effect to make one of
APP = '@[noinline] def app (g : UInt32 → UInt32) (x : UInt32) : UInt32 := g x\n'
TRACE = '@[noinline] def h (x : UInt32) : UInt32 := dbgTrace "x" fun _ => x + 1\n'
STILL = '@[noinline] def h (x : UInt32) : UInt32 := x + 1\n'
IN_PAIR = '@[noinline] def c : (UInt32 → UInt32) × UInt32 := (h, 5)\n' + MAP + 'c.1 x'
IN_ARRAY = '@[noinline] def fs : Array (UInt32 → UInt32) := #[h]\ntheorem one : (0 : USize).toNat < fs.size := by simp [fs]\n' + MAP + '(fs.uget 0 one) x'
IN_RESULT = '@[noinline] def pick (n : UInt32) : (UInt32 → UInt32) × UInt32 := (h, n + 1)\n' + MAP + '(pick x).1 x'

# The functions of a case that asks about more than `f`, all in one call.
ASKED = {'budget': ['f'] * 48 + ['g']}

def nested(body, depth):
    """A map, a filter and a sum with `body` in the place of its own `A`, again and again."""
    e = 'x'
    for _ in range(depth):
        e = '(' + body.replace('A', e) + ')'
    return f'''set_option maxRecDepth 100000
def f (xs : Array UInt32) : Array UInt32 := xs.map fun x => {e}
def h (xs : Array UInt32) : Array UInt32 := xs.filter fun x => {e} == 0
def k (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s + {e}) 0'''


def named(letters, numbers, depth):
    """The names of these three, where `body` has these letters before its `A` and these numbers behind it."""
    g = letters * depth + 'v' + numbers * depth
    return [f'emit_u32_T{g}', f'emit_u32_ATE{g}0_v', f'total_u32_u32_0_a0_{g}']


def both(names):
    return '\n'.join(map(accepted, names))


def planless(names, x86=lambda n: refused(f'the plan is too large: {n}')):
    """The search accepts, and the planner refuses: the plan would be too large. `x86`: the answer for a name on that CPU, if it is another."""
    return {'rules': both(names), 'arm64': '\n'.join(refused(f'the plan is too large: {n}') for n in names), 'x86-64': '\n'.join(map(x86, names))}


def crowded(name):
    """The kernels are below the limit, and each needs more registers than there are (`x86-64/plans/test/Wrong/Sizes.lean`)."""
    return f'no plan: {name}'


LARGE = 'is too large: its term has more than 400 parts'
WHOLE = '\n'.join(refused(f'{what} that {LARGE}') for what in ['a map with a body', 'a filter with a test', 'a loop'])
DEEP = '\n'.join([refused('nested too deep for the search')] * 3)
# A rule for `/` or `%` uses its operand more than once, and so does a product with itself; the last one has the copies in the kernel only.
# On x86-64 every element has a slot of 64 bits: a quotient by 3 is one product there and uses its operand once, and a rest by 1000 uses it
# twice. So `div` grows by eight parts with every level, `mod` and `mix` double: four levels have 211 and 453 parts, far below the limit.
DIV, MOD, MUL, MIX = 'A / 3 + 1', 'A % 1000 + 1', 'A * 3 + 1', '(A / 3 * 5 + 1) % 1000'
TWICE, ELSE = 'let y := A; y * y + 1', 'if x > 7 && x != 77 then x ^^^ 5 else A + 1'
NESTED = {
    'div_4': (nested(DIV, 4), planless(named('ad', '3_1_', 4), accepted)),
    'div_16': (nested(DIV, 16), planless(named('ad', '3_1_', 16), accepted)),
    'div_64': (nested(DIV, 64), planless(named('ad', '3_1_', 64), accepted)),
    'div_256': (nested(DIV, 256), DEEP),
    'mod_4': (nested(MOD, 4), planless(named('ar', '1000_1_', 4), accepted)),
    'mod_16': (nested(MOD, 16), planless(named('ar', '1000_1_', 16))),
    'mod_64': (nested(MOD, 64), planless(named('ar', '1000_1_', 64))),
    'mod_256': (nested(MOD, 256), DEEP),
    'mul_4': (nested(MUL, 4), both(named('am', '3_1_', 4))),
    'mul_16': (nested(MUL, 16), both(named('am', '3_1_', 16))),
    'mul_64': (nested(MUL, 64), both(named('am', '3_1_', 64))),
    'mul_256': (nested(MUL, 256), DEEP),
    'mix_4': (nested(MIX, 4), planless(named('ramd', '3_5_1_1000_', 4), accepted)),
    'mix_16': (nested(MIX, 16), planless(named('ramd', '3_5_1_1000_', 16))),
    'mix_64': (nested(MIX, 64), WHOLE),
    'mix_256': (nested(MIX, 256), DEEP),
    'twice_16': (nested(TWICE, 16), WHOLE),
    'twice_64': (nested(TWICE, 64), WHOLE),
    'else_16': (nested(ELSE, 16), planless(['total_u32_u32_0_a0_' + 'iAL7_vCEv77_xv5_a' * 16 + 'v' + '1_' * 16], crowded)),
}
ASKED |= {name: ['f', 'h', 'k'] for name in NESTED}
ASKED['else_16'] = ['k']

# The term is below the limit of the search, and its kernel is not: with 12,200 parts the choice of registers took a minute for these two.
WIDE = ''.join(f'if {" && ".join(f"x > {i}" for i in range(n + 1, n + 7))} then x + {m} else ' for n, m in [(0, 7), (100, 9)])
WIDE += '(' + ' + ('.join(f'(x ^^^ {i})' for i in range(1, 83)) + ')' * 82
WIDE_NAME = 'total_u32_u32_0_a0_' + ''.join('i' + 'A' * 5 + ''.join(f'L{i}_v' for i in range(n + 1, n + 7)) + f'av{m}_' for n, m in [(0, 7), (100, 9)])
WIDE_NAME += ''.join(f'axv{i}_' for i in range(1, 82)) + 'xv82_'
NESTED['kernel'] = ('\n'.join(f'def {f} (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s + ({WIDE})) 0' for f in 'fg'), planless([WIDE_NAME] * 2, crowded))
ASKED['kernel'] = ['f', 'g']
# The reason is the size, not that the loop is no sum.
NESTED['twice_xor'] = (nested(TWICE, 9).replace('s + ', 's ^^^ '), WHOLE)
ASKED['twice_xor'] = ['f', 'h', 'k']

# The program, and the exact answer about its function `f`; if there is more: the imports that the compiled module gets, in place of its own, with
# TMP for its folder. If the planner has another answer than the search, one for each: `planless`. There are modules `Evil` and `E»vil` in that folder: they have a false theorem and an initializer.
CASES = {
    'plain': (F + '(fun x => x % 3 == 0)',
        accepted('emit_u32_ATErv3_0_v')),
    'false_axiom': ('axiom a : (3 : UInt32) = 5\ndef good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good',
        refused('a is not a definition')),
    'false_theorem': ('import Lean\nopen Lean Elab Tactic\n' + FALSE + GOOD,
        refused("(kernel) declaration type mismatch, 'a' has type\n  True\nbut it is expected to have type\n  3 = 5"), 'Init'),
    'unsafe': ('unsafe ' + F + '(fun x => x % 3 == 0)',
        refused('f is unsafe or partial')),
    'spec_name': ('def Entry.emit (xs : Array UInt32) : Array UInt32 := xs\ndef f := Entry.emit',
        refused('Entry.emit has the name of another function')),
    'opaque': ('opaque f : Array UInt32 → Array UInt32',
        refused('f is not a definition')),
    'sum': ('def f (xs : Array UInt8) : UInt64 := xs.foldl (fun s x => s + x.toUInt64) 7',
        accepted('total_u8_u64_7_a0_v')),
    'sum_wrong': ('def f (xs : Array UInt8) : UInt64 := xs.foldl (fun s x => s + x.toUInt64 * s) 7',
        refused('a loop that uses its variable twice')),
    'sum_name': ('def Entry.total (xs : Array UInt32) : UInt32 := xs.sum\ndef f := Entry.total',
        refused('Entry.total has the name of another function')),
    'max': ('def f (xs : Array UInt32) : UInt32 := xs.foldl max 0',
        accepted('join_max_u32_u32_0_v')),
    'max_wrong': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun a x => if x > a then a else x) 9 + 1',
        refused('not a loop over the whole array that adds')),
    'xor_axiom': ('axiom a : (3 : UInt32) = 5\ndef f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s ^^^ x * (Eq.mp (congrArg (fun _ => UInt32) a) 3)) 0',
        refused('a is not a definition')),
    'joined_name': ('def Entry.joined (xs : Array UInt32) : UInt32 := xs.foldl max 0\ndef f := Entry.joined',
        refused('Entry.joined has the name of another function')),
    'other_type': ('def f (xs : Array UInt64) : Array UInt64 := xs.filter (fun x => x % 3 == 0)',
        refused('elements that are not in the array itself')),
    'u8': ('def f (xs : Array UInt8) : Array UInt8 := xs.map (fun x => x * 200 + 100)',
        accepted('emit_u32_Tnamv200_100_255_')),
    'mixed': ('def f (xs : Array UInt32) : Array UInt8 := (xs.filter (· > 3)).map (fun x => (x.toUInt16 / 3).toUInt8)',
        accepted('emit_u32_ATL3_vndnv65535_3_255_')),
    'mixed_and': ('def f (xs : Array UInt32) : Array UInt8 := (xs.filter (· > 3)).map (fun x => x.toUInt8 &&& 7)',
        accepted('emit_u32_ATL3_vnnv255_7_')),
    'mixed_axiom': ('axiom a : (3 : UInt8) = 5\ndef f (xs : Array UInt32) : Array UInt8 := xs.map fun x => x.toUInt8 % (Eq.mp (congrArg (fun _ => UInt8) a) 3)',
        refused('a is not a definition')),
    'mixed_name': ('def Entry.Sends (xs : Array UInt32) : Array UInt8 := xs.map (·.toUInt8)\ndef f := Entry.Sends',
        refused('Entry.Sends has the name of another function')),
    'nothing_kept': (F + '(fun _ => false)',
        accepted('emit_u32_ATFv')),
    'nothing_kept_u8': ('def f (xs : Array UInt8) : Array UInt8 := xs.filter (fun x => x.toUInt32 > 300)',
        accepted('emit_u32_ATL300_vv')),
    'kept_u16': ('def f (xs : Array UInt16) : Array UInt16 := xs.filter (fun x => x.toUInt32 > 300)',
        accepted('emit_u32_ATL300_vv')),
    'number': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s _ => s + 1) 0',
        accepted('total_u32_u32_0_a0_1_')),
    'no_bits': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s + (x ^^^ x)) 0',
        accepted('total_u32_u32_0_a0_xvv')),
    'nat_land': (MAP + '(x.toNat &&& 1000).toUInt32',
        accepted('emit_u32_Tnv1000_')),
    'least': ('def f (xs : Array UInt32) : UInt32 := xs.foldl min 0',
        accepted('join_min_u32_u32_0_v')),
    'two_values': ('def f (xs : Array UInt8) : UInt32 := xs.foldl (fun s x => if 9 < s && x.toUInt32 % 34 == 3 then 9 else s) 4294967295',
        accepted('join_min_u8_u32_4294967295_iErv34_3_9_4294967295_')),
    'low_bit': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s ||| (x &&& 1)) 0',
        accepted('join_or_u32_u32_0_nv1_')),
    'low_bit_xor': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s ^^^ (x &&& 1)) 0',
        accepted('join_xor_u32_u32_0_nv1_')),
    # compiled code that is not the definition
    'implemented_by': ('def bad (xs : Array UInt32) : Array UInt32 := xs.map (· + 1)\n@[implemented_by bad] ' + F + '(fun x => x % 3 == 0)',
        refused('f has implemented_by: compiled code that may not be the definition')),
    'implemented_by_step': ('def bad (x : UInt32) : Bool := x % 5 == 0\n@[implemented_by bad] def step (x : UInt32) : Bool := x % 3 == 0\n' + F + 'step',
        refused('step has implemented_by: compiled code that may not be the definition')),
    'implemented_by_other': ('def bad (x : UInt32) : Bool := x % 5 == 0\n@[implemented_by bad] def g (x : UInt32) : Bool := x % 3 == 0\n' + F + '(fun x => x % 3 == 0)',
        accepted('emit_u32_ATErv3_0_v')),
    'extern': ('@[extern "other_step"] def step (x : UInt32) : Bool := x % 3 == 0\n' + F + 'step',
        refused('step has extern: compiled code that may not be the definition')),
    'csimp': ('def step (x : UInt32) : Bool := x % 3 == 0\ndef other (x : UInt32) : Bool := !(x % 3 != 0)\n'
              '@[csimp] theorem same : @step = @other := by funext x; simp [step, other, bne]\n' + F + 'step',
        refused('step has csimp: compiled code that may not be the definition')),
    'csimp_toolchain': ('def other {α : Type u} (p : α → Bool) (xs : Array α) (a : Nat := 0) (b : Nat := xs.size) : Array α := Array.filter p xs a b\n'
                        '@[csimp] theorem same : @Array.filter = @other := rfl\n' + F + '(fun x => x % 3 == 0)',
        refused('Array.filter has csimp: compiled code that may not be the definition')),
    # a local csimp leaves no entry in the file: an equation that could be one is enough
    'local_csimp_axiom': (STEP + 'axiom change : @step = @alt\n' + LOCAL + F + 'step\nend',
        refused('step has an equation for csimp, change: ' + MAYBE)),
    'local_csimp_sorry': (STEP + 'theorem change : @step = @alt := sorry\n' + LOCAL + F + 'step\nend',
        refused('step has an equation for csimp, change: ' + MAYBE)),
    'local_csimp_helper': ('def rest (x : UInt32) : UInt32 := x % 3\ndef other (x : UInt32) : UInt32 := x % 5\naxiom change : @rest = @other\n'
                           'def step (x : UInt32) : Bool := rest x == 0\n' + LOCAL + '@[inline] def again := step\n' + F + 'again\nend',
        refused('rest has an equation for csimp, change: ' + MAYBE)),
    'local_csimp_itself': ('def f0 (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 5 == 0)\n' + F + '(fun x => x % 3 == 0)\n'
                           'axiom change : @f = @f0\n' + LOCAL + 'def g := f\nend',
        refused('f has an equation for csimp, change: ' + MAYBE)),
    'local_csimp_toolchain': (QUIET + 'def other {α : Type u} (p : α → Bool) (xs : Array α) (a : Nat := 0) (b : Nat := xs.size) : Array α := #[]\n'
                              'axiom change : @Array.filter.{u} = @other.{u}\n' + LOCAL + F + '(fun x => x % 3 == 0)\nend',
        refused('Array.filter has an equation for csimp, change: ' + MAYBE)),
    'local_csimp_size': (QUIET + 'def other {α : Type u} (xs : Array α) : Nat := 0\naxiom change : @Array.size.{u} = @other.{u}\n'
                         + LOCAL + F + '(fun x => x % 3 == 0)\nend',
        refused('Array.size has an equation for csimp, change: ' + MAYBE)),
    'local_csimp_private': (STEP + 'namespace A.B\nprivate axiom change : @step = @alt\n' + LOCAL + 'def _root_.f (xs : Array UInt32) : Array UInt32 := xs.filter step\nend\nend A.B',
        refused('step has an equation for csimp, _private.Main.0.A.B.change: ' + MAYBE)),
    'local_csimp_definition': (QUIET + STEP + 'axiom change1 : @step = @alt\nnoncomputable def change : @step = @alt := change1\n' + LOCAL + F + 'step\nend',
        refused('step has an equation for csimp, change: ' + MAYBE)),
    'scoped_csimp': (STEP + 'namespace A\naxiom change : @step = @alt\nattribute [scoped csimp] change\nend A\nopen A in\n' + F + 'step',
        refused('step has csimp: ' + MAYBE)),
    # a name is no reason to skip the check of the type
    'local_csimp_named': (STEP + NAMED + '@step = @alt\n' + LOCAL_NAMED + F + 'step',
        refused('step has an equation for csimp, dummy._unsafe_rec: ' + MAYBE)),
    'local_csimp_named_toolchain': (QUIET + 'def other {α : Type u} (p : α → Bool) (xs : Array α) (a : Nat := 0) (b : Nat := xs.size) : Array α := xs\n'
                                    + NAMED + '@Array.filter.{u} = @other.{u}\n' + LOCAL_NAMED + F + '(fun x => x % 3 == 0)',
        refused('Array.filter has an equation for csimp, dummy._unsafe_rec: ' + MAYBE)),
    # nothing in the module says why its code is another one
    'code_other': (F + '(fun x => x % 3 == 0)' + OTHER + F + '(fun x => x % 5 == 0)',
        refused('f has other compiled code than its definition alone'), 'Init', 'code:TMP/Other.olean'),
    'code_other_constant': (MAP + 'x + #[1, 2].size.toUInt32' + OTHER + MAP + 'x + #[1, 2, 3].size.toUInt32',
        refused('f has other compiled code than its definition alone'), 'Init', 'code:TMP/Other.olean'),
    'code_same': (F + '(fun x => x % 3 == 0)' + OTHER + 'def z (xs : Array UInt32) : Array UInt32 := xs.filter (· > 1)\n' + F + '(fun y => y % 3 == 0)',
        accepted('emit_u32_ATErv3_0_v'), 'Init', 'code:TMP/Other.olean'),
    'code_twice': ('@[noinline] def step (x : UInt32) : UInt32 := x + 1\n@[noinline] def app (g : UInt32 → UInt32) (x : UInt32) : UInt32 := g x\n'
                   'def step._boxed (x : UInt32) : UInt32 := x + 2\ndef f (xs : Array UInt32) : Array UInt32 := xs.map (app step)',
        refused('step._boxed has two codes')),
    # only who frees a parameter differs: of a function, and of a join point in it
    'code_borrow': (JOIN + MAP + 'h x',
        refused('f has other compiled code than its definition alone'), 'Init', 'borrow:h'),
    'code_borrow_join': (JOIN + MAP + 'h x',
        refused('f has other compiled code than its definition alone'), 'Init', 'borrow_join:h'),
    'code_borrow_same': (JOIN + MAP + 'h x',
        accepted('emit_u32_TaxiL3_vav1_mv2_5_iL3_vav1_mv2_')),
    # marks that shape the code and do not change what it computes
    'code_marks': ('@[noinline] def a (x : UInt32) := x + 1\n@[macro_inline] def b (x y : UInt32) := if x > 3 then y else x\n@[specialize] def c (g : UInt32 → UInt32) (x : UInt32) := g (g x)\n'
                   '@[reducible] def W := UInt32\ninstance : Inhabited W := ⟨(7 : UInt32)⟩\n@[irreducible] def d (x : UInt32) := x * 11\n'
                   'def e : UInt32 → UInt32 | 3 => 1 | x => x\n' + MAP + 'e (b (a x) (c d x + (default : W)))',
        accepted('emit_u32_TiEiL3_av1_ammv11_11_7_av1_3_1_iL3_av1_ammv11_11_7_av1_')),
    'local_csimp_other': (STEP + 'axiom change : @step = @alt\n' + LOCAL + F + '(fun x => x % 3 == 0)\nend',
        accepted('emit_u32_ATErv3_0_v')),
    'local_csimp_std': ('section\nattribute [local csimp] List.map_eq_mapTR\n' + F + '(fun x => x % 3 == 0)\nend',
        accepted('emit_u32_ATErv3_0_v')),
    'equation_of_values': (STEP + 'theorem same (x : UInt32) : step x = !(x % 3 != 0) := by simp [step, bne]\n' + F + 'step',
        accepted('emit_u32_ATErv3_0_v')),
    'unsafe_rec': ('unsafe def step._unsafe_rec (x : UInt32) : Bool := x % 5 == 0\ndef step (x : UInt32) : Bool := x % 3 == 0\n' + F + 'step',
        refused('step has code of its own, step._unsafe_rec: compiled code that may not be the definition')),
    'compiler_pass': ('import Lean\nopen Lean.Compiler.LCNF\n@[cpass] meta def pass : PassInstaller := { phase := .base, install := pure }\n' + F + '(fun x => x % 3 == 0)',
        refused('the module has entries for Lean.Compiler.LCNF.passManagerExt, which may change compiled code'), 'Init'),
    # code with an effect: the kernel sees only the value
    'panic': (MAP + 'if x > 3 then panic! "no" else x',
        PANIC),
    'panic_position': (MAP + 'if x > 3 then panicWithPos "M" 1 2 "no" else x',
        loud('mkPanicMessage', 'panicCore')),
    'panic_unreachable': (MAP + 'if x > 3 then unreachable! else x',
        PANIC),
    'panic_assert': (MAP + 'assert! x > 3; x',
        PANIC),
    'panic_constant': ('def c : UInt32 := panic! "no"\n' + MAP + 'x + c',
        PANIC),
    'panic_helper': ('def h (x : UInt32) : UInt32 := if x > 3 then panic! "no" else x\n@[noinline] def h2 (x : UInt32) : UInt32 := h x + 1\n' + MAP + 'h2 x',
        PANIC),
    'panic_array': (MAP + 'x + (#[1, 2] : Array UInt32)[5]!',
        loud('Array.get!InternalBorrowed')),
    'panic_list': (MAP + 'x + ([] : List UInt32).head!',
        loud('List.head!._redArg')),
    'panic_option': (MAP + 'x + (none : Option UInt32).get!',
        PANIC),
    'trace': (MAP + 'dbgTrace "x" fun _ => x + 1',
        loud('dbgTrace')),
    'trace_syntax': (MAP + 'dbg_trace "x"; x + 1',
        loud('dbgTrace')),
    'trace_value': (MAP + 'dbgTraceVal (x + 1)',
        loud('Nat.reprFast', 'dbgTrace')),
    'trace_shared': ('def f (xs : Array UInt32) : Array UInt32 := (dbgTraceIfShared "shared" xs).map (· + 1)',
        loud('dbgTraceIfShared')),
    'trace_stack': (MAP + 'dbgStackTrace fun _ => x + 1',
        loud('dbgStackTrace')),
    'trace_stack_if': (MAP + 'dbgStackTraceIf (x > 3) fun _ => x + 1',
        loud('dbgStackTraceIf._redArg')),
    'trace_outside': ('def f (xs : Array UInt32) : Array UInt32 := dbgTrace "x" fun _ => xs.map (· + 1)',
        loud('dbgTrace')),
    'trace_test': (F + '(fun x => dbgTrace "x" fun _ => x > 3)',
        loud('dbgTrace')),
    'trace_sum': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => dbgTrace "x" fun _ => s + x) 7',
        loud('dbgTrace')),
    'trace_start': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s + x) (dbgTrace "x" fun _ => 7)',
        loud('dbgTrace')),
    'trace_max': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => dbgTrace "x" fun _ => max s x) 0',
        loud('dbgTrace')),
    'trace_mixed': ('def f (xs : Array UInt8) : Array UInt32 := xs.map fun x => dbgTrace "x" fun _ => x.toUInt32',
        loud('dbgTrace')),
    'sleep': (MAP + 'dbgSleep 1 fun _ => x + 1',
        loud('dbgSleep')),
    'task': (MAP + '(Task.spawn fun _ => x + 1).get',
        loud('Task.spawn', 'Task.get')),
    'linear': ('def f (xs : Array UInt32) : Array UInt32 := xs.markLinear.map (· + 1)',
        loud('Array.markLinear')),
    'io_unsafe': ('unsafe def say (x : UInt32) : UInt32 := unsafeBaseIO do\n  let _ ← (IO.println "x").toBaseIO\n  return x\n@[implemented_by say] def h (x : UInt32) : UInt32 := x\n' + MAP + 'h x',
        refused('h has implemented_by: ' + MAYBE)),
    'address_unsafe': ('unsafe def f (xs : Array UInt32) : Array UInt32 := xs.map fun x => x + (ptrAddrUnsafe xs).toUInt32',
        refused('f is unsafe or partial')),
    'no_code': ('noncomputable ' + MAP + 'x + 1',
        refused('f has no compiled code')),
    # a call of a closure: what it runs is known from where the closure is made
    'closure': (APP + TRACE + MAP + 'app h x',
        loud('dbgTrace')),
    'closure_still': (APP + STILL + MAP + 'app h x',
        accepted('emit_u32_Tav1_')),
    'closure_partial': (APP + '@[noinline] def h (a x : UInt32) : UInt32 := dbgTrace "x" fun _ => a + x\n' + MAP + 'app (h x) x',
        loud('dbgTrace')),
    'closure_more_arguments': ('@[noinline] def app (g : UInt32 → UInt32 → UInt32) (x : UInt32) : UInt32 → UInt32 := g x\n@[noinline] def app2 (g : UInt32 → UInt32) (x : UInt32) : UInt32 := g x\n'
                               '@[noinline] def h (a x : UInt32) : UInt32 := dbgTrace "x" fun _ => a + x\n' + MAP + 'app2 (app h x) x',
        loud('dbgTrace')),
    'closure_toolchain': ('@[noinline] def app (g : (Unit → UInt32) → UInt32) (x : UInt32) : UInt32 := g fun _ => x + 1\n' + MAP + 'app (dbgTrace "x") x',
        loud('dbgTrace._boxed')),
    'closure_constant': (TRACE + IN_PAIR,
        loud('dbgTrace')),
    'closure_constant_still': (STILL + IN_PAIR,
        accepted('emit_u32_Tav1_')),
    'closure_array': (TRACE + IN_ARRAY,
        loud('dbgTrace')),
    'closure_array_still': (STILL + IN_ARRAY,
        accepted('emit_u32_Tav1_')),
    'closure_result': (TRACE + IN_RESULT,
        loud('dbgTrace')),
    'closure_result_still': (STILL + IN_RESULT,
        accepted('emit_u32_Tav1_')),
    'closure_parameter': ('def f (g : UInt32 → UInt32) (xs : Array UInt32) : Array UInt32 := xs.map g',
        refused('not a function on an array of words')),
    'closure_parameter_array': ('def f (xs : Array (UInt32 → UInt32)) : UInt32 := xs.foldl (fun s g => s + g 1) 0',
        refused('not a function on an array of words')),
    # here the effect is not in the code: the compiler removes a value that is not used, and `h` is not reached
    'trace_unused': (QUIET + MAP + 'let _y := dbgTrace "x" fun _ => x + 1; x + 2',
        accepted('emit_u32_Tav2_')),
    'trace_other': ('def h (x : UInt32) : UInt32 := dbgTrace "x" fun _ => x\n' + MAP + 'x + 2',
        accepted('emit_u32_Tav2_')),
    'address': (MAP + 'withPtrAddr xs (fun _ => x + 1) (fun _ _ => rfl)',
        accepted('emit_u32_Tav1_')),
    'helper': ('@[noinline] def h (x : UInt32) : UInt32 := x + 1\n' + MAP + 'h x',
        accepted('emit_u32_Tav1_')),
    # the type of the result names the array: the search must not reduce it with a loose variable
    'type_match': ('def f (xs : Array UInt32) : (match xs.size with | 0 => UInt32 | _ => UInt32) := match xs.size with | 0 => (0 : UInt32) | _ + 1 => (0 : UInt32)',
        refused('a result whose type depends on the array')),
    'type_match_array': ('def f (xs : Array UInt32) : (match xs with | ⟨_⟩ => UInt32) := match xs with | ⟨l⟩ => ((Array.mk l).foldl (· + ·) 0 : UInt32)',
        refused('not a chain of filters and maps of the whole array')),
    'type_elements': ('def E (xs : Array UInt32) : Type := match xs.size with | 0 => UInt32 | _ => UInt32\ndef f (xs : Array UInt32) : Array (E xs) := #[]',
        refused('a result whose type depends on the array')),
    'type_let': (QUIET + 'def f (xs : Array UInt32) : let _n := xs.size; Array UInt32 := xs.map (· + 1)',
        accepted('emit_u32_Tav1_')),
    'type_family': ('def T (_ : Array UInt32) : Type := UInt32\ndef f (xs : Array UInt32) : T xs := (xs.foldl (· + ·) 0 : UInt32)',
        accepted('total_u32_u32_0_a0_v')),
    # `Array.mkEmpty` ends the program for a capacity that is no small number
    'capacity_argument': (MAP + 'x + ' + EMPTY + '(9223372036854775808 + x.toNat)).size.toUInt32',
        loud('Array.mkEmpty')),
    'capacity_large': (MAP + 'x + ' + EMPTY + '9223372036854775808).size.toUInt32',
        loud('Array.mkEmpty')),
    'capacity_branch': (MAP + 'x + ' + EMPTY + '(if x > 3 then 4 else 9223372036854775808)).size.toUInt32',
        loud('Array.mkEmpty')),
    'capacity_closure': ('@[noinline] def app (g : Nat → Array UInt32) (n : Nat) : Nat := (g n).size\n' + MAP + 'x + (app Array.mkEmpty (9223372036854775808 + x.toNat)).toUInt32',
        loud('Array.mkEmpty._boxed')),
    'capacity_small': (MAP + 'x + ' + EMPTY + '8).size.toUInt32',
        accepted('emit_u32_Tav0_')),
    # imports: a name with » is printed without quotes, and Lean makes a path from it as it is
    'import_std': ('import Std.Data.HashMap\n' + F + '(fun x => x % 3 == 0)',
        accepted('emit_u32_ATErv3_0_v')),
    'import_lean': ('import Lean\n' + F + '(fun x => x % 3 == 0)',
        refused('Lean is not a module of Init or Std')),
    'import_program': ('import Evil\n' + GOOD,
        refused('Evil is not a module of Init or Std')),
    'import_path': ('import Evil\n' + GOOD,
        refused('TMP/E»vil is not a module of Init or Std'), 'Init', 'TMP/E»vil'),
    'import_absent': (F + '(fun x => x % 3 == 0)',
        refused('Init.Evil is not a module of Init or Std'), 'Init', 'Init.Evil'),
    'module_system': ('module\n@[expose] public section\n' + F + '(fun x => x % 3 == 0)',
        refused('the program takes part in the module system')),
    # the kernel must not count to the constant
    'large_constant': ('def f (xs : Array UInt8) : UInt64 := xs.foldl (fun s x => if s ≥ x.toUInt64 * 8796093022208 && x > 51 then x.toUInt64 * 8796093022208 else s) 18446744073709551615',
        accepted('join_min_u8_u64_18446744073709551615_iL51_vmv8796093022208_18446744073709551615_')),
    'large_constant_map': ('def f (xs : Array UInt32) : Array UInt32 := xs.map (fun x => if x * 2147483648 > x + 5 then x * 2147483648 else x)',
        accepted('emit_u32_TiLav5_mv2147483648_mv2147483648_v')),
    'long_sum': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s + x / 7 + x * 3) 0',
        accepted('total_u32_u32_0_aa0_dv7_mv3_')),
    # too deep for the search: a reason, not the end of the helper
    'deep': (long(200) + 'def f (xs : Array UInt32) : Array UInt32 := xs.map g200',
        refused('nested too deep for the search')),
    'budget': (long(40) + 'def f (xs : Array UInt32) : Array UInt32 := xs.map g40\ndef g (xs : Array UInt32) : Array UInt32 := xs.map (· + 1)',
        '\n'.join([accepted('emit_u32_T' + 'xamx' * 40 + 'v' + ''.join(f'{i}_3_1_5_' for i in range(40)))] * 48 + [accepted('emit_u32_Tav1_')])),
    'absent': ('def g := 0',
        refused('f is not in the program')),
    **NESTED,
}


# Without the limit of `Rules/Size.lean` nested functions have no answer in this time. With it a call took less than 3 seconds here, and 43 for `budget`, which asks 49 times.
SECONDS, BYTES = 60, 12 << 30


def run(gate, lean, sysroot, case, decls):
    """The answer of the search, or why there is none: a program that ends with an error has not refused anything."""
    source, _, *imports = case
    with tempfile.TemporaryDirectory() as tmp:
        def do(*command):
            return subprocess.run(command, cwd=tmp, env={**os.environ, 'LEAN_PATH': tmp}, capture_output=True, text=True)
        steps = []
        source, *other = source.split(OTHER)
        if other:
            steps = [('Other', other[0])]
        if 'Evil' in source:
            steps = [('Evil', EVIL + FALSE)]
        for name, text in steps + [('Main', source)]:
            with open(f'{tmp}/{name}.lean', 'w') as f:
                f.write(text + '\n')
            made = do(lean, '-o', f'{tmp}/{name}.olean', f'{name}.lean')
            if made.returncode:
                return f'the source is wrong: {made.stdout}{made.stderr}'
        if 'Evil' in source:
            shutil.copy(f'{tmp}/Evil.olean', f'{tmp}/E»vil.olean')
        if imports:
            made = do(lean, '--run', PLANT, f'{tmp}/Main.olean', *[i.replace('TMP', tmp) for i in imports])
            if made.returncode:
                return f'the imports are not planted: {made.stdout}{made.stderr}'
        try:
            out = subprocess.run([gate, sysroot, f'{tmp}/Main.olean', *decls], cwd=tmp, env={**os.environ, 'LEAN_PATH': tmp}, capture_output=True, text=True,
                timeout=SECONDS, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (BYTES, BYTES)))
        except subprocess.TimeoutExpired:
            return f'no answer after {SECONDS} seconds'
        if out.returncode or out.stderr:
            return f'exit code {out.returncode}: {out.stdout}{out.stderr}'
        return out.stdout.removesuffix('\n').replace(tmp, 'TMP')


def main():
    gate, lean, sysroot, *names = sys.argv[1:]
    gate = os.path.abspath(gate)
    cases = {name: case for name, case in CASES.items() if not names or name in names}
    # the package of this gate: `rules`, or `plans` in the folder of its CPU
    package = os.path.normpath(os.path.join(os.path.dirname(gate), '../../..'))
    which = os.path.basename(os.path.dirname(package) if os.path.isdir(package + '/Plans') else package)
    failed = 0
    for name, case in cases.items():
        got = run(gate, lean, sysroot, case, ASKED.get(name, ['f']))
        print(f'{name}: {got}')
        want = case[1] if isinstance(case[1], str) else case[1][which]
        if got != want:
            failed += 1
            print(f'FAIL {name}: expected {want}')
    print(f'{len(cases)} modules, {failed} failures')
    sys.exit(1 if failed or not cases else 0)


main()
