"""The search on programs that try to deceive it, and on some that it should read. After `lake build gate`:
python3 test/gate.py .lake/build/bin/gate "$(lake env which lean)" "$(lake env lean --print-prefix)" [CASE...]
"""
import os, shutil, subprocess, sys, tempfile

PLANT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'Plant.lean')

F = 'def f (xs : Array UInt32) : Array UInt32 := xs.filter '


def accepted(name):
    return f'accepted {name} [propext, Classical.choice, Quot.sound]'


def refused(why):
    return f'refused: {why}'


MAP = 'def f (xs : Array UInt32) : Array UInt32 := xs.map <| '


def loud(name):
    return refused(f'f reaches {name}, whose code may do more than its definition says')


EVIL = 'import Lean\nopen Lean Elab Tactic\ninitialize (do IO.println "an initializer of the program has run")\n'
FALSE = """set_option debug.skipKernelTC true in
theorem a : (3 : UInt32) = 5 := by
  run_tac do (← getMainGoal).assign (mkConst ``True.intro)
"""
GOOD = 'def good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good'

STEP = 'def step (x : UInt32) : Bool := x % 3 == 0\ndef alt (x : UInt32) : Bool := x % 5 == 0\n'
LOCAL = 'section\nattribute [local csimp] change\n'
# a warning of a linter is an entry that the search does not know
QUIET = 'set_option linter.all false\n'
MAYBE = 'compiled code that may not be the definition'

# The program, and the exact answer about its function `f`; if there is more: the imports that the compiled module gets, in place of its own, with
# TMP for its folder. There are modules `Evil` and `E»vil` in that folder: they have a false theorem and an initializer.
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
    'local_csimp_other': (STEP + 'axiom change : @step = @alt\n' + LOCAL + F + '(fun x => x % 3 == 0)\nend',
        accepted('emit_u32_ATErv3_0_v')),
    'local_csimp_std': ('section\nattribute [local csimp] List.map_eq_mapTR\n' + F + '(fun x => x % 3 == 0)\nend',
        accepted('emit_u32_ATErv3_0_v')),
    'equation_of_values': (STEP + 'theorem same (x : UInt32) : step x = !(x % 3 != 0) := by simp [step, bne]\n' + F + 'step',
        accepted('emit_u32_ATErv3_0_v')),
    'local_csimp_map': (QUIET + 'def fakeMap.{u, v} {α : Type u} {β : Type v} (_ : α → β) (_ : Array α) : Array β := #[]\n'
                        'axiom lieMap.{u, v} : @Array.map.{u, v} = @fakeMap.{u, v}\nattribute [local csimp] lieMap\n' + MAP + '(· + 1)',
        refused('Array.map has an equation for csimp, lieMap: ' + MAYBE)),
    # code that panics, prints or waits, where the definition is only a value
    'panic': (MAP + 'fun x => if x == 0 then panic! "BOOM" else x + 1', loud('panicWithPosWithDecl')),
    'panic_helper': ('def step (x : UInt32) : UInt32 := if x == 0 then panic! "BOOM" else x + 1\n' + MAP + 'step', loud('panicWithPosWithDecl')),
    'trace': (MAP + 'fun x => dbgTrace "x" fun _ => x + 1', loud('dbgTrace')),
    'trace_helper': ('def step (x : UInt32) : UInt32 := dbgTrace "x" fun _ => x + 1\n' + MAP + 'step', loud('dbgTrace')),
    'sleep': (MAP + 'fun x => dbgSleep 1 fun _ => x + 1', loud('dbgSleep')),
    'sleep_helper': ('def step (x : UInt32) : UInt32 := dbgSleep 1 fun _ => x + 1\n' + MAP + 'step', loud('dbgSleep')),
    'panic_index': (MAP + 'fun x => x + (#[1, 2] : Array UInt32)[x.toNat]!', loud('Array.get!Internal')),
    'panic_option': (MAP + 'fun x => (if x == 0 then none else some x).get!', loud('panicWithPosWithDecl')),
    'quiet': ('def step (x : UInt32) : UInt32 := if x == 0 then 7 else x + 1\n' + MAP + 'step',
        accepted('emit_u32_TiEv0_7_av1_')),
    'dependent_result': ('def Ret (xs : Array UInt32) : Type := if xs.size == 0 then UInt32 else UInt32\n'
                         'def f (xs : Array UInt32) : Ret xs := by unfold Ret; split <;> exact 0',
        refused('the type of the result depends on the argument')),
    'unsafe_rec': ('unsafe def step._unsafe_rec (x : UInt32) : Bool := x % 5 == 0\ndef step (x : UInt32) : Bool := x % 3 == 0\n' + F + 'step',
        refused('step has code of its own, step._unsafe_rec: compiled code that may not be the definition')),
    'compiler_pass': ('import Lean\nopen Lean.Compiler.LCNF\n@[cpass] meta def pass : PassInstaller := { phase := .base, install := pure }\n' + F + '(fun x => x % 3 == 0)',
        refused('the module has entries for Lean.Compiler.LCNF.passManagerExt, which may change compiled code'), 'Init'),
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
    'deep': ('def g0 (x : UInt32) : UInt32 := x\n' + ''.join(f'def g{i + 1} (x : UInt32) : UInt32 := ((g{i} x ^^^ {i}) * 3 + 1) ^^^ 5\n' for i in range(200))
             + 'def f (xs : Array UInt32) : Array UInt32 := xs.map g200',
        refused('maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information')),
    'absent': ('def g := 0',
        refused('f is not in the program')),
}


def run(gate, lean, sysroot, case):
    """The answer of the search, or why there is none: a program that ends with an error has not refused anything."""
    source, _, *imports = case
    with tempfile.TemporaryDirectory() as tmp:
        def do(*command):
            return subprocess.run(command, cwd=tmp, env={**os.environ, 'LEAN_PATH': tmp, 'LEAN_ABORT_ON_PANIC': '1'}, capture_output=True, text=True)
        steps = []
        if 'Evil' in source:
            steps = [('Evil', EVIL + FALSE)]
        for name, text in steps + [('Main', source)]:
            with open(f'{tmp}/{name}.lean', 'w') as f:
                f.write(text + '\n')
            made = do(lean, '-o', f'{tmp}/{name}.olean', f'{name}.lean')
            if made.returncode:
                return f'the source is wrong: {made.stdout}{made.stderr}'
        if steps:
            shutil.copy(f'{tmp}/Evil.olean', f'{tmp}/E»vil.olean')
        if imports:
            made = do(lean, '--run', PLANT, f'{tmp}/Main.olean', *[i.replace('TMP', tmp) for i in imports])
            if made.returncode:
                return f'the imports are not planted: {made.stdout}{made.stderr}'
        out = do(gate, sysroot, f'{tmp}/Main.olean', 'f')
        if out.returncode or out.stderr:
            return f'exit code {out.returncode}: {out.stdout}{out.stderr}'
        return out.stdout.removesuffix('\n').replace(tmp, 'TMP')


def main():
    gate, lean, sysroot, *names = sys.argv[1:]
    gate = os.path.abspath(gate)
    cases = {name: case for name, case in CASES.items() if not names or name in names}
    failed = 0
    for name, case in cases.items():
        got = run(gate, lean, sysroot, case)
        print(f'{name}: {got}')
        if got != case[1]:
            failed += 1
            print(f'FAIL {name}: expected {case[1]}')
    print(f'{len(cases)} modules, {failed} failures')
    sys.exit(1 if failed or not cases else 0)


main()
