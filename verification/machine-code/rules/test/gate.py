"""The search on programs that try to deceive it, and on some that it should read. After `lake build gate`:
python3 test/gate.py .lake/build/bin/gate "$(lake env which lean)" "$(lake env lean --print-prefix)" [CASE...]
"""
import subprocess, sys, tempfile

F = 'def f (xs : Array UInt32) : Array UInt32 := xs.filter '


def accepted(name):
    return f'accepted {name} [propext, Classical.choice, Quot.sound]'


def refused(why):
    return f'refused: {why}'


# The program, and the exact answer about its function `f`.
CASES = {
    'plain': (F + '(fun x => x % 3 == 0)',
        accepted('emit_u32_ATErv3_0_v')),
    'false_axiom': ('axiom a : (3 : UInt32) = 5\ndef good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good',
        refused('a is not a definition')),
    'false_theorem': ('import Lean\nopen Lean Elab Tactic\nset_option debug.skipKernelTC true in\ntheorem a : (3 : UInt32) = 5 := by\n'
                      '  run_tac do (← getMainGoal).assign (mkConst ``True.intro)\n'
                      'def good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good',
        refused("(kernel) declaration type mismatch, 'a' has type\n  True\nbut it is expected to have type\n  3 = 5")),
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
        refused('f has implemented_by: compiled code that is not the definition')),
    'implemented_by_step': ('def bad (x : UInt32) : Bool := x % 5 == 0\n@[implemented_by bad] def step (x : UInt32) : Bool := x % 3 == 0\n' + F + 'step',
        refused('step has implemented_by: compiled code that is not the definition')),
    'implemented_by_other': ('def bad (x : UInt32) : Bool := x % 5 == 0\n@[implemented_by bad] def g (x : UInt32) : Bool := x % 3 == 0\n' + F + '(fun x => x % 3 == 0)',
        accepted('emit_u32_ATErv3_0_v')),
    'extern': ('@[extern "other_step"] def step (x : UInt32) : Bool := x % 3 == 0\n' + F + 'step',
        refused('step has extern: compiled code that is not the definition')),
    'csimp': ('def step (x : UInt32) : Bool := x % 3 == 0\ndef other (x : UInt32) : Bool := !(x % 3 != 0)\n'
              '@[csimp] theorem same : @step = @other := by funext x; simp [step, other, bne]\n' + F + 'step',
        refused('step has csimp: compiled code that is not the definition')),
    'csimp_toolchain': ('def other {α : Type u} (p : α → Bool) (xs : Array α) (a : Nat := 0) (b : Nat := xs.size) : Array α := Array.filter p xs a b\n'
                        '@[csimp] theorem same : @Array.filter = @other := rfl\n' + F + '(fun x => x % 3 == 0)',
        refused('Array.filter has csimp: compiled code that is not the definition')),
    'unsafe_rec': ('unsafe def step._unsafe_rec (x : UInt32) : Bool := x % 5 == 0\ndef step (x : UInt32) : Bool := x % 3 == 0\n' + F + 'step',
        refused('step has code of its own, step._unsafe_rec: compiled code that is not the definition')),
    'compiler_pass': ('import Lean\nopen Lean.Compiler.LCNF\n@[cpass] meta def pass : PassInstaller := { phase := .base, install := pure }\n' + F + '(fun x => x % 3 == 0)',
        refused('the module has entries for Lean.Compiler.LCNF.passManagerExt, which may change compiled code')),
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
    source, _ = case
    with tempfile.TemporaryDirectory() as tmp:
        with open(f'{tmp}/Main.lean', 'w') as f:
            f.write(source + '\n')
        made = subprocess.run([lean, '-o', f'{tmp}/Main.olean', 'Main.lean'], cwd=tmp, capture_output=True, text=True)
        if made.returncode:
            return f'the source is wrong: {made.stdout}{made.stderr}'
        out = subprocess.run([gate, sysroot, f'{tmp}/Main.olean', 'f'], capture_output=True, text=True)
    if out.returncode or out.stderr:
        return f'exit code {out.returncode}: {out.stdout}{out.stderr}'
    return out.stdout.removesuffix('\n')


def main():
    gate, lean, sysroot, *names = sys.argv[1:]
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
