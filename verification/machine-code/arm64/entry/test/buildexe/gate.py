"""`arm64-entry offer` alone, on modules that `build-exe` would not hand over: gate.py HELPER LEAN SYSROOT"""
import json, os, re, subprocess, sys, tempfile

F = 'def f (xs : Array UInt32) : Array UInt32 := xs.filter '
IMAGE = 'image'
LOSES = "LLVM's code may need fewer instructions: "
CASES = {
    'plain': (F + '(fun x => x % 3 == 0)', IMAGE),
    'false_axiom': ('axiom a : (3 : UInt32) = 5\ndef good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good',
                    'a is not a definition'),
    'false_theorem': ('import Lean\nopen Lean Elab Tactic\nset_option debug.skipKernelTC true in\ntheorem a : (3 : UInt32) = 5 := by\n'
                      '  run_tac do (← getMainGoal).assign (mkConst ``True.intro)\n'
                      'def good (x : UInt32) : Bool := x % (Eq.mp (congrArg (fun _ => UInt32) a) 3) == 0\n' + F + 'good',
                      '(kernel) declaration type mismatch'),
    'unsafe': ('unsafe ' + F + '(fun x => x % 3 == 0)', 'f is unsafe or partial'),
    'spec_name': ('def Entry.emit (xs : Array UInt32) : Array UInt32 := xs\ndef f := Entry.emit',
                  'Entry.emit has the name of another function'),
    'opaque': ('opaque f : Array UInt32 → Array UInt32', 'f is not a definition'),
    'sum': ('def f (xs : Array UInt8) : UInt64 := xs.foldl (fun s x => s + x.toUInt64) 7', IMAGE),
    'sum_wrong': ('def f (xs : Array UInt8) : UInt64 := xs.foldl (fun s x => s + x.toUInt64 * s) 7', None),
    'sum_name': ('def Entry.total (xs : Array UInt32) : UInt32 := xs.sum\ndef f := Entry.total', 'Entry.total has the name of another function'),
    'max': ('def f (xs : Array UInt32) : UInt32 := xs.foldl max 0', IMAGE),
    'max_wrong': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun a x => if x > a then a else x) 9 + 1', None),
    'xor_axiom': ('axiom a : (3 : UInt32) = 5\ndef f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s ^^^ x * (Eq.mp (congrArg (fun _ => UInt32) a) 3)) 0',
                  'a is not a definition'),
    'joined_name': ('def Entry.joined (xs : Array UInt32) : UInt32 := xs.foldl max 0\ndef f := Entry.joined', 'Entry.joined has the name of another function'),
    'other_type': ('def f (xs : Array UInt64) : Array UInt64 := xs.filter (fun x => x % 3 == 0)', None),
    'u8': ('def f (xs : Array UInt8) : Array UInt8 := xs.map (fun x => x * 200 + 100)', 'image'),
    'mixed': ('def f (xs : Array UInt32) : Array UInt8 := (xs.filter (· > 3)).map (fun x => (x.toUInt16 / 3).toUInt8)', LOSES + '37 for 1 elements here'),
    'mixed_and': ('def f (xs : Array UInt32) : Array UInt8 := (xs.filter (· > 3)).map (fun x => x.toUInt8 &&& 7)', IMAGE),
    'mixed_axiom': ('axiom a : (3 : UInt8) = 5\ndef f (xs : Array UInt32) : Array UInt8 := xs.map fun x => x.toUInt8 % (Eq.mp (congrArg (fun _ => UInt8) a) 3)',
                    'a is not a definition'),
    'mixed_name': ('def Entry.Sends (xs : Array UInt32) : Array UInt8 := xs.map (·.toUInt8)\ndef f := Entry.Sends',
                   'Entry.Sends has the name of another function'),
    'nothing_kept': (F + '(fun _ => false)', LOSES + 'the condition does not depend on the element'),
    'nothing_kept_u8': ('def f (xs : Array UInt8) : Array UInt8 := xs.filter (fun x => x.toUInt32 > 300)', LOSES + 'the condition does not depend on the element'),
    'kept_u16': ('def f (xs : Array UInt16) : Array UInt16 := xs.filter (fun x => x.toUInt32 > 300)', IMAGE),
    'number': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s _ => s + 1) 0', LOSES + 'the sum does not depend on the elements'),
    'no_bits': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s + (x ^^^ x)) 0', LOSES + 'the sum does not depend on the elements'),
    'least': ('def f (xs : Array UInt32) : UInt32 := xs.foldl min 0', LOSES + 'the result does not depend on the elements'),
    'two_values': ('def f (xs : Array UInt8) : UInt32 := xs.foldl (fun s x => if 9 < s && x.toUInt32 % 34 == 3 then 9 else s) 4294967295',
                   LOSES + 'the result has one of two values'),
    'low_bit': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s ||| (x &&& 1)) 0', LOSES + 'the result has one of two values'),
    'low_bit_xor': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s ^^^ (x &&& 1)) 0', IMAGE),
    # the kernel must not count to the constant
    'large_constant': ('def f (xs : Array UInt8) : UInt64 := xs.foldl (fun s x => if s ≥ x.toUInt64 * 8796093022208 && x > 51 then x.toUInt64 * 8796093022208 else s) 18446744073709551615',
                       IMAGE),
    'large_constant_map': ('def f (xs : Array UInt32) : Array UInt32 := xs.map (fun x => if x * 2147483648 > x + 5 then x * 2147483648 else x)', IMAGE),
    'long_sum': ('def f (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => s + x / 7 + x * 3) 0', LOSES + '31 for 2 elements here'),
    # too deep for the search: a reason, not the end of the helper
    'deep': ('def g0 (x : UInt32) : UInt32 := x\n' + ''.join(f'def g{i + 1} (x : UInt32) : UInt32 := ((g{i} x ^^^ {i}) * 3 + 1) ^^^ 5\n' for i in range(200))
             + 'def f (xs : Array UInt32) : Array UInt32 := xs.map g200', 'maximum recursion depth'),
    'absent': ('def g := 0', 'f is not in the program'),
}


def main():
    helper, lean, sysroot = sys.argv[1:]
    failed = 0
    for name, (source, want) in CASES.items():
        with tempfile.TemporaryDirectory() as tmp:
            with open(f'{tmp}/Main.lean', 'w') as f:
                f.write(source + '\n')
            made = subprocess.run([lean, '-o', f'{tmp}/Main.olean', 'Main.lean'], cwd=tmp, capture_output=True, text=True)
            if made.returncode:
                print(f'FAIL {name}: the source is wrong: {made.stdout}{made.stderr}')
                failed += 1
                continue
            with open(f'{tmp}/request.json', 'w') as f:
                json.dump({'sysroot': sysroot, 'main': f'{tmp}/Main.olean',
                           'functions': [{'decl': 'f', 'symbol': 'l_f', 'ordinary': 'l_f__ordinary', 'owned': True,
                                          'elem': int(re.search(r'def f .*?Array UInt(\d+)|$', source)[1] or 32)}]}, f)
            out = subprocess.run([helper, 'offer', tmp], capture_output=True, text=True)
            if out.returncode:
                got = f'exit code {out.returncode}: {out.stderr}'
            else:
                offer = json.load(open(f'{tmp}/offer.json'))
                got = IMAGE if offer['functions'] else offer['refused'][0]['reason']
        print(f'{name}: {got}')
        if want is None and got == IMAGE or want is not None and not got.startswith(want):
            failed += 1
            print(f'FAIL {name}: expected {want}')
    print(f'{len(CASES)} modules, {failed} failures')
    sys.exit(1 if failed else 0)


main()
