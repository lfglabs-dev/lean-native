import LeanNative.Backend.ExtAttrs
import LeanNative.Tests.StockCodegenPrograms

/-!
# A self call in tail position takes constant stack

`LLVMLower.markFn` writes `musttail` before a self call whose result the block returns (`LowerTail.lowerDeclToFn_musttail`). Here:
which calls get the word, that it is printed and read back, and a program whose recursions go ten million deep with a stack of 8 MB,
also at `-O0`, where LLVM removes no tail call on its own: four that carry the word, and one over `Nat` that is a loop before lowering.
A second program is a loop with tests for small `Nat`s that always fail, a million rounds with a stack of 256 KB.
-/
namespace LeanNative.Tests.TailCall
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

private abbrev i64 : LNIRType := .scalar .i64

private def fn (name : String) (body : Code) (arity := 2) (retTy := i64) : Decl :=
  { name, params := (List.range arity).map fun i => { id := i, name := s!"x{i}", ty := i64 }, retTy, body }

/-- For each call of the module: the callee, and whether it is a `musttail` call. The text must be read back as it was printed. -/
def calls (ds : List Decl) : Option (List (String × Bool)) := do
  let ll ← lowerModuleChecked { moduleName := "T", decls := ds } .x86_64
  let ll := ExtAttrs.annotateExtAttrs .x86_64 ll
  guard (parseModule (PP.ppModule ll) == some ll)
  guard (((PP.ppModule ll).splitOn "musttail call ").length ==
    1 + ((ll.fns.flatMap (·.blocks)).flatMap (·.body)).countP fun | .call _ _ _ _ _ _ _ m => m | _ => false)
  return ((ll.fns.flatMap (·.blocks)).flatMap (·.body)).filterMap fun
    | .call _ _ g _ _ _ _ m => some (g, m)
    | _ => none

private def g := fn "g" (.ret 0)

-- the only shape that is marked
#guard calls [fn "f" (.call 2 i64 "f" [1, 0] (.ret 2))] == some [("f", true)]
-- another function; its frame need not fit
#guard calls [fn "f" (.call 2 i64 "g" [1, 0] (.ret 2)), g] == some [("g", false)]
-- the result is not returned
#guard calls [fn "f" (.call 2 i64 "f" [1, 0] (.ret 0))] == some [("f", false)]
-- work after the call
#guard calls [fn "f" (.call 2 i64 "f" [1, 0] (.letOp 3 i64 (.add .i64) [2, 0] (.ret 3)))] == some [("f", false)]
-- of two self calls only the last
#guard calls [fn "f" (.call 2 i64 "f" [1, 0] (.call 3 i64 "f" [2, 0] (.ret 3)))] == some [("f", false), ("f", true)]
-- the last call returns, but the first one's result
#guard calls [fn "f" (.call 2 i64 "f" [1, 0] (.call 3 i64 "f" [2, 0] (.ret 2)))] == some [("f", false), ("f", false)]
-- in the body of a join point
#guard calls [fn "f" (.jp 0 [{ id := 5, name := "y", ty := i64 }] (.call 2 i64 "f" [5, 0] (.ret 2)) (.jmp 0 [1]))] == some [("f", true)]
-- more arguments than registers
#guard calls [fn "f" (arity := 12) (.call 20 i64 "f" (List.range 12) (.ret 20))] == some [("f", true)]

-- A call with the name of the function but another prototype is not marked: other argument types, another arity, another result
-- type, another convention, or an attribute on one side only.
private def self : LLVMFn :=
  { name := "f", retTy := .int .i64, params := [{ name := "a", ty := .int .i64 }], blocks := [] }
private def tail (ty := LLVMType.int .i64) (args := [(LLVMType.int .i64, Operand.reg "a")]) (cc := CallingConv.ccc)
    (ra : Option ParamAttr := none) (aa : List (Option ParamAttr) := []) (fn := self) : Bool :=
  isSelfTail fn (.ret (some (ty, .reg "r"))) (.call (some "r") ty "f" args cc ra aa)
#guard tail
#guard !tail (args := [(.int .i32, .reg "a")])
#guard !tail (args := [])
#guard !tail (args := [(.int .i64, .reg "a"), (.int .i64, .reg "a")])
#guard !tail (ty := .int .i32)
#guard !tail (cc := .fastcc)
#guard !tail (fn := { self with cc := .fastcc })
#guard !tail (ra := some .zeroext)
#guard !tail (aa := [some .zeroext])
#guard !tail (fn := { self with retExtAttr := some .zeroext })
#guard !tail (fn := { self with params := [{ name := "a", ty := .int .i64, attrs := [.zeroext] }] })

/-- The text of a function with a narrow result and a narrow argument that calls itself. -/
private def narrow (ty : LNIRType) (arch : TargetArch) : Option String :=
  let ps := [{ id := 0, name := "a", ty := ty }, { id := 1, name := "b", ty := i64 }]
  ExtAttrs.emitModuleLLVMExtAttr? { moduleName := "T", decls := [{ name := "f", params := ps, retTy := ty, body := .call 2 ty "f" [0, 1] (.ret 2) }] } arch

-- Definition and call have the same attributes, on every target (`LowerTail.selfTail_attrs`).
#guard [(LNIRType.scalar .i8, "i8"), (.scalar .i16, "i16")].all fun (ty, w) =>
  [(TargetArch.x86_64, "zeroext "), (.macosArm64, "zeroext "), (.macosX86_64, "zeroext "), (.riscv64, "zeroext "), (.arm64, "")].all fun (arch, z) =>
    match narrow ty arch with
    | some text => [s!"define ccc {z}{w} @f({w} {z}%", s!"= musttail call {z}{w} @f({w} {z}%"].all fun l => (text.splitOn l).length == 2
    | none => false

/-- The word is written and read with and without a result. -/
private def printed (i : LLVMInstr) : Bool :=
  let f : LLVMFn := { name := "f", retTy := .void, params := [], blocks := [{ label := "entry", body := [i], term := .ret none }] }
  let m : LLVMModule := { dataLayout := "e", triple := "x86_64-unknown-linux-gnu", globals := [], externs := [], fns := [f] }
  parseModule (PP.ppModule m) == some m && ((PP.ppModule m).splitOn "musttail call ").length == 2
#guard printed (.call none .void "f" [] (must := true))
#guard printed (.call (some "r") (.int .i64) "f" [(.int .i64, .constInt .i64 1)] (must := true))

-- With `mustprogress` or `willreturn` LLVM may take a loop that does not end for unreachable. We write neither.
#guard match ExtAttrs.emitModuleLLVMExtAttr? { moduleName := "T", decls := [fn "f" (.call 2 i64 "f" [1, 0] (.ret 2))] } .x86_64 with
  | some text => ["mustprogress", "willreturn", "attributes"].all fun w => (text.splitOn w).length == 1
  | none => false

/-- Safe recursion: over a `Nat` (the optimizer already makes a loop of it), and over a list, where the call stays:
plainly, with more arguments than registers, with a `Bool` result, and through a join point. -/
def deep := "
@[noinline] def sumTo : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc => sumTo n (acc * 3 + n.toUInt64)
@[noinline] def mixL (seed : UInt64) : List UInt64 → UInt64 → UInt64
  | [], acc => acc
  | x :: xs, acc => mixL seed xs ((acc ^^^ x) * seed)
@[noinline] def wide : List UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | [], a, b, c, d, e, f, g, h => a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8
  | x :: xs, a, b, c, d, e, f, g, h => wide xs (b + 1) c d e f g h (a ^^^ x)
@[noinline] def odd : List UInt64 → Bool → Bool
  | [], b => b
  | _ :: xs, b => odd xs (!b)
@[noinline] def joined : List UInt64 → UInt64 → UInt64
  | [], a => a
  | x :: xs, a =>
    let b := if a % 3 == 0 then a + 7 else if a % 3 == 1 then a * 5 else a ^^^ 9
    joined xs (b + (b >>> x))
def main (as : List String) : IO Unit := do
  let n := (as.getD 0 \"10000000\").toNat!
  let l := List.replicate n 5
  IO.println s!\"{sumTo n 7} {mixL 31 l 1} {wide l 1 2 3 4 5 6 7 8} {odd (1 :: l) false} {joined l 1}\"
"

run_cmd withHarness fun h => do
  let src := h.path "Main.lean"
  IO.FS.writeFile src deep
  -- what stock Lean's own evaluation of the same definitions prints
  let want ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", src, "10000000"] }
  unless want.exitCode == 0 do h.fail s!"stock: {want.stdout}{want.stderr}"
  for (opt, lto) in [("-O0", "off"), ("-O0", "thin"), ("-O3", "off")] do
    let r ← IO.Process.output {
      cmd := h.lean, env := h.env
      args := #["--run", h.path "Cli.lean", "build-exe", src, "--backend=hybrid", s!"--opt={opt}", s!"--lto={lto}", "-o", h.path "deep"] }
    unless r.exitCode == 0 do h.fail s!"{opt} {lto}: {(r.stdout ++ r.stderr).take 2000}"; continue
    let ll ← IO.FS.readFile (h.path "deep.lnir.ll")
    for f in ["mixL", "wide", "odd", "joined"] do
      unless (ll.splitOn "\n").any fun l => (l.splitOn "= musttail call ").length == 2 && (l.splitOn s!"@l_{f}").length == 2 do
        h.fail s!"{opt} {lto}: {f} has no `musttail` call"
    let out ← IO.Process.output {
      cmd := "sh", args := #["-c", "ulimit -s 8192; exec \"$0\"", h.path "deep"]
      env := #[("LEAN_STACK_SIZE_KB", some "8192"), ("LEAN_BACKTRACE", some "0")] }
    unless out.exitCode == 0 && out.stdout == want.stdout do
      h.fail s!"{opt} {lto}: {out.exitCode} {(out.stdout ++ out.stderr).take 400}, want {want.stdout}"

/-- A loop that `UnpackLoops` gives tests for small operands: the pair waits over the operations of a round. Where an operand is
not small, the code goes to a join point that builds the pair, calls the runtime and has the rest of the round, with a self call
of its own and its `ret`. `k` counts the rounds and is small; `n` goes down from `2 ^ 63 - 1` or more, so that every round goes
to the join of the first operation. `less` is not a tail call and shows that the stack is small. -/
def slow := "
@[noinline] def mk (n acc : Nat) : Nat × Nat := (n, acc)
@[noinline] def keep (p : Nat × Nat) : Nat := p.1 % 1000 + p.2
@[noinline] def down (k n acc : Nat) : Nat :=
  if k = 0 then acc else
    let p := mk n acc
    let m := n + k
    if m % 1000003 = 5 then down (k - 1) (n - 1) (keep p)
    else down (k - 1) (p.1 - 1) ((p.2 + 3) % 1000003)
termination_by k
@[noinline] def less (n : Nat) : List UInt64 → Nat
  | [] => n
  | x :: xs => (less n xs * 3 + x.toNat) % 1000003
def main (as : List String) : IO Unit := do
  let k := (as.getD 0 \"1000000\").toNat!
  if as.length == 2 then IO.println s!\"{less k (List.replicate k 5)}\"
  for n in [2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + k / 2, 2 ^ 64 + 1, 2 ^ 200, 2 * k] do
    IO.println s!\"{down k n 1}\"
"

run_cmd withHarness fun h => do
  let src := h.path "Main.lean"
  IO.FS.writeFile src slow
  let want ← IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", src, "1000000"] }
  unless want.exitCode == 0 do h.fail s!"stock: {want.stdout}{want.stderr}"
  for opt in ["-O0", "-O3"] do
    let r ← IO.Process.output {
      cmd := h.lean, env := h.env
      args := #["--run", h.path "Cli.lean", "build-exe", src, "--backend=hybrid", s!"--opt={opt}", "--lto=off", "-o", h.path "slow"] }
    unless r.exitCode == 0 do h.fail s!"{opt}: {(r.stdout ++ r.stderr).take 2000}"; continue
    -- every copy of the self call has the word, in the joins too
    let selfCalls := ((← IO.FS.readFile (h.path "slow.lnir.ll")).splitOn "\n").filter fun l =>
      (l.splitOn "call ").length == 2 && (l.splitOn "@l_down(").length == 2
    let tails := selfCalls.filter fun l => (l.splitOn "= musttail call ").length == 2
    -- one call comes from `main`; without the tests there would be two self calls and no join with a third one
    unless 2 < tails.length && selfCalls.length == tails.length + 1 do
      h.fail s!"{opt}: {tails.length} of {selfCalls.length} calls of `down` are `musttail`"
    let run (args : String) := IO.Process.output {
      cmd := "sh", args := #["-c", s!"ulimit -s 256; exec \"$0\" {args}", h.path "slow"]
      env := #[("LEAN_STACK_SIZE_KB", some "256"), ("LEAN_BACKTRACE", some "0")] }
    let out ← run "1000000"
    unless out.exitCode == 0 && out.stdout == want.stdout do
      h.fail s!"{opt}: {out.exitCode} {(out.stdout ++ out.stderr).take 400}, want {want.stdout}"
    if (← run "1000000 less").exitCode == 0 then h.fail s!"{opt}: a million frames fit, so the run shows nothing"

-- LLVM leaves no call at `-O0`, on x86-64 and on both kinds of ARM64. A mismatch of the attributes would leave one or stop the build.
run_cmd withHarness fun h => do
  let clang := (← resolveLeanSysroot) / "bin" / "clang"
  for (arch, triple) in [(TargetArch.x86_64, "x86_64-unknown-linux-gnu"), (.arm64, "aarch64-unknown-linux-gnu"),
      (.macosArm64, "arm64-apple-macosx")] do
    for ty in [LNIRType.scalar .i8, .scalar .i16] do
      let some text := narrow ty arch | h.fail s!"{triple}: no text"
      IO.FS.writeFile (h.path "narrow.ll") text
      let r ← IO.Process.output { cmd := clang.toString, args := #[s!"--target={triple}", "-O0", "-w", "-S", h.path "narrow.ll", "-o", "-"] }
      let ops := (r.stdout.splitOn "\n").filterMap fun l => ((l.replace "\t" " ").splitOn " ").find? (· != "")
      unless r.exitCode == 0 && ops.any (["jmp", "b"].contains ·) && !ops.any (["call", "callq", "bl"].contains ·) do
        h.fail s!"{triple}: {r.stderr.take 400}{r.stdout}"

end LeanNative.Tests.TailCall
