/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Main

/-!
# Signed fixed-width operations against stock Lean

One program calls every signed operation on the ends of its range: overflow at both ends, division by
zero and of the minimum by `-1`, shift counts of at least the width and negative ones, and pairs that
signed and unsigned order tell apart. `Int8` runs on all 65536 pairs. The program is built with stock
Lean and with `--backend=hybrid`; both must print the same, and every operation must be on the native
side. Unsigned instructions planted afterwards must change the lines of exactly the functions that
depend on the sign.

The model side is proved (`LeanNative.Proofs.Ingest.SignedAgree`); this covers the printer and LLVM.
-/

namespace LeanNative.Tests.SignedPrim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Driver LeanNative.Driver.BuildExe

private def binary : List (String × String) :=
  [("add", "a + b"), ("sub", "a - b"), ("mul", "a * b"), ("div", "a / b"), ("mod", "a % b"), ("and", "a &&& b"),
   ("or", "a ||| b"), ("xor", "a ^^^ b"), ("shl", "a <<< b"), ("shr", "a >>> b"), ("neg", "-a"), ("not", "~~~a")]

private def compared : List (String × String) := [("eq", "a == b"), ("lt", "a < b"), ("le", "a ≤ b")]

private def signedTypes : List (String × Nat) := [("Int8", 8), ("Int16", 16), ("Int32", 32), ("Int64", 64), ("ISize", 64)]

private def conversions : List (String × String) := Id.run do
  let mut out := []
  for (s, _) in signedTypes do
    for (t, _) in signedTypes do
      if s != t then out := (s, t) :: out
  return out.reverse

/-- The names of the functions that must be native. -/
private def names : List String :=
  signedTypes.flatMap (fun (t, _) => (binary ++ compared).map fun (n, _) => s!"{t}_{n}") ++
  conversions.map fun (s, t) => s!"{s}_{t}"

private def unsigned (t : String) : String := if t == "ISize" then "USize" else "U" ++ t

private def program : String := Id.run do
  let mut defs := "set_option linter.unusedVariables false\ndef mix (h x : UInt64) : UInt64 := (h ^^^ x) * (1099511628211 : UInt64) + (h >>> 29)\n"
  let mut body := ""
  for (t, bits) in signedTypes do
    let u := unsigned t
    let word (x : String) := if t == "Int64" then s!"({x}).toUInt64" else s!"({x}).to{u}.toUInt64"
    for (n, e) in binary do defs := defs ++ s!"@[noinline] def {t}_{n} (a b : {t}) : {t} := {e}\n"
    for (n, e) in compared do defs := defs ++ s!"@[noinline] def {t}_{n} (a b : {t}) : Bool := {e}\n"
    let values := if bits == 8 then "(List.range 256).toArray" else
      s!"#[0, 1, 2, 3, 7, 8, 9, {bits - 1}, {bits}, {bits + 1}, 1000, 2^{bits - 1} - 2, 2^{bits - 1} - 1, 2^{bits - 1}, \
        2^{bits - 1} + 1, 2^{bits} - 1000, 2^{bits} - {bits}, 2^{bits} - 3, 2^{bits} - 2, 2^{bits} - 1]"
    let of := if t == "ISize" then "(USize.ofNat x).toISize" else s!"({u}.ofNat x).to{t}"
    body := body ++ s!"  let vs : Array {t} := ({values} : Array Nat).map fun x => {of}\n"
    for (n, _) in binary do
      body := body ++ s!"  IO.println s!\"{t}_{n} \{vs.foldl (fun h a => vs.foldl (fun h b => mix h {word s!"{t}_{n} a b"}) h) 7}\"\n"
    for (n, _) in compared do
      body := body ++ s!"  IO.println s!\"{t}_{n} \{vs.foldl (fun h a => vs.foldl (fun h b => mix h (if {t}_{n} a b then 1 else 2)) h) 7}\"\n"
    for (s, r) in conversions do
      if s == t then
        defs := defs ++ s!"@[noinline] def {s}_{r} (a : {s}) : {r} := a.to{r}\n"
        let x := s!"({s}_{r} a)" ++ (if r == "Int64" then ".toUInt64" else s!".to{unsigned r}.toUInt64")
        body := body ++ s!"  IO.println s!\"{s}_{r} \{vs.foldl (fun h a => mix h {x}) 7}\"\n"
  return defs ++ "def main : IO Unit := do\n" ++ body

/-- One instruction changed in the straight code of a function. -/
private def swapOp (f : PrimOp → PrimOp) : Code → Code
  | .letOp dst ty op args k => .letOp dst ty (f op) args (swapOp f k)
  | .letLit dst ty lit k => .letLit dst ty lit (swapOp f k)
  | c => c

/-- What a wrong compiler might emit: the unsigned instruction in the place of the signed one. -/
private def unsignedOp : PrimOp → PrimOp
  | .slt s => .ult s
  | .sle s => .ule s
  | .ashr s => .lshr s
  | .sdiv s => .udiv s
  | .srem s => .urem s
  | .sext s r => if s.bits == r.bits then .sext s r else .zext s r
  | op => op

/-- The functions that `unsignedOp` makes wrong. -/
private def signSensitive : List String :=
  names.filter fun n =>
    ["_lt", "_le", "_shr", "_div", "_mod"].any (fun e => n.endsWith e) ||
    conversions.any fun (s, t) => n == s!"{s}_{t}" && (signedTypes.lookup s).getD 0 < (signedTypes.lookup t).getD 0

private def run (exe : String) : IO String := do
  let r ← IO.Process.output { cmd := exe }
  unless r.exitCode == 0 do throw <| IO.userError s!"signed operations: exit code {r.exitCode}: {r.stderr}"
  return r.stdout

private def check : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let file := (dir / "Signed.lean").toString
    IO.FS.writeFile file program
    let (raw, fallbacks, stockC) ← withElaboratedFile file `Main do
      let stockC ← Lean.Compiler.LCNF.emitC `Main
      let (raw, fallbacks) ← ingestValidatedForMode file .hybrid
      return (raw, fallbacks, stockC)
    let build (exe : String) (mode : BackendMode) (passes : Module → Module) : IO (String × Module) := do
      let exe := (dir / exe).toString
      let (native, receipt) ← classifyFromIngested file raw fallbacks mode (unmark := passes)
      let _ ← buildExecutableFromClassified native receipt stockC exe
      return (← run exe, native)
    let (want, _) ← build "stock" .lakeLlvm id
    let (got, native) ← build "hybrid" .hybrid id
    for n in names do
      unless native.decls.any (·.name == LCNFIngest.mangleDeclName "" (.mkSimple n)) do throw <| IO.userError s!"signed operations: {n} is not native"
    unless (want.splitOn "\n").length == names.length + 1 do throw <| IO.userError "signed operations: lines are missing"
    unless got == want do
      throw <| IO.userError s!"signed operations: stock Lean differs in {((want.splitOn "\n").zip (got.splitOn "\n")).filter fun (a, b) => a != b}"
    let (bad, _) ← build "mutant" .hybrid fun m =>
      { m with decls := m.decls.map fun d => { d with body := swapOp unsignedOp d.body } }
    let same := (bad.splitOn "\n").filter (want.splitOn "\n").contains
    let noticed := names.filter fun n => !same.any (·.startsWith s!"{n} ")
    unless noticed == signSensitive do
      throw <| IO.userError s!"signed operations: unsigned instructions change {noticed}, not {signSensitive}"

run_cmd check

/-- `cap` compares with a signed literal and stays with stock C, with its wrapper. `capAt` gets the bound as an argument and
    `pick` reads constants without a signed operation: both are native. -/
private def checkConst : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let file := (dir / "Const.lean").toString
    IO.FS.writeFile file "@[noinline] def cap (x : Int32) : Int32 := if x > 100 then 100 else x\n\
      @[noinline] def capAt (m x : Int32) : Int32 := if x > m then m else x\n\
      @[noinline] def pick (b : Bool) : Int32 := if b then 100 else 7\n\
      def main : IO Unit := IO.println s!\"{cap 200} {capAt 5 6} {pick true}\"\n"
    let (raw, fallbacks) ← withElaboratedFile file `Main (ingestValidatedForMode file .hybrid)
    let sym (n : String) := LCNFIngest.mangleDeclName "" (.mkSimple n)
    for n in [sym "cap", LCNFIngest.mangleDeclName "" (.str (.mkSimple "cap") "_boxed")] do
      unless fallbacks.contains (n, "signed_op_with_scalar_const") do
        throw <| IO.userError s!"signed constants: {n} is not refused: {fallbacks}"
    for n in ["capAt", "pick"] do
      unless raw.decls.any (·.name == sym n) do throw <| IO.userError s!"signed constants: {n} is refused: {fallbacks}"

run_cmd checkConst

end LeanNative.Tests.SignedPrim
