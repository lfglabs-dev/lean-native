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

The model side is proved (`LeanNative.Proofs.Ingest.SignedAgree`, `LeanNative.Proofs.Ingest.ConstFoldSound`,
`LeanNative.Proofs.Lowering.LowerWideDiv`); this covers the printer and LLVM.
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
  (conversions.map fun (s, t) => s!"{s}_{t}") ++ ["UInt32_UInt16"]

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
  -- The unsigned narrowing that signed code of 16 bits is mixed into words with.
  defs := defs ++ "@[noinline] def UInt32_UInt16 (a : UInt32) : UInt16 := a.toUInt16\n"
  body := body ++ "  IO.println s!\"UInt32_UInt16 {[0, 1, 32767, 32768, 65535, 65536, 65537, 98304, 2147483648, 4294967295].map UInt32_UInt16}\"\n"
  return defs ++ "def main : IO Unit := do\n" ++ body

mutual
/-- Every instruction and every literal of a function changed, also behind the branch that division puts around itself. -/
private def change (f : PrimOp → PrimOp) (g : Lit → Lit) : Code → Code
  | .letOp dst ty op args k => .letOp dst ty (f op) args (change f g k)
  | .letLit dst ty lit k => .letLit dst ty (g lit) (change f g k)
  | .cases x alts d => .cases x (changeAlts f g alts) (changeOpt f g d)
  | .jp i ps b k => .jp i ps (change f g b) (change f g k)
  | .guard c a b => .guard c (change f g a) (change f g b)
  | c => c
private def changeAlts (f : PrimOp → PrimOp) (g : Lit → Lit) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .ctorAlt t o s b :: as => .ctorAlt t o s (change f g b) :: changeAlts f g as
  | .litAlt l b :: as => .litAlt l (change f g b) :: changeAlts f g as
private def changeOpt (f : PrimOp → PrimOp) (g : Lit → Lit) : Option Code → Option Code
  | none => none
  | some b => some (change f g b)
end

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
      { m with decls := m.decls.map fun d => { d with body := change unsignedOp id d.body } }
    let same := (bad.splitOn "\n").filter (want.splitOn "\n").contains
    let noticed := names.filter fun n => !same.any (·.startsWith s!"{n} ")
    unless noticed == signSensitive do
      throw <| IO.userError s!"signed operations: unsigned instructions change {noticed}, not {signSensitive}"

run_cmd check

/-- Constants as the source writes them, in every width: both ends, zero, a negated literal, a named constant, one
    computed from literals, and `-1` as the divisor. -/
private def constExprs (t : String) (bits : Nat) : List (String × String) :=
  [("top", s!"a + {2 ^ (bits - 1) - 1}"), ("bottom", s!"a - (-{2 ^ (bits - 1)})"), ("zero", "if a < 0 then 0 else a"),
   ("minus", "if a > -5 then -5 else a"), ("named", s!"a ^^^ {t}_name"), ("computed", s!"a + (3 * 5 - 20 : {t})"),
   ("divMinus", "a / (-1)"), ("modMinus", "a % (-1)")]

private def constNames : List String := signedTypes.flatMap fun (t, bits) => (constExprs t bits).map fun (n, _) => s!"{t}_{n}"

private def constProgram : String := Id.run do
  let mut defs := "@[noinline] def twice (a : Int32) : Int32 := a + a\ndef called : Int32 := twice 21\n\
    @[noinline] def readsCalled (a : Int32) : Int32 := if a < called then called else a\n"
  let mut body := "  IO.println s!\"readsCalled {readsCalled 5} {readsCalled 50}\"\n"
  for (t, bits) in signedTypes do
    defs := defs ++ s!"def {t}_name : {t} := -77\n"
    for (n, e) in constExprs t bits do
      defs := defs ++ s!"@[noinline] def {t}_{n} (a : {t}) : {t} := {e}\n"
      let calls := [-2 ^ (bits - 1), -128, -6, -5, -1, 0, 1, 77, 127].map fun (x : Int) => "{" ++ s!"{t}_{n} ({x})" ++ "}"
      body := body ++ s!"  IO.println s!\"{t}_{n} {" ".intercalate calls}\"\n"
  return defs ++ "def main : IO Unit := do\n" ++ body

/-- A word literal off by one. -/
private def offByOne : Lit → Lit
  | .word s b => .word s (s.clamp (b + 1))
  | l => l

/-- Signed literals are immediates: the functions are native, stock Lean prints the same, and a wrong literal is noticed in every function.
    Still read through a wrapper are the constants that the source names and the 64 bit minimum, whose `2^63` is a big number. -/
private def checkConst : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let file := (dir / "Const.lean").toString
    IO.FS.writeFile file constProgram
    let (raw, fallbacks, stockC) ← withElaboratedFile file `Main do
      let stockC ← Lean.Compiler.LCNF.emitC `Main
      let (raw, fallbacks) ← ingestValidatedForMode file .hybrid
      return (raw, fallbacks, stockC)
    let sym (n : String) := LCNFIngest.mangleDeclName "" (.mkSimple n)
    for n in "readsCalled" :: constNames do
      unless raw.decls.any (·.name == sym n) do throw <| IO.userError s!"signed constants: {n} is refused: {fallbacks}"
    let mine := raw.decls.filter fun d => ("readsCalled" :: constNames).any (sym · == d.name)
    let read := (mine.flatMap (·.body.callees)).eraseDups
    let named := signedTypes.map fun (t, _) => sym s!"{t}_name"
    let expected := (named ++ [sym "called", sym "Int64_bottom" ++ "___closed__2", sym "ISize_bottom" ++ "___closed__1"]).map LCNFIngest.constReadSym
    unless read.all expected.contains && expected.all read.contains do
      throw <| IO.userError s!"signed constants: read through a wrapper: {read}"
    let build (exe : String) (mode : BackendMode) (passes : Module → Module) : IO String := do
      let exe := (dir / exe).toString
      let (native, receipt) ← classifyFromIngested file raw fallbacks mode (unmark := passes)
      let _ ← buildExecutableFromClassified native receipt stockC exe
      run exe
    let want ← build "stock" .lakeLlvm id
    let got ← build "hybrid" .hybrid id
    unless (want.splitOn "\n").length == constNames.length + 2 do throw <| IO.userError "signed constants: lines are missing"
    unless got == want do throw <| IO.userError s!"signed constants: stock Lean prints\n{want}\nnative code prints\n{got}"
    let literal := constNames.filter fun n => !["Int64_bottom", "ISize_bottom"].contains n && !n.endsWith "_named"
    let bad ← build "mutant" .hybrid fun m =>
      { m with decls := m.decls.map fun d => if literal.any (sym · == d.name) then { d with body := change id offByOne d.body } else d }
    let same := (bad.splitOn "\n").filter fun l => (want.splitOn "\n").contains l && literal.any fun n => l.startsWith s!"{n} "
    unless same.isEmpty do throw <| IO.userError s!"signed constants: a wrong literal is not noticed in {same}"

run_cmd checkConst

end LeanNative.Tests.SignedPrim
