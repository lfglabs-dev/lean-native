import Lean.Elab.Command
import Lean.Elab.Frontend
import LeanNative.IR.LCNFIngest
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.VeIRValidator
import LeanNative.Lint.TrustedGate

/-!
# Fail-Closed Guard Refutation Fixture (`LeanNative.Tests.GuardMutation.FailClosedGuards`)

Compile-time `#guard` witnesses pinning every fail-closed guard targeted by
`scripts/check_guard_mutation.py`: each single-guard mutant in its catalog must make at least one
`#guard` below fail, so removing or weakening a guard can never land silently.

Imports only the four boundary modules so a mutated module recompiles in isolation in a temp dir.
Forbidden-token probes are assembled by string concatenation so this file itself stays token-clean.
-/

namespace LeanNative.Tests.GuardMutation.FailClosedGuards

open LeanNative.IR.LCNFIngest
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.VeIRValidator
open LeanNative.Lint.TrustedGate

def rejects {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-! ## `LCNFIngest`: `Float`/`Float32`, policy-excluded declarations, large `Nat` literals -/

#guard rejects (classifyImpureType? (Lean.mkConst `Float))
#guard rejects (classifyImpureType? (Lean.mkConst `Float32))
#guard !rejects (classifyImpureType? (Lean.mkConst `UInt64))

/-- `def k : Nat := n` as a real impure LCNF declaration (`policyOk` toggles the policy flag). -/
def natLitDecl (n : Nat) (policyOk : Bool := true) : Lean.Compiler.LCNF.Decl .impure :=
  let fvK : Lean.FVarId := { name := `k0 }
  let natTy := Lean.mkConst `Nat
  { toSignature := { name := `k, levelParams := [], type := natTy, params := #[], safe := policyOk }
    value := .code (.let { fvarId := fvK, binderName := `k, type := natTy, value := .lit (.nat n) }
      (.return fvK))
    recursive := false
    inlineAttr? := none }

#guard !rejects (lowerImpureDecl (natLitDecl 7))
#guard rejects (lowerImpureDecl (natLitDecl 7 (policyOk := false)))
-- only an entry of its own that says so lets an unsafe declaration through
#guard rejects (lowerImpureDecl (natLitDecl 7 (policyOk := false)) (callees := [(`k, default)]))
#guard rejects (lowerImpureDecl (natLitDecl 7 (policyOk := false)) (callees := [(`j, { (default : CalleeInfo) with whileCopy := true })]))
#guard !rejects (lowerImpureDecl (natLitDecl 7 (policyOk := false)) (callees := [(`k, { (default : CalleeInfo) with whileCopy := true })]))
-- and only a list of accepted loops gives such an entry
run_cmd Lean.Elab.Command.liftCoreM do
  for (loops, want) in [([], false), ([`j], false), ([`Lean.Name.isPrefixOf], true)] do
    let info? ← calleeInfo? "" [`Lean.Name.isPrefixOf] `Lean.Name.isPrefixOf loops
    unless info?.map (·.whileCopy) == some want do throwError "whileCopy with {loops}: not {want}"
#guard !rejects (lowerImpureDecl (natLitDecl (2 ^ 31 - 1)))
#guard rejects (lowerImpureDecl (natLitDecl (2 ^ 31)))
#guard rejects (lowerImpureDecl (natLitDecl (2 ^ 64)))

/-! ## `RuntimeAbi`: arity, parameter type, return type, unregistered symbol -/

#guard validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i32] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i32, .int .i32] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i64] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i32] (.int .i64)
#guard !validateRuntimeShimCall "lean_native_rt_not_registered" [.ptr 0] (.ptr 0)

/-! ## `VeIRValidator`: overshift poison, poison propagation, division/remainder by zero -/

def env0 : VeIREnv := [("a", .bits .i64 5#64), ("b", .bits .i8 3#64), ("p", .poison)]

/-- Result bound to `d` after one step (`none` = fail-closed immediate UB). -/
def out (ins : LLVMInstr) : Option VeIRWord :=
  (stepVeIRInstr env0 ins).bind (lookupVeIR? · "d")

def c64 (n : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 n)
def c8 (n : Nat) : Operand := .constInt .i8 (BitVec.ofNat 8 n)

#guard out (.shl "d" .none .i64 (.reg "a") (c64 1)) == some (.bits .i64 10#64)
#guard out (.shl "d" .none .i64 (.reg "a") (c64 64)) == some .poison
#guard out (.shl "d" .none .i8 (.reg "b") (c8 8)) == some .poison
#guard out (.lshr "d" false .i64 (.reg "a") (c64 64)) == some .poison
#guard out (.ashr "d" false .i64 (.reg "a") (c64 64)) == some .poison
#guard out (.add "d" .none .i64 (.reg "p") (c64 1)) == some .poison
#guard out (.add "d" .none .i64 (c64 1) (.reg "p")) == some .poison
#guard out (.add "d" .none .i64 .poison (.reg "a")) == some .poison
#guard out (.add "d" .none .i64 (.reg "a") .poison) == some .poison
#guard out (.udiv "d" false .i64 (.reg "a") (c64 5)) == some (.bits .i64 1#64)
#guard out (.udiv "d" false .i64 (.reg "a") (c64 0)) == none
#guard out (.udiv "d" false .i64 (.reg "a") (.reg "p")) == none
#guard out (.urem "d" .i64 (.reg "a") (c64 0)) == none
#guard out (.urem "d" .i64 (.reg "a") (.reg "p")) == none

/-! ## `Lint/TrustedGate`: placeholder-proof, forbidden-TCB, `trusted` markers, `layering` -/

/-- Rule id of the placeholder-proof gate, spelled indirectly to keep this file token-clean. -/
def placeholderRule : String := "no-" ++ "so" ++ "rry"

def findingRules (code : String) : List String :=
  (scanLeanCode "X.lean" code).1.map (·.rule)

def markerTokens (code : String) : List String :=
  (scanLeanCode "X.lean" code).2.map (·.2)

#guard findingRules "theorem t : 1 = 1 := rfl" == []
#guard findingRules ("theorem t : False := " ++ "so" ++ "rry") == [placeholderRule]
#guard findingRules ("theorem t : False := " ++ "so" ++ "rryAx _ false") == [placeholderRule]
#guard findingRules ("example : 2 = 2 := by " ++ "native" ++ "_decide") == ["no-forbidden-tcb"]
#guard findingRules ("#check Lean." ++ "ofReduce" ++ "Bool") == ["no-forbidden-tcb"]
#guard findingRules ("#check Lean." ++ "trust" ++ "Compiler") == ["no-forbidden-tcb"]
#guard markerTokens ("un" ++ "safe def f : Nat := 0") == ["un" ++ "safe"]
#guard markerTokens ("par" ++ "tial def f : Nat := 0") == ["par" ++ "tial"]
#guard markerTokens ("op" ++ "aque c : Nat") == ["op" ++ "aque"]
#guard markerTokens ("example : 1 = 1 := by " ++ "bv" ++ "_decide") == ["bv" ++ "_decide"]

def layeringHits (path imp : String) : Nat :=
  (checkCoreLayering path s!"import {imp}\n").length

#guard layeringHits "LeanNative/IR/LCNFIngest.lean" "LeanNative.IR.LNIR0" == 0
#guard layeringHits "LeanNative/IR/LCNFIngest.lean" "LeanNative.Proofs.WP" == 1
#guard layeringHits "LeanNative/Backend/Foo.lean" "LeanNative.Semantics.OmniEval" == 1
#guard layeringHits "LeanNative/Lint/Foo.lean" "LeanNative.Tests.Wave1BTests" == 1
#guard layeringHits "LeanNative/Driver/Foo.lean" "LeanNative.CUDA.Kernel" == 1
#guard layeringHits "LeanNative/Tests/Foo.lean" "LeanNative.Proofs.WP" == 0

/-! ## `policyDecls`: code of `unsafe` definitions in declarations that Lean marks safe

The programs are strings: their definitions exist only while they are checked. -/

/-- `policyDecls` refuses these and accepts those. -/
def policyIs (refused accepted : List Lean.Name) : Lean.CoreM Unit := do
  let decls ← policyDecls
  for (name, want) in refused.map (·, false) ++ accepted.map (·, true) do
    unless (decls.find? (·.name == name)).map (·.safe) == some want do throwError "{name}: want {want}"

/-- Each function of the second half reaches `unsafe` code in one way only. -/
def unsafeProgram := r#"
@[inline] unsafe def addrImpl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by addrImpl] def addr (_ : Nat) : Nat := 0
@[noinline] def usesAddr (x _unused : Nat) : Nat := addr x + 1
def callsPart (x : Nat) : Nat := usesAddr x 0 + 1
def plain (n _unused : Nat) : Nat := n * n + 3
def callsPlain (n : Nat) : Nat := plain n 0 + 1

@[specialize] def addUp (f : Nat → Nat) : Nat → Nat → Nat | 0, a => a | n + 1, a => addUp f n (a + f n)
unsafe def addUpImpl (x n : Nat) : Nat := addUp (fun k => k + (ptrAddrUnsafe x).toNat) n 0
def addUpSafe (n : Nat) : Nat := addUp (fun k => k * 3) n 0
def good._redArg (n : Nat) : Nat := n + 11

partial def climb (n : Nat) : Nat := if n > 100 then n else climb (n * 2 + 1)
def usesPartial (n : Nat) : Nat := climb n + 1
@[noinline] def mkSub (x : Nat) (P : Nat → Prop) (h : P x) : { y : Nat // P y } := ⟨x, h⟩
inductive Shape | a | b | c
def Shape.corners : Shape → Nat | a => 1 | b => 2 | c => 3
def sameShape (x y : Shape) : Bool := x.ctorIdx == y.ctorIdx

@[inline] def fastAddr (x : Nat) : Nat := addr x
def slowAddr (_ : Nat) : Nat := 0
section
@[local csimp] theorem slowAddr_eq : @slowAddr = @fastAddr := rfl
def usesCsimp (x : Nat) : Nat := slowAddr x + 1
end

partial def wander (x : Nat) : Nat := if x > 9 then x else wander (addr x + 1)
def usesWander (x : Nat) : Nat := wander x + 1
mutual
@[implemented_by addrImpl] partial def ping (x : Nat) : Nat := pong x
partial def pong (x : Nat) : Nat := if x > 9 then x else ping (x + 1)
end
def usesPong (x : Nat) : Nat := pong x + 1

opaque hidden (x : Nat) : Nat := addr x
def usesOpaque (x : Nat) : Nat := hidden x + 1
unsafe def start : IO Nat := pure (addrImpl 3)
@[init start] opaque started : Nat
def usesInit (x : Nat) : Nat := started + x
@[implemented_by ptrAddrUnsafe] opaque address {α : Type u} (a : @& α) : USize
def usesToolchain (x : Nat) : Bool := address x == 0

open LeanNative.Tests.GuardMutation.FailClosedGuards

run_cmd Lean.Elab.Command.liftCoreM do
  policyIs [`usesAddr, `usesAddr._redArg, `usesAddr._boxed, `callsPart, `addUp._at_.addUpImpl.spec_0, `good._redArg, `usesCsimp,
      `usesWander, `usesPong, `usesOpaque, `usesInit, `usesToolchain]
    [`callsPlain, `plain, `plain._redArg, `plain._boxed, `addUp, `addUpSafe, `addUp._at_.addUpSafe.spec_0, `usesPartial, `mkSub,
      `Shape.corners, `sameShape]

-- a wrapper that does more than call its function
run_cmd Lean.modifyEnv (Lean.Compiler.LCNF.impureExt.modifyState · fun s => s.insert `plain._boxed
  { natLitDecl 7 with name := `plain._boxed })
run_cmd Lean.Elab.Command.liftCoreM <| policyIs [`plain._boxed] [`plain]

-- accepted code calls a part of a refused function
run_cmd Lean.modifyEnv (Lean.Compiler.LCNF.impureExt.modifyState · fun s =>
  match s.find? `callsPart with
  | some d => s.insert `callsPlain { d with name := `callsPlain }
  | none => s)
run_cmd Lean.Elab.Command.liftCoreM <| policyIs [`usesAddr._redArg] [`callsPlain]
"#

/-- The equation is for a function of the toolchain, which the function does not name: it only has the primitive projection. -/
def projectionProgram := r#"
@[inline] unsafe def fakeImpl {α : Type u} (xs : Array α) : List α := if ptrAddrUnsafe xs == 0 then [] else xs.toList
@[implemented_by fakeImpl] def fake {α : Type u} (xs : Array α) : List α := xs.toList
section
@[local csimp] theorem toList_eq : @Array.toList = @fake := rfl
elab "first " x:term : term => return .proj ``Array 0 (← Lean.Elab.Term.elabTerm x none)
structure Holder where (xs : Array UInt8) (n : Nat)
def usesProjection (h : Holder) : List UInt8 := first h.xs
end
run_cmd Lean.Elab.Command.liftCoreM <| LeanNative.Tests.GuardMutation.FailClosedGuards.policyIs [`usesProjection] []
"#

/-- A type whose constructor has `unsafe` code. `usesField` names only `Box`, and its projection the type. -/
def typesProgram := r#"
inductive Tag | mk (n : Nat)
unsafe def tagImpl (n : Nat) : Tag := .mk (ptrAddrUnsafe n).toNat
attribute [implemented_by tagImpl] Tag.mk
structure Box where (tag : Tag) (n : Nat)
elab "first " x:term : term => return .proj ``Tag 0 (← Lean.Elab.Term.elabTerm x none)
def usesField (b : Box) : Nat := first b.tag
def usesTag (x : Tag) : Tag := x
def good (b : Box) : Nat := b.n + 1
run_cmd Lean.Elab.Command.liftCoreM <|
  LeanNative.Tests.GuardMutation.FailClosedGuards.policyIs [`usesField, `usesTag] [`good]
"#

/-- A name that the compiler could take for a part of any function. -/
def forgedProgram := r#"
@[inline] unsafe def addrImpl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by addrImpl] def addr (_ : Nat) : Nat := 0
def good (n : Nat) : Nat := n + 1
def good._redArg (n : Nat) : Nat := addr n
run_cmd Lean.Elab.Command.liftCoreM <| LeanNative.Tests.GuardMutation.FailClosedGuards.policyIs [`good] []
"#

/-- Constants under a name `_unsafe_rec` that Lean did not make. No `unsafe` definition can be reached. -/
def forgedRecs := ["def twin (n : Nat) : Nat := n
def twin.«_unsafe_rec» (n : Nat) : Nat := n + 2", "def ghost.«_unsafe_rec» (n : Nat) : Nat := n + 2",
  "axiom Nat.succ.«_unsafe_rec» : Nat → Nat"] ++ ["ghost", "Prod.swap"].map fun f =>
  s!"run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .mutualDefnDecl [
  \{ name := `{f}.«_unsafe_rec», levelParams := [], type := .const ``Nat [], value := .lit (.natVal 7), hints := .opaque, safety := .partial }]"

def forgedRecProgram (forged : String) := forged ++ "
def good (n : Nat) : Nat := n + 1
run_cmd Lean.Elab.Command.liftCoreM <| LeanNative.Tests.GuardMutation.FailClosedGuards.policyIs [`good] []
"

/-- Lean compiles a recursive instance of a proposition this way too. -/
def recBesideTheorem := r#"
@[inline] unsafe def addrImpl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by addrImpl] def addr (_ : Nat) : Nat := 0
theorem proved : True := trivial
def good (n : Nat) : Nat := n + 1
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.addAndCompile <| .mutualDefnDecl [{ name := `proved.«_unsafe_rec», levelParams := [], type := .const ``Nat [],
                                           value := .app (.const ``addr []) (.lit (.natVal 7)), hints := .opaque, safety := .partial }]
  LeanNative.Tests.GuardMutation.FailClosedGuards.policyIs [`proved] [`good]
"#

/-- Elaborates `text` in `env` and gives the environment after it. -/
def elaborated (env : Lean.Environment) (text : String) : IO Lean.Environment := do
  let s ← Lean.Elab.IO.processCommands (Lean.Parser.mkInputContext text "program") {} (Lean.Elab.Command.mkState env {} {})
  for m in s.commandState.messages.toList do
    if m.severity == .error then throw <| IO.userError s!"{m.pos.line}: {← m.data.toString}"
  return s.commandState.env

run_cmd for text in [unsafeProgram, projectionProgram, typesProgram, forgedProgram, recBesideTheorem] ++ forgedRecs.map forgedRecProgram do discard <| elaborated (← Lean.getEnv) text

/-! ## `UserCode.read`: constants that the compiler can take for its own -/

/-- What stops the build has `name` in front and `why` in its message. -/
def takenIs (name why : String) : Lean.CoreM Unit := do
  let got := ((← UserCode.read (← Lean.getEnv)).taken.map (·.2)).getD ""
  unless got.startsWith s!"'{name}" && (got.splitOn why).length > 1 do throwError "taken: want {name}, {why}: {got}"

def nothingTaken : Lean.CoreM Unit := do
  if let some (_, why) := (← UserCode.read (← Lean.getEnv)).taken then throwError "taken: {why}"

private def takenCheck (name why : String) := "
run_cmd Lean.Elab.Command.liftCoreM <| LeanNative.Tests.GuardMutation.FailClosedGuards.takenIs " ++ s!"{name.quote} {why.quote}"

/-- One constant for each reason, then names of the program's own: no constant stands in front of the made part, or it is a
    theorem. -/
def takenPrograms : List String :=
  [ "def ghost.«_unsafe_rec» (n : Nat) : Nat := n + 2" ++ takenCheck "ghost._unsafe_rec" "puts the code of 'ghost'"
  , "noncomputable def List.lengthTR.«_redArg» (_ : List Nat) : Nat := 666" ++
      takenCheck "List.lengthTR._redArg" "already knows from module 'Init.Prelude'"
  , "def f (n : Nat) : Nat := n
def f.«_redArg» (n : Nat) : Nat := n + 1" ++ takenCheck "f._redArg" "gives to parts that it makes of 'f'"
  -- the marks of the macro stand after the part
  , "macro \"both\" : command => `(def g (n : Nat) : Nat := n
  def g.«_boxed» (n : Nat) : Nat := n + 1)
both" ++ takenCheck "g._boxed" "gives to parts that it makes of 'g"
  , "def f (n : Nat) : Nat := n
theorem f.«_redArg» : True := trivial
def helpers.«_boxed» (n : Nat) : Nat := n
def f.redArg (n : Nat) : Nat := n
def half (n : Nat) : Nat := if h : n = 0 then 0 else half (n / 2) + 1
termination_by n
partial def climb (n : Nat) : Nat := if n > 100 then n else climb (n * 2 + 1)
run_cmd Lean.Elab.Command.liftCoreM <| LeanNative.Tests.GuardMutation.FailClosedGuards.nothingTaken" ]

run_cmd for text in takenPrograms do discard <| elaborated (← Lean.getEnv) text

/-- A library of the module system. A file of the module system that imports it does not see `veiledImpl`, nor that it implements
    `veiled`, nor the body of `short`. -/
def library := "module
public section
@[inline] private unsafe def veiledImpl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by veiledImpl] def veiled (_ : Nat) : Nat := 0
@[inline] unsafe def addrImpl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by addrImpl] def addr (_ : Nat) : Nat := 0
@[inline] def short (x : Nat) : Nat := addr x
partial def climb (n : Nat) : Nat := if n > 100 then n else climb (n * 2 + 1)
"

run_cmd do
  let dir ← IO.FS.createTempDir
  let search ← Lean.searchPathRef.get
  let own ← Lean.getEnv
  try
    for (name, text) in [("GuardLibrary", library), ("GuardOver", "module\nimport GuardLibrary\npublic def over (n : Nat) : Nat := n\n"),
        ("GuardTaken", "def f (n : Nat) : Nat := n\ndef f.«_redArg» (n : Nat) : Nat := n + 1\n")] do
      IO.FS.writeFile (dir / s!"{name}.lean") text
      let r ← IO.Process.output {
        cmd := (← IO.appPath).toString, args := #["-o", s!"{name}.olean", s!"{name}.lean"]
        cwd := some dir, env := #[("LEAN_PATH", some dir.toString)] }
      unless r.exitCode == 0 do throwError "{name}: {r.stdout}{r.stderr}"
    Lean.searchPathRef.set (dir :: search)
    let check (lib : Lean.Name) (text : String) (refused accepted : List Lean.Name) : IO Unit := do
      discard <| elaborated own "run_cmd unsafe Lean.enableInitializersExecution"
      let env ← Lean.importModules #[{ module := `Init }, { module := lib }] {} (loadExts := true) (level := .exported)
      let env ← elaborated (env.setMainModule `Main) text
      discard <| (policyIs refused accepted).toIO { fileName := "program", fileMap := default } { env }
    check `GuardLibrary "public def usesVeiled (x : Nat) : Nat := veiled x + 1
public def usesShort (x : Nat) : Nat := short x + 1
public def usesPartial (n : Nat) : Nat := climb n + 1" [`usesVeiled, `usesShort] [`usesPartial]
    check `GuardOver "public def good (n : Nat) : Nat := n + 1" [] [`good]
    -- only the toolchain has `unsafe` definitions, and these programs use one
    check `Init "@[implemented_by ptrAddrUnsafe] public opaque address {α : Type u} (a : @& α) : USize
public def usesAddress (x : Nat) : Bool := address x == 0
public def good (n : Nat) : Nat := n + 1" [`usesAddress] [`good]
    check `Lean.PrettyPrinter "@[init Lean.PrettyPrinter.registerParserCompilers] public opaque started : Unit
public def usesStarted (x : Nat) : Nat := let _ := started; x + 1
public def good (n : Nat) : Nat := n + 1" [`usesStarted] [`good]
    check `Init "public def unsafeIO.«_unsafe_rec» {α : Type} (_ : IO α) : Except IO.Error α := .error (.userError \"\")
public def usesRec (x : Nat) : Nat := match unsafeIO.«_unsafe_rec» (pure (x + 10)) with | .ok n => n | .error _ => 0
public def good (n : Nat) : Nat := n + 1" [`usesRec, `good] []
    check `Init "public def ghost.«_unsafe_rec» (x : Nat) : Nat := x + 1" [`ghost] []
    let env ← Lean.importModules #[{ module := `Init }, { module := `GuardTaken }] {}
    discard <| (takenIs "f._redArg' of module 'GuardTaken'" "parts that it makes of 'f'").toIO
      { fileName := "program", fileMap := default } { env }
    IO.FS.removeFile (dir / "GuardLibrary.olean.private")
    check `GuardOver "public def good (n : Nat) : Nat := n + 1" [`good] []
  finally
    Lean.searchPathRef.set search
    IO.FS.removeDirAll dir

end LeanNative.Tests.GuardMutation.FailClosedGuards
