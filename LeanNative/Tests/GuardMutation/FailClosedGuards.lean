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

The program is a string: its definitions exist only while it is checked. -/

/-- `policyDecls` refuses these and accepts those. -/
def policyIs (refused accepted : List Lean.Name) : Lean.CoreM Unit := do
  let decls ← policyDecls
  for (name, want) in refused.map (·, false) ++ accepted.map (·, true) do
    unless (decls.find? (·.name == name)).map (·.safe) == some want do throwError "{name}: want {want}"

def unsafeProgram := r#"
@[inline] unsafe def addrImpl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by addrImpl] def addr (_ : Nat) : Nat := 0
@[noinline] def usesAddr (x _unused : Nat) : Nat := addr x + 1
def callsPart (x : Nat) : Nat := usesAddr x 0 + 1

@[specialize] def addUp (f : Nat → Nat) : Nat → Nat → Nat | 0, a => a | n + 1, a => addUp f n (a + f n)
unsafe def addUpImpl (x n : Nat) : Nat := addUp (fun k => k + (ptrAddrUnsafe x).toNat) n 0
def addUpSafe (n : Nat) : Nat := addUp (fun k => k * 3) n 0

@[inline] def fastAddr (x : Nat) : Nat := addr x
def slowAddr (_ : Nat) : Nat := 0
section
@[local csimp] theorem slowAddr_eq : @slowAddr = @fastAddr := rfl
def usesCsimp (x : Nat) : Nat := slowAddr x + 1
end

class Sized (α : Type) where size : α → Nat
structure Pair where (sized : Sized Nat) (n : Nat)
@[noinline] unsafe def sizedImpl : Sized Nat := ⟨addrImpl⟩
@[implemented_by sizedImpl, reducible] def sized : Sized Nat := ⟨fun _ => 0⟩
def usesInstance (x : Nat) : Nat := sized.size x + 1
@[noinline] unsafe def pairImpl : Pair := ⟨⟨addrImpl⟩, 1⟩
@[implemented_by pairImpl] def pair : Pair := ⟨⟨fun _ => 0⟩, 1⟩
def usesPair (x : Nat) : Nat := pair.sized.size x + 1

@[specialize] unsafe def stepUpImpl (f : Nat → Nat) (x : Nat) : Nat → Nat | 0 => (ptrAddrUnsafe x).toNat | n + 1 => stepUpImpl f (f x) n
@[implemented_by stepUpImpl] def stepUp (_ : Nat → Nat) (_ _ : Nat) : Nat := 0
def usesStepUp (x n : Nat) : Nat := stepUp (· + 1) x n
@[specialize] partial def climb (f : Nat → Nat) (n : Nat) : Nat := if n > 100 then addr n else climb f (f n)
def usesPartial (n : Nat) : Nat := climb (· * 2 + 1) n
@[inline_if_reduce] unsafe def reducedImpl (x : Nat) : Nat → Nat | 0 => (ptrAddrUnsafe x).toNat | n + 1 => reducedImpl x n
@[implemented_by reducedImpl] def reduced (_ _ : Nat) : Nat := 0
def usesReduced (x : Nat) : Nat := reduced x 2

@[noinline] unsafe def apartImpl (x : Nat) : UInt64 := (ptrAddrUnsafe x).toUInt64
@[implemented_by apartImpl] def apart (_ : Nat) : UInt64 := 0
def usesApart (x : Nat) : UInt64 := apart x + 1
def good._redArg (n : Nat) : Nat := n + 11

open LeanNative.Tests.GuardMutation.FailClosedGuards

run_cmd Lean.Elab.Command.liftCoreM do
  policyIs [`usesAddr, `usesAddr._redArg, `addUp._at_.addUpImpl.spec_0, `usesCsimp, `usesInstance, `usesPair, `usesStepUp,
      `usesPartial, `usesReduced, `good._redArg]
    [`callsPart, `addUp, `addUpSafe, `addUp._at_.addUpSafe.spec_0, `usesAddr._boxed, `usesApart]

-- a wrapper that does more than call its function
run_cmd Lean.modifyEnv (Lean.Compiler.LCNF.impureExt.modifyState · fun s => s.insert `forged._boxed
  { natLitDecl 7 with name := `forged._boxed })
run_cmd Lean.Elab.Command.liftCoreM <| policyIs [`forged._boxed] [`usesApart]

-- `inline` unfolds also what is `noinline`
mutual
@[noinline] def kept (x : Nat) : Nat := addr x + 1
def usesInline (x : Nat) : Nat := inline (kept x) + 1
end
run_cmd Lean.Elab.Command.liftCoreM <| policyIs [`usesInline] [`addUpSafe]
"#

run_cmd do
  let input := Lean.Parser.mkInputContext unsafeProgram "unsafeProgram"
  let s ← Lean.Elab.IO.processCommands input {} (Lean.Elab.Command.mkState (← Lean.getEnv) {} {})
  for m in s.commandState.messages.toList do
    if m.severity == .error then throwError "{m.pos.line}: {m.data}"

end LeanNative.Tests.GuardMutation.FailClosedGuards
