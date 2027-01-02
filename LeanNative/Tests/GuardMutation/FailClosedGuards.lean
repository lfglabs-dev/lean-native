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
def policyIs (refused accepted : List Lean.Name) (read? : Option UserCode := none) : Lean.CoreM Unit := do
  let decls ← policyDecls read?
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

/-- Constants under a name `_unsafe_rec` in a form that Lean does not give them. No `unsafe` definition can be reached. -/
def forgedRecs := ["def twin (n : Nat) : Nat := n
def twin.«_unsafe_rec» (n : Nat) : Nat := n + 2", "def ghost.«_unsafe_rec» (n : Nat) : Nat := n + 2",
  "axiom Nat.succ.«_unsafe_rec» : Nat → Nat"] ++ ["ghost", "Prod.swap"].map fun f =>
  s!"run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .mutualDefnDecl [
  \{ name := `{f}.«_unsafe_rec», levelParams := [], type := .const ``Nat [], value := .lit (.natVal 7), hints := .opaque, safety := .partial }]"

def forgedRecProgram (forged : String) := forged ++ "
def good (n : Nat) : Nat := n + 1
run_cmd Lean.Elab.Command.liftCoreM <| LeanNative.Tests.GuardMutation.FailClosedGuards.policyIs [`good] []
"

/-- Lean compiles a recursive instance of a proposition this way too. This one has another type, so that `isForgedRec` holds of it; here
    it is the policy alone that refuses it. -/
def recBesideTheorem := r#"
@[inline] unsafe def addrImpl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by addrImpl] def addr (_ : Nat) : Nat := 0
theorem proved : True := trivial
def good (n : Nat) : Nat := n + 1
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.addAndCompile <| .mutualDefnDecl [{ name := `proved.«_unsafe_rec», levelParams := [], type := .const ``Nat [],
                                           value := .app (.const ``addr []) (.lit (.natVal 7)), hints := .opaque, safety := .partial }]
  let user ← LeanNative.IR.LCNFIngest.UserCode.read (← Lean.getEnv)
  LeanNative.Tests.GuardMutation.FailClosedGuards.policyIs [`proved] [`good] (some { user with refuseAll := false })
"#

/-- Elaborates `text` in `env` and gives the environment after it. -/
def elaborated (env : Lean.Environment) (text : String) : IO Lean.Environment := do
  let s ← Lean.Elab.IO.processCommands (Lean.Parser.mkInputContext text "program") {} (Lean.Elab.Command.mkState env {} {})
  for m in s.commandState.messages.toList do
    if m.severity == .error then throw <| IO.userError s!"{m.pos.line}: {← m.data.toString}"
  return s.commandState.env

run_cmd for text in [unsafeProgram, projectionProgram, typesProgram, forgedProgram, recBesideTheorem] ++ forgedRecs.map forgedRecProgram do discard <| elaborated (← Lean.getEnv) text

/-! ## `isForgedRec` -/

/-- Adds `n` as Lean adds the source of a recursive function. -/
def addPartial (n : Lean.Name) (type value : Lean.Expr) (levels : List Lean.Name := []) : Lean.CoreM Unit :=
  Lean.addDecl <| .mutualDefnDecl [{ name := n, levelParams := levels, type, value, hints := .opaque, safety := .partial, all := [n] }]

/-- `bad…` have a forged `_unsafe_rec`, `good…` one that gives no other value than a theorem can know. Lean makes those from `goodHalf` on:
    the three ways to define by recursion, where proofs in the body can differ from the source, and `partial`. -/
def recProgram := r#"
open Lean LeanNative.IR.LCNFIngest LeanNative.Tests.GuardMutation.FailClosedGuards
noncomputable def badConst : Nat → Nat | 0 => 1 | n + 1 => badConst n
noncomputable def badCallsItself : Nat → Nat | 0 => 1 | n + 1 => badCallsItself n
noncomputable def badNoRecursion (_ : Nat) : Nat := 1
theorem badSafe : True := trivial
def badSafe._unsafe_rec : True := trivial
theorem badLevels.{u, v} : PUnit.{u} → PUnit.{v} → True := fun _ _ => trivial
opaque badType : Nat
opaque badAxiom : Nat
axiom badAxiom._unsafe_rec : Nat
instance : Nonempty { n : Nat // n = 1 } := ⟨1, rfl⟩
noncomputable opaque badFalse : { n : Nat // n = 1 }
-- Lean keeps a source for this one
noncomputable opaque badRecord (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => badRecord n
-- the owner is no safe constant: with the first of these the kernel takes a body of type `False`
unsafe def badUnsafe : False := badUnsafe
theorem goodProof : True := trivial
opaque goodOpaque : Nat
run_cmd Elab.Command.liftCoreM do
  let N := mkConst ``Nat
  let on (body : Expr) := mkLambda `n .default N body
  let NN := mkForall `n .default N N
  addPartial `badConst._unsafe_rec NN (on (mkNatLit 99))
  addPartial `badCallsItself._unsafe_rec NN (on (mkApp4 (mkConst ``cond [1]) N (mkConst ``true) (mkNatLit 99)
    (mkApp (mkConst `badCallsItself._unsafe_rec) (.bvar 0))))
  addPartial `badNoRecursion._unsafe_rec NN (on (mkNatLit 99))
  addPartial `trivial._unsafe_rec (mkConst ``True) (mkConst ``True.intro) -- a proof, but of another module
  addPartial `badLevels._unsafe_rec (← getConstInfo `badLevels).type (mkConst `badLevels [.param `u, .param `v]) [`v, `u]
  addPartial `badType._unsafe_rec (mkConst ``Bool) (mkConst ``true)
  -- a `partial` constant of type `False` puts 99 into a type of which a theorem says that it holds only 1
  addPartial `falseFor (mkConst ``False) (mkConst `falseFor)
  let type := (← getConstInfo `badFalse).type
  addPartial `badFalse._unsafe_rec type (mkApp4 (mkConst ``Subtype.mk [1]) N type.appArg! (mkNatLit 99)
    (mkApp2 (mkConst ``False.elim [0]) (mkApp type.appArg! (mkNatLit 99)).headBeta (mkConst `falseFor)))
  addPartial `badRecord._unsafe_rec NN (on (mkNatLit 99))
  addPartial `badUnsafe._unsafe_rec (mkConst ``False) (mkConst `badUnsafe._unsafe_rec)
  addPartial `falseFor._unsafe_rec (mkConst ``False) (mkConst `falseFor._unsafe_rec)
  addPartial `goodProof._unsafe_rec (mkConst ``True) (mkConst ``True.intro)
  addPartial `goodOpaque._unsafe_rec N (mkNatLit 99)
def goodHalf (n : Nat) : Nat := if h : n = 0 then 0 else goodHalf (n / 2) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
mutual
def goodEven : Nat → Bool | 0 => true | n + 1 => goodOdd n
def goodOdd : Nat → Bool | 0 => false | n + 1 => goodEven n
end
def goodFixpoint (n : Nat) : Option Nat := if n > 100 then some n else goodFixpoint (n * 2 + 1)
partial_fixpoint
def goodAt (xs : Array Nat) (i : Nat) (h : i ≤ xs.size) : Nat :=
  if h' : i < xs.size then xs[i]'(by omega) + goodAt xs (i + 1) (by omega) else 0
termination_by xs.size - i
-- Lean makes the `let` in the type of the function a `have`, and not in that of its `_unsafe_rec`
def goodLet (x : Nat) : (let a := Nat; a) := match x with | 0 => let b := Nat; (0 : b) | n + 1 => goodLet n
opaque goodRecord (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => goodRecord n
partial def goodClimb (n : Nat) : Nat := if n > 100 then n else goodClimb (n * 2 + 1)
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let recs := env.constants.map₂.toList.filter fun (n, _) => (Compiler.isUnsafeRecName? n).isSome && n.getPrefix.getRoot != `LeanNative
  for (n, info) in recs do
    unless isForgedRec env info == !(toString n).startsWith "good" do throwError "{n}: forged is {isForgedRec env info}"
  unless recs.length == 22 do throwError "{recs.map (·.1)}"
"#

run_cmd discard <| elaborated (← Lean.getEnv) recProgram

-- `sameButProofs`: `p` is a theorem, `q` is not. It goes through every form of an expression.
run_cmd Lean.Elab.Command.liftCoreM do
  let c (n : Lean.Name) : Lean.Expr := .const n []
  let (p, q, x, y) := (c ``Nat.two_pos, c `other, c ``Nat.zero, c ``Nat)
  let forms : List (Lean.Expr → Lean.Expr) := [id, .app x, (.app · x), .mdata {}, (.lam `n · x .default), (.lam `n x · .default),
    (.forallE `n · x .default), (.forallE `n x · .default), (.letE `n · x x false), (.letE `n x · x false), (.letE `n x x · false), .proj ``Prod 0]
  let same (a b : Lean.Expr) : Lean.CoreM Bool := return ((sameButProofs (← Lean.getEnv) a b).run' {}).run
  for (form, i) in forms.zipIdx do
    unless (← same (form q) (form p)) && !(← same (form p) (form q)) && !(← same (form x) (form y)) do throwError "form {i}"
  unless (← same q (.mdata {} p)) && (← same (.app (.mdata {} x) q) (.app x p)) && (← same q (.app p x)) do throwError "marks, arguments"
  for (a, b) in [(.lit (.natVal 1), .lit (.natVal 2)), (.lit (.strVal "a"), .lit (.strVal "b")), (.const ``List [0], .const ``List [1]), (.sort 0, .sort 1)] do
    if (← same a b) || (← same (.app a q) (.app b p)) || !(← same (.app a q) (.app a p)) then throwError "{a}, {b}"
  if (← same (.proj ``Prod 0 q) (.proj ``Prod 1 p)) || (← same (.proj ``Prod 0 q) (.proj ``Sigma 0 p)) then throwError "another field"

/-! ## `madeOwner?` -/

/-- `(constants, a name, the constant of which the compiler could make a part with this name)` -/
def owners : List (List Lean.Name × Lean.Name × Option Lean.Name) :=
  let m (n : Lean.Name) := Lean.addMacroScope `M n 1
  let f := `f
  (["_redArg", "_boxed", "_lam_0", "_elam_12", "_closed_3", "_boxed_const_1"].map fun part => ([f], .str f part, some f)) ++
  [ ([f], `f._at_.g.spec_0, some f), ([f], `f._at_.h._at_.g.spec_2.spec_1, some f), ([`g._at_.h], `g._at_.h._at_.f.spec_0, some `g._at_.h)
  -- a part of a part, also of one that the program declares
  , ([f], `f._lam_0._redArg._boxed, some f), ([f, `f._redArg], `f._redArg._boxed, some `f._redArg)
  , ([f], `f._at_.g._at_.spec_0, some f), ([f], `f._at_._at_.spec_0, some f)
  -- a number in the name of the function
  , ([.num f 3], .str (.num f 3) "_redArg", some (.num f 3)), ([f], .str (.num f 3) "_redArg", none)
  -- the marks of a macro behind the part, and before the last one
  , ([m f], m `f._redArg, some (m f)), ([m f], m `f._lam_0._boxed, some (m f)), ([m f], .str (m `f._redArg) "_boxed", some (m f))
  , ([m f], .str (((m `f._elam_0).str "_at_").appendCore (m `h)) "spec_1", some (m f)), ([f], m `f._redArg, none), ([m f], `f._redArg, none) ] ++
  -- names of the program's own
  ([`f._redArgs, `f._redArg.x, `f._boxedLunch, `f._lam_helper, `f._lam_, `f._lam_00, `f._elam_x, `f._closed_form, `f._boxed_const_x, `f._at_, `f._at_.g, `f._at_x.g.spec_0,
    `f._at_.g.spec_x, `f._at_.spec_0, `f.spec_0, `f._redArg.g, `g._redArg, `_redArg].map ([f], ·, none))

run_cmd for (constants, name, want) in owners do Lean.Elab.Command.liftCoreM <| Lean.withoutModifyingEnv do
  for n in constants do Lean.addDecl <| .axiomDecl { name := n, levelParams := [], type := .sort 0, isUnsafe := false }
  let got := madeOwner? (← Lean.getEnv) name
  unless got == want do throwError "{constants}, {name}: {got}"

open Lean (Name) in
open Lean.Compiler.LCNF (Code LetValue FunDecl) in
-- `codeNames`: one code for each place where a constant can stand, also inside a function, and one that names none
run_cmd
  let (v, n, other) := (Lean.FVarId.mk `v, `hidden, Lean.mkConst `other)
  let done : Code .pure := .return v
  let bind (type : Lean.Expr) (value : LetValue .pure) : Code .pure := .let ⟨v, `x, type, value⟩ done
  let fn (type : Lean.Expr) (value : Code .pure) : FunDecl .pure := ⟨v, `x, #[], type, value⟩
  let alt (type : Name) (ctor : Name) (field : Lean.Expr) : Code .pure := .cases ⟨type, other, v, #[.alt ctor #[⟨v, `x, field, false⟩] done, .default done]⟩
  let named : List (Code .pure) := [ bind other (.const n [] #[]), bind (.const n []) .erased, bind (.proj n 0 other) .erased, bind other (.proj n 0 v), bind other (.const `f [] #[.type (.const n [])])
    , .fun (fn (.const n []) done) done, .jp (fn (.const n []) done) done, .fun (fn other (bind other (.const n [] #[]))) done
    , alt n `c other, alt `t n other, alt `t `c (.const n []), .cases ⟨`t, .const n [], v, #[.default done]⟩
    , bind other (.fvar v #[.type (.const n [])]), .jmp v #[.type (.const n [])], .unreach (.const n []) ]
  for (code, i) in named.zipIdx do unless codeNames n code && !codeNames `absent code do Lean.logError m!"code {i}"
  for (name, code) in [(`cases, alt `t `c other), (``UInt8.ofNat, bind other (.lit (.uint8 1))), (``lcErased, bind other .erased)] do
    if codeNames name code then Lean.logError m!"{name}"

/-! ## `UserCode.read`: constants that the compiler can take for another -/

/-- The message starts with `start` and has `why` in it. -/
def takenIs (start why : String) : Lean.CoreM Unit := do
  let got := ((← UserCode.read (← Lean.getEnv)).taken.map (·.2)).getD ""
  unless got.startsWith start && (got.splitOn why).length > 1 do throwError "taken: want {start}, {why}: {got}"

def nothingTaken : Lean.CoreM Unit := do
  if let some (_, why) := (← UserCode.read (← Lean.getEnv)).taken then throwError "taken: {why}"

private def takenCheck (name why : String) := "
run_cmd Lean.Elab.Command.liftCoreM <| LeanNative.Tests.GuardMutation.FailClosedGuards.takenIs " ++ s!"{s!"'{name}".quote} {why.quote}"

/-- One constant for each reason, then names of the program's own: no constant stands in front of the made part, or it is a proof. -/
def takenPrograms : List String :=
  [ "def ghost.«_unsafe_rec» (n : Nat) : Nat := n + 2" ++ takenCheck "ghost._unsafe_rec" "puts the code of 'ghost'"
  , "noncomputable def List.lengthTR.«_redArg» (_ : List Nat) : Nat := 666" ++
      takenCheck "List.lengthTR._redArg" "already knows from module 'Init.Prelude', as a part of 'List.lengthTR'"
  , "def f (n : Nat) : Nat := n
def f.«_redArg» (n : Nat) : Nat := n + 1" ++ takenCheck "f._redArg" "gives to parts that it makes of 'f'"
  -- an axiom can have code
  , "def f (n : Nat) : Nat := n
@[extern \"other\"] axiom f.«_boxed» (n : Nat) : Nat" ++ takenCheck "f._boxed" "gives to parts that it makes of 'f'"
  -- a proof gives no code, unless it is `extern` or `export`
  , "def f (n : Nat) : Nat := n
@[extern \"other\"] axiom f.«_redArg» : Nat → True" ++ takenCheck "f._redArg" "gives to parts that it makes of 'f'"
  , "def f (n : Nat) : Nat := n
@[extern \"other\"] theorem f.«_redArg» (_ : Nat) : True := trivial" ++ takenCheck "f._redArg" "gives to parts that it makes of 'f'"
  , "def f (n : Nat) : Nat := n
@[export other] theorem f.«_redArg» (_ : Nat) : True := trivial" ++ takenCheck "f._redArg" "gives to parts that it makes of 'f'"
  -- nor has it parts, with the same exception
  , "@[extern \"other\"] theorem f (_ : Nat) : True := trivial
def f.«_boxed» (n : Nat) : Nat := n" ++ takenCheck "f._boxed" "gives to parts that it makes of 'f'"
  , "theorem proof : True := trivial
def proof.«_redArg» : Nat := 7
def f (n : Nat) : Nat := n
def f.«_at_».spec_0 : Nat := 7
theorem f.«_redArg» : True := trivial
axiom f.«_boxed» : True
set_option linter.defProp false in def f.«_lam_23» : True := trivial
opaque f.«_elam_1» : True := trivial
def helpers.«_boxed» (n : Nat) : Nat := n
def f.redArg (n : Nat) : Nat := n
def f.«_boxedLunch» (n : Nat) : Nat := n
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

/-- They import only `Init.Prelude`: a process never frees what it imports.
    Libraries of the program's own package (`Guard…`) and of packages `A`, `B`, `C`. Those with `Over` import one that they hide. -/
def packages : List (String × String) :=
  let helper (k : Nat) := s!"module\nprelude\npublic import Init.Prelude\n@[noinline] public def helper (n : Nat) : Nat := n.add {k}\n"
  let over (modules : List String) (text : String) := "module\nprelude\npublic import Init.Prelude\n" ++ String.join (modules.map (s!"import {·}\n")) ++ text
  [ ("GuardKnown", "prelude\nimport Init.Prelude\nnoncomputable def List.lengthTR._redArg (n : Nat) : Nat := n\n")
  , ("GuardHelper", helper 50), ("GuardOverHelper", over ["GuardHelper"] "public def overGuard (n : Nat) : Nat := n\n")
  , ("AHelper", helper 60), ("AOverHelper", over ["AHelper"] "public def overA (n : Nat) : Nat := n\n")
  , ("BHelper", helper 70), ("BOverHelper", over ["BHelper"] "public def overB (n : Nat) : Nat := n\n")
  -- the name that it hides stands in what it shows to the compiler
  , ("AImplemented", over ["AHelper"] "@[implemented_by helper] public def implemented (n : Nat) : Nat := n.add 60\n")
  , ("ACode", over ["AHelper"] "public def short (n : Nat) : Nat := helper n\n@[expose] public def code (n : Nat) : Nat := short n\n")
  -- the compiler takes the unused argument away after it has saved a first form of the code; others see only the code of
  -- a short function with a public body
  , ("AUnused", "module\nprelude\npublic import Init.Prelude\n@[noinline] public def unused (n _m : Nat) : Nat := n.add 60\n")
  , ("AFirst", over ["AUnused"] "public def short (n m : Nat) : Nat := unused n m\n@[expose] public def first (n m : Nat) : Nat := short n m\n")
  , ("ASecond", over ["AUnused"] "public def short (n : Nat) : Nat := unused n 0\n@[expose] public def second (n : Nat) : Nat := short n\n")
  -- two with what the other can not show
  , ("CTaken", "module\nprelude\npublic import Init.Prelude\npublic def g (n : Nat) : Nat := n\npublic def g._redArg (n : Nat) : Nat := n.add 1\n")
  , ("COverTaken", over ["CTaken"] "public def overTaken (n : Nat) : Nat := n\n")
  , ("COverAll", over ["AOverHelper", "BOverHelper", "COverTaken"] "public def overAll (n : Nat) : Nat := n\n")
  , ("COverOver", over ["COverTaken"] "public def overOver (n : Nat) : Nat := n\n")
  , ("COverBoth", over ["AOverHelper", "BOverHelper"] "public def overBoth (n : Nat) : Nat := n\n")
  , ("COwnTaken", over ["AOverHelper", "BOverHelper"] "public def k (n : Nat) : Nat := n\npublic def k._redArg (n : Nat) : Nat := n.add 1\n")
  , ("CHelper", over ["AImplemented"] "@[noinline] public def helper (n : Nat) : Nat := n.add 80\n")
  -- a library can use a name that another package hides from it, but not one that it sees
  , ("CPart", over ["AOverHelper"] "public def helper._redArg (n : Nat) : Nat := n.add 1\n")
  , ("COwnHelper", over ["AOverHelper"] "@[noinline] public def helper (n : Nat) : Nat := n.add 1\n")
  , ("CSeesPart", over ["AHelper"] "public def helper._redArg (n : Nat) : Nat := n.add 1\n")
  , ("COverPart", over ["AOverHelper", "CPart"] "public def overPart (n : Nat) : Nat := n\n"), ("CPlain", "prelude\nimport COverPart\n")
  -- code that names the `helper` of its own package, and code that names a hidden one and is hidden
  , ("DHelper", helper 90)
  , ("DCode", "module\nprelude\npublic import DHelper\npublic def short (n : Nat) : Nat := helper n\n@[expose] public def code (n : Nat) : Nat := short n\n")
  , ("AUses", over ["AHelper"] "public def uses (n : Nat) : Nat := helper n\n")
  -- code with the artificial `cases` of `Code.toExpr`
  , ("ACases", "module\nprelude\npublic import Init.Prelude\n@[noinline] public def cases (n : Nat) : Nat := n.add 60\n")
  , ("APick", over ["ACases"] "public def short (b : Bool) : Nat := match b with | true => 1 | false => 2\n@[expose] public def pick (b : Bool) : Nat := short b\n")
  -- with `import all` and `meta import` Lean reads more, also of a module that it has met
  , ("EAll", over ["AOverHelper"] "import all AOverHelper\n"), ("EMeta", over ["AOverHelper"] "meta import AOverHelper\n")
  , ("EOver", "module\nprelude\npublic import EAll\npublic import EMeta\n"), ("EPlain", "prelude\nimport EOver\n")
  , ("AxiomA", "prelude\nimport Init.Prelude\naxiom shared : True\n"), ("AxiomB", "prelude\nimport Init.Prelude\naxiom shared : True\n")
  , ("GuardAxioms", "module\nprelude\npublic import Init.Prelude\npublic axiom proof : True\n@[extern \"one\"] public axiom code (n : Nat) : Nat\n")
  , ("GuardOverAxioms", over ["GuardAxioms"] "public def overAxioms (n : Nat) : Nat := n\n") ]

/-- `(level, libraries, program, how the message starts and what is in it)`. At the level `.exported` the program is a `module`. -/
def imported : List (Lean.OLeanLevel × Array Lean.Name × String × Option (String × String)) :=
  let own := "@[noinline] public def helper (n : Nat) : Nat := n.add 1"
  let part := "@[noinline] public def helper._redArg (n : Nat) : Nat := n.add 1"
  let known := some ("'helper' has", "already knows from module 'AHelper'")
  [ (.private, #[`GuardTaken], "", some ("'f._redArg' of module 'GuardTaken'", "parts that it makes of 'f'"))
  , (.private, #[`GuardKnown], "", some ("'List.lengthTR._redArg' of module 'GuardKnown'", "already knows from module 'Init.Prelude'"))
  , (.private, #[`AxiomA, `AxiomB], "", none)
  -- Lean itself does not import two axioms with one name that are not proofs; here it does not see the other
  , (.exported, #[`GuardOverAxioms], "public axiom proof : True", none)
  , (.exported, #[`GuardOverAxioms], "@[extern \"two\"] public axiom code (n : Nat) : Nat", some ("'code' has", "already knows from module 'GuardAxioms'"))
  -- what the program's own package hides counts, what another one hides only if the program can come to it
  , (.exported, #[`GuardOverHelper], own, some ("'helper' has", "already knows from module 'GuardHelper'"))
  , (.exported, #[`GuardOverHelper], part, some ("'helper._redArg' has", "parts that it makes of 'helper'"))
  , (.exported, #[`AOverHelper], own, none), (.exported, #[`AOverHelper], part, none)
  , (.exported, #[`AImplemented], own, known), (.exported, #[`ACode], own, known)
  , (.exported, #[`CPart], "", none), (.exported, #[`COverPart], "", none)
  , (.exported, #[`CSeesPart], "", some ("'helper._redArg' of module 'CSeesPart'", "parts that it makes of 'helper'"))
  , (.private, #[`CSeesPart], "", some ("'helper._redArg' of module 'CSeesPart'", "parts that it makes of 'helper'"))
  -- a file that is no `module` sees what each library hides from the other
  , (.private, #[`COverPart], "", some ("'helper._redArg' of module 'CPart'", "parts that it makes of 'helper'"))
  , (.exported, #[`DCode, `AOverHelper], "", none), (.exported, #[`AUses], own, none)
  , (.exported, #[`APick], "@[noinline] public def cases (n : Nat) : Nat := n.add 1", none)
  , (.exported, #[`AFirst], "@[noinline] public def unused (n _m : Nat) : Nat := n", some ("'unused' has", "already knows from module 'AUnused'"))
  , (.exported, #[`ASecond], "@[noinline] public def unused._redArg (n : Nat) : Nat := n", some ("'unused._redArg' has", "already knows from module 'AUnused'"))
  , (.exported, #[`AHelper], part, some ("'helper._redArg' has", "parts that it makes of 'helper'"))
  -- no environment shows all of these
  , (.exported, #[`AOverHelper, `BOverHelper], own, none), (.exported, #[`COverBoth], own, none), (.exported, #[`ACode, `BOverHelper], "", none)
  , (.exported, #[`AOverHelper, `BOverHelper, `COverTaken], "", some ("'g._redArg' of module 'CTaken'", "parts that it makes of 'g'"))
  , (.exported, #[`COverAll], "", some ("'g._redArg' of module 'CTaken'", "parts that it makes of 'g'"))
  , (.exported, #[`COwnTaken], "", some ("'k._redArg' of module 'COwnTaken'", "parts that it makes of 'k'"))
  , (.exported, #[`CHelper], "", some ("'helper' of module 'CHelper'", "already knows from module 'AHelper'")) ]

run_cmd do
  let dir ← IO.FS.createTempDir
  let search ← Lean.searchPathRef.get
  let own ← Lean.getEnv
  try
    for (name, text) in [("GuardLibrary", library), ("GuardOver", "module\nimport GuardLibrary\npublic def over (n : Nat) : Nat := n\n"),
        ("GuardTaken", "def f (n : Nat) : Nat := n\ndef f.«_redArg» (n : Nat) : Nat := n + 1\n")] ++ packages do
      IO.FS.writeFile (dir / s!"{name}.lean") text
      -- as `lake` tells Lean the package of a module; here it has the first letter of its name, or none
      let package := if name.startsWith "Guard" then "null" else (name.take 1).toString.quote
      IO.FS.writeFile (dir / s!"{name}.json") s!"\{\"name\": \"{name}\", \"package\": {package}, \"isModule\": {text.startsWith "module"},
        \"importArts\": \{}, \"dynlibs\": [], \"plugins\": [], \"options\": \{}}"
      let r ← IO.Process.output {
        cmd := (← IO.appPath).toString, args := #["-o", s!"{name}.olean", s!"{name}.lean", "--setup", s!"{name}.json"]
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
    for (level, imports, text, taken) in imported do
      discard <| elaborated own "run_cmd unsafe Lean.enableInitializersExecution"
      let env ← Lean.importModules (#[{ module := `Init.Prelude }] ++ imports.map ({ module := · })) {} (loadExts := true) (level := level)
      let env ← elaborated (env.setMainModule `Main) text
      let check : Lean.CoreM Unit := match taken with | some (start, why) => takenIs start why | none => nothingTaken
      try discard <| check.toIO { fileName := "program", fileMap := default } { env }
      catch e => Lean.logError m!"{imports}, {text}: {e.toMessageData}"
    -- a compiled program is the one module that is imported, all of it (`importCompiled`)
    for (main, taken) in [(`CPart, none), (`COwnHelper, none), (`CSeesPart, some ("'helper._redArg' of module 'CSeesPart'", "parts that it makes of 'helper'")),
        -- a `module` is checked with what its libraries hide, and another file sees it
        (`COverOver, some ("'g._redArg' of module 'CTaken'", "parts that it makes of 'g'")), (`CPlain, some ("'helper._redArg' of module 'CPart'", "parts that it makes of 'helper'"))] do
      discard <| elaborated own "run_cmd unsafe Lean.enableInitializersExecution"
      let env := (← importCompiled main).setMainModule main
      if env.header.isModule then throwError "{main}: `emitC` takes it for a `module`"
      let check : Lean.CoreM Unit := match taken with | some (start, why) => takenIs start why | none => nothingTaken
      discard <| check.toIO { fileName := "program", fileMap := default } { env }
      unless !(← UserCode.read env).refuseAll do throwError "{main}: all refused"
    -- the modules that `readFor` finds for a module are those that Lean reads when it compiles it
    let full ← Lean.importModules #[{ module := `EPlain }, { module := `ACode }] {} (level := .private)
    let dataOf (m : Lean.Name) := (full.getModuleIdx? m).map (full.header.moduleData[·]!)
    for m in [`EAll, `EMeta, `EOver, `EPlain, `AOverHelper, `ACode] do
      let some data := dataOf m | throwError "{m}"
      let env ← Lean.importModules data.imports {} (level := if data.isModule then .exported else .private)
      let (_, reads) := (readFor dataOf (if data.isModule then 1 else 2) data.imports).run {}
      let (got, want) := (reads.toList.map (·.1) |>.mergeSort Lean.Name.quickLt, env.header.moduleNames.toList.mergeSort Lean.Name.quickLt)
      unless got == want do throwError "{m}: {got}, {want}"
      -- 0 is what Lean reads for the program that runs alone, and 1 only what it reads all of
      for i in env.header.modules do
        let how := reads[i.module]!
        unless (how == 0) == (i.irPhases == .runtime) && (how != 1 || i.importAll) do throwError "{m}: {i.module} is read as {how}"
    IO.FS.removeFile (dir / "GuardLibrary.olean.private")
    check `GuardOver "public def good (n : Nat) : Nat := n + 1" [`good] []
    let env ← Lean.importModules #[{ module := `Init }, { module := `GuardOver }] {} (level := .exported)
    discard <| (takenIs "a library cannot be checked for names of the compiler: " "GuardLibrary").toIO
      { fileName := "program", fileMap := default } { env }
  finally
    Lean.searchPathRef.set search
    IO.FS.removeDirAll dir

end LeanNative.Tests.GuardMutation.FailClosedGuards
