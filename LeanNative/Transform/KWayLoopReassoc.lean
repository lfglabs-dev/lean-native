import LeanNative.IR.LNIR0
import LeanNative.Dataflow.Lower

/-!
# Pass: Superscalar 4-Way Loop Reassociation & $O(\log n)$ Affine Loop Collapsing
(`LeanNative.Transform.KWayLoopReassoc`)

Live production `LNIR0` pass in `Pipeline.defaultPasses` (`BuildExe.optimizeModule` /
`BuildExe.optimizeModuleCore`) consuming the unified Wave-2 monoid / commutative-monoid /
affine-composition foundation in `LeanNative.Dataflow.Recurrence` and `LeanNative.Dataflow.Lower`:

1. **Superscalar 4-Way Interleaved Accumulator Splitting (`kWaySquareBodyParam4` / `kWaySquareBody 4`)**:
   - Rewrites dynamic-bound sequential `squareBodyParam bound init` loops (including the IR
     emitted by `BuildExe --enable-dataflow`'s `wireCheckedDataflowModule`) into a single
     interleaved 4-accumulator superscalar `jp 0 [i, a0, a1, a2, a3]` loop advancing `i += 4` up
     to `(bound >>> 2) <<< 2`, tree-reducing `(a0 + a1) + (a2 + a3)` on exit into a `< 4`-trip
     remainder `jp 1 [j, acc]`.
   - Rewrites closed-bound `squareBody 0 hi init` loops into `kWaySquareBody 4 hi init` whenever
     `4 ≤ hi.toNat` (leaving small `< 4`-trip loops untouched).
2. **$O(\log n)$ Non-Commutative Affine Loop Collapsing (`monoidBinPow AffineU64.comp`)**:
   - Rewrites constant-trip linear-congruential / affine loops `affineLoopBody hi a b init`
     (`for i = 0; i < hi; i += 1: v := a * v + b`, gated at `2 ≤ hi.toNat`) into straight-line
     `affineCollapsedBody hi a b init` (`stepPow.mul * init + stepPow.add`, `0` branches, `0`
     loops) via $O(\log \text{hi})$ binary powering in the non-commutative `AffineU64` monoid.
-/

namespace LeanNative.Transform.KWayLoopReassoc

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow

/-- Fail-closed AST recognizer for `squareBodyParam bound init`. -/
def matchSquareBodyParam? (c : Code) : Option (VarId × UInt64) :=
  match c with
  | .jp 0 [⟨i0, _, .scalar .i64, false⟩, ⟨_, _, .scalar .i64, false⟩]
      (.guard (.wordUlt .i64 iG bound) _ _)
      (.letLit _ (.scalar .i64) (.word .i64 _)
        (.letLit _ (.scalar .i64) (.word .i64 initBV) _)) =>
    let init := UInt64.ofBitVec initBV
    if i0 == bound + 1 && iG == i0 && c.exactEq (squareBodyParam bound init) then
      some (bound, init)
    else none
  | _ => none

/-- Fail-closed AST recognizer for `squareBody 0 hi init`, gated at `4 ≤ hi.toNat`. -/
def matchSquareBodyClosed? (c : Code) : Option (UInt64 × UInt64) :=
  match c with
  | .jp 0 _ (.letLit 2 (.scalar .i64) (.word .i64 hiBV) _)
      (.letLit 7 (.scalar .i64) (.word .i64 _)
        (.letLit 8 (.scalar .i64) (.word .i64 initBV) _)) =>
    let hi := UInt64.ofBitVec hiBV
    let init := UInt64.ofBitVec initBV
    if 4 ≤ hi.toNat && c.exactEq (squareBody 0 hi init) then
      some (hi, init)
    else none
  | _ => none

/-- Fail-closed AST recognizer for `affineLoopBody hi a b init`, gated at `2 ≤ hi.toNat`. -/
def matchAffineLoopClosed? (c : Code) : Option (UInt64 × UInt64 × UInt64 × UInt64) :=
  match c with
  | .jp 0 _
      (.letLit 2 (.scalar .i64) (.word .i64 hiBV)
        (.guard _
          (.letLit 3 (.scalar .i64) (.word .i64 aBV)
            (.letOp 4 _ _ _
              (.letLit 5 (.scalar .i64) (.word .i64 bBV) _))) _))
      (.letLit 9 (.scalar .i64) (.word .i64 _)
        (.letLit 10 (.scalar .i64) (.word .i64 initBV) _)) =>
    let hi := UInt64.ofBitVec hiBV
    let a := UInt64.ofBitVec aBV
    let b := UInt64.ofBitVec bBV
    let init := UInt64.ofBitVec initBV
    if 2 ≤ hi.toNat && c.exactEq (affineLoopBody hi a b init) then
      some (hi, a, b, init)
    else none
  | _ => none

/-- Rewrite recognized sequential reduction or affine loops in `c`; otherwise preserve `c` verbatim. -/
def specializeCode (c : Code) : Code :=
  match matchSquareBodyParam? c with
  | some (bound, init) => kWaySquareBodyParam4 bound init
  | none =>
    match matchSquareBodyClosed? c with
    | some (hi, init) => kWaySquareBody 4 hi init
    | none =>
      match matchAffineLoopClosed? c with
      | some (hi, a, b, init) => affineCollapsedBody hi a b init
      | none => c

def runDecl (d : Decl) : Decl :=
  { d with body := specializeCode d.body }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.KWayLoopReassoc
