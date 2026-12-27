import LeanNative.IR.IngestValidate
import LeanNative.Proofs.Ingest.LCNFProgFrag
import Lean.Elab.Command

/-!
# The validator sees the rewrite of `del` (`LeanNative.Tests.ExpandDelTests`)

`ExpandDel` runs before the ingest, so a mistake in it reaches the ingest and the validator alike. `checkedExpansion`
compares its result with the source. Each mistake below is accepted by the rest of the validator and refused by this check.

`del_lcnf_rejected_both` still holds: a declaration with `del` is outside the fragment of the ingest theorem. Its expansion
is inside if the rest of the declaration is, so that theorem can speak about the expansion, never about the source.
-/

namespace LeanNative.Tests.ExpandDelTests

open Lean Lean.Compiler.LCNF LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.IR.IngestValidate
open LeanNative.Proofs.Ingest LeanNative.Semantics.LCNFImpure

/-- Lean turns the rebuilt cells of these into `del` and field moves. -/
@[noinline] def keepSmall (n : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x < n then x :: keepSmall n xs else keepSmall n xs

@[noinline] def dropZeros : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b) :: xs => if a = 0 then dropZeros xs else (b, a) :: dropZeros xs

/-- `del` in a function without a loop. -/
@[noinline] def swapped : Nat × Nat → Option (Nat × Nat)
  | (a, b) => if a < b then some (b, a) else none

/-- Rewrite the first place where `f` answers. The state tells whether that has happened. -/
def once (f : Code .impure → Option (Code .impure)) : Nat → Code .impure → StateM Bool (Code .impure)
  | 0, c => return c
  | n + 1, c => do
    if ← get then return c
    if let some c' := f c then set true; return c'
    match c with
    | .let d k => return .let d (← once f n k)
    | .jp (.mk j b ps ty body) k => return .jp (.mk j b ps ty (← once f n body)) (← once f n k)
    | .cases (.mk tn ty x as) => return .cases (.mk tn ty x (← as.mapM fun
      | .ctorAlt c k _ => return .ctorAlt c (← once f n k)
      | .default k => return .default (← once f n k)))
    | .oset x i y k _ => return .oset x i y (← once f n k)
    | .inc x m c p k _ => return .inc x m c p (← once f n k)
    | .dec x m c p o k _ => return .dec x m c p o (← once f n k)
    | _ => return c

/-- Mistakes in the expanded code. -/
def mistakes : List (String × (Code .impure → Option (Code .impure))) :=
  [ ("a field is not cleared", fun | .oset _ 0 .erased k _ => some k | _ => none)
  , ("the wrong field is cleared", fun | .oset x 0 .erased k _ => some (.oset x 1 .erased k) | _ => none)
  , ("the cell is dropped twice", fun | .dec x 1 true false none (.jmp j as) _ => some (.dec x 2 true false none (.jmp j as)) | _ => none)
  , ("the cell is never dropped", fun | .dec _ 1 true false none (.jmp j as) _ => some (.jmp j as) | _ => none)
  , ("the test of the reference count is inverted", fun
      | .let s (.cases (.mk tn ty x as)) => match s.value, as.toList with
        | .isShared _, [.ctorAlt _ hot _, cold] => if isDelId s.fvarId then
            some (.let s (.cases (.mk tn ty x #[.ctorAlt (ExpandDel.boolInfo true) hot, cold]))) else none
        | _, _ => none
      | _ => none)
  , ("the reference count is not tested", fun
      | .let s (.cases (.mk _ _ _ as)) => match s.value, as.toList with
        | .isShared _, [.ctorAlt _ hot _, _] => if isDelId s.fvarId then some hot else none
        | _, _ => none
      | _ => none)
  , ("another number of fields is tested", fun
      | .let b k => match b.value with
        | .lit (.uint32 n) => if isDelId b.fvarId then some (.let { b with value := .lit (.uint32 (n + 1)) } k) else none
        | _ => none
      | _ => none)
  , ("a store of the program is lost", fun | .oset _ _ (.fvar _) k _ => some k | _ => none)
  , ("a count of the program is lost", fun | .inc _ _ _ _ k _ => some k | _ => none) ]

/-- The oldest mistake: `del` read as `dec`. -/
def asDec : Code .impure → Option (Code .impure)
  | .del t k _ => some (.dec t 1 true false none k)
  | _ => none

def change (f : Code .impure → Option (Code .impure)) (d : Decl .impure) : Option (Decl .impure) :=
  match d.value with
  | .code c => match (once f 16384 c).run false with
    | (c, true) => some { d with value := .code c }
    | _ => none
  | _ => none

def deletes (d : Decl .impure) : Bool := match d.value with | .code c => ExpandDel.hasDel 16384 c | _ => false

run_cmd Elab.Command.liftCoreM do
  let ds := (impureExt.getState (← getEnv)).toList.map (·.2) |>.filter deletes
  for n in [``keepSmall, ``dropZeros, ``swapped] do
    unless ds.any fun d => n.isPrefixOf d.name do throwError "{n}: no `del` in its code, choose another function"
  let (srcs, callees) ← localImpureSources "" (ExpandDel.expandDecl · (loops := true))
  let lowered (d : Decl .impure) := (lowerImpureDecl d "" 16384 callees).toOption
  -- A function that calls itself is left alone, others are not.
  for (n, stays) in [(``keepSmall, true), (``dropZeros, true), (``swapped, false)] do
    unless ds.any fun d => d.name == n && deletes (ExpandDel.expandDecl d) == stays do throwError "{n}: the rule for loops is wrong"
  -- The right expansion passes, and what the ingest makes of it is validated.
  for d in ds do
    let e := ExpandDel.expandDecl d (loops := true)
    if deletes e || deletes (checkedExpansion d e) then throwError "{d.name}: `del` is still there"
    let some l := lowered e | throwError "{d.name}: not lowered"
    unless srcs.any (validateDecl · l "" 16384 callees) do throwError "{d.name}: refused"
    if (lowered d).isSome || declInFragB d then throwError "{d.name}: `del` itself is accepted"
    if [``keepSmall, ``dropZeros].contains d.name then
      unless declInFragB e && CalleesCovered srcs callees e && declCallsOK srcs callees e do
        throwError "{d.name}: the expansion is outside the fragment"
  -- A mistake does not pass, although the validator would accept the code if it read it as its source.
  let mut hidden : Nat := 0
  for (what, f) in ("`del` read as `dec`", asDec) :: mistakes do
    let mut seen := false
    for d in ds do
      let bad? := if what == "`del` read as `dec`" then change f d else change f (ExpandDel.expandDecl d (loops := true))
      let some bad := bad? | continue
      seen := true
      unless deletes (checkedExpansion d bad) do throwError "{d.name}: accepted, though {what}"
      if let some l := lowered bad then
        if validateDecl bad l "" 16384 callees then hidden := hidden + 1
        if validateDecl (checkedExpansion d bad) l "" 16384 callees then throwError "{d.name}: validated, though {what}"
    unless seen do throwError "never tried: {what}"
  if hidden < 10 then throwError "only {hidden} mistakes would be hidden without the check"
  -- The names of the rewrite are its own: a source that uses them is refused.
  let some d := ds.head? | throwError "no declaration"
  let taken := { d with params := d.params.map fun p => { p with fvarId := ExpandDel.joinId 7 } }
  unless deletes (checkedExpansion taken (ExpandDel.expandDecl taken (loops := true))) do throwError "a source may use a name of the rewrite"

end LeanNative.Tests.ExpandDelTests
