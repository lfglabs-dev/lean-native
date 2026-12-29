import LeanNative.Transform.Stop
import LeanNative.Analysis.ObjTypes
import LeanNative.Transform.RangeSpec

namespace LeanNative.Transform.NatCountdownSpec
open LeanNative.IR LeanNative.IR.LNIR0

/-- Shared `Nat` runtime shim symbols from `Transform.RangeSpec` (no duplicated raw symbol tables). -/
abbrev eqSym : String := RangeSpec.cmpSym .eq
abbrev subSym : String := RangeSpec.Arith.sub.sym
def castSym : String := "lean_native_rt_uint64_of_nat"
def isScalarSym : String := "lean_native_rt_is_scalar"
def unboxSym : String := "lean_native_rt_unbox"

def paramsAt (nId accId : VarId) (n a : String) : List Param :=
  [{ id := nId, name := n, ty := .obj }, { id := accId, name := a, ty := .scalar .i64 }]

/- Canonical ingest numbering for an owned Nat and one UInt64 accumulator.
   Slots 0..5 are private to the canonical protocol; 6 exposes the predecessor. -/
def params (n a : String) : List Param := paramsAt 0 1 n a

def words : List Param :=
  [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]

def branch (s : ScalarTy) (x : VarId) (yes no : Code) : Code :=
  .cases x [.litAlt (.word s 1) yes, .litAlt (.word s 0) no] none

/-- All four LCNF `Bool`/`UInt8` `cases` arm layouts for `n == 0` (`1 ↦ baseArm`, `0 ↦ stepArm`). -/
inductive ArmOrder where
  | oneZero
  | zeroOne
  | zeroDefault
  | oneDefault
  deriving DecidableEq, Repr

/-- Parametric countdown header bindings (`predW = none` when the step does not cast `n - 1` to `UInt64`). -/
structure Shape where
  nId   : VarId
  accId : VarId
  z0    : VarId
  eq    : VarId
  one   : VarId
  pred  : VarId
  predW : Option VarId
  order : ArmOrder := .oneZero
  deriving DecidableEq, Repr

def Shape.ok (sh : Shape) : Bool :=
  sh.nId != sh.accId &&
  sh.z0 != sh.nId && sh.z0 != sh.accId &&
  sh.eq != sh.nId && sh.eq != sh.accId &&
  sh.one != sh.nId && sh.one != sh.accId &&
  sh.pred != sh.nId && sh.pred != sh.accId &&
  match sh.predW with
  | some pw => pw != sh.pred && pw != sh.accId
  | none => true

def canonicalShape : Shape :=
  { nId := 0, accId := 1, z0 := 2, eq := 3, one := 4, pred := 5, predW := some 6, order := .oneZero }

def mkCases (eq : VarId) (ord : ArmOrder) (baseArm stepArm : Code) : Code :=
  match ord with
  | .oneZero => .cases eq [.litAlt (.word .i8 1) baseArm, .litAlt (.word .i8 0) stepArm] none
  | .zeroOne => .cases eq [.litAlt (.word .i8 0) stepArm, .litAlt (.word .i8 1) baseArm] none
  | .zeroDefault => .cases eq [.litAlt (.word .i8 0) stepArm] (some baseArm)
  | .oneDefault => .cases eq [.litAlt (.word .i8 1) baseArm] (some stepArm)

def sourceAt (sh : Shape) (k : Code) : Code :=
  let baseArm : Code := .rcDec sh.nId 1 (.ret sh.accId)
  let tailArm : Code :=
    match sh.predW with
    | some pw => .call pw (.scalar .i64) castSym [sh.pred] k
    | none => k
  let stepArm : Code :=
    .letLit sh.one .obj (.imm 1) <| .call sh.pred .obj subSym [sh.nId, sh.one] <|
      .rcDec sh.nId 1 tailArm
  .letLit sh.z0 .obj (.imm 0) <| .call sh.eq (.scalar .i8) eqSym [sh.nId, sh.z0] <|
    mkCases sh.eq sh.order baseArm stepArm

def source (k : Code) : Code := sourceAt canonicalShape k

def scalarVar (x : VarId) := x == 1 || 6 ≤ x

def scalarOp : PrimOp → Bool
  | .box .. | .unbox .. | .projObj .. | .projScalar .. | .ctorTag | .isShared | .fnAddr .. => false
  | _ => true

def step (fn : String) : Code → Except Stop Code
  | here@(.letLit x (.scalar s) (.word t w) k) =>
    if 6 < x && s == t then (step fn k).map (.letLit x (.scalar s) (.word t w)) else .error here
  | here@(.letOp x (.scalar s) op xs k) =>
    if 6 < x && scalarOp op && xs.all scalarVar then
      (step fn k).map (.letOp x (.scalar s) op xs) else .error here
  | here@(.call x (.scalar .i64) f [5,y] (.ret z)) =>
    if f == fn && x == z && scalarVar y then .ok (.jmp 0 [6,y]) else .error here
  | here => .error here

def jump? (fn : String) (k : Code) : Option Code := (step fn k).toOption

theorem jump_eq (fn : String) (k : Code) : jump? fn k = match k with
    | .letLit x (.scalar s) (.word t w) k =>
      if 6 < x && s == t then (jump? fn k).map (.letLit x (.scalar s) (.word t w)) else none
    | .letOp x (.scalar s) op xs k =>
      if 6 < x && scalarOp op && xs.all scalarVar then
        (jump? fn k).map (.letOp x (.scalar s) op xs) else none
    | .call x (.scalar .i64) f [5,y] (.ret z) =>
      if f == fn && x == z && scalarVar y then some (.jmp 0 [6,y]) else none
    | _ => none := by
  unfold jump?
  rw [step.eq_def]
  split <;> simp

/-- Fresh canonical target slot `> 6` preserving existing `6 < x` names when non-colliding. -/
def freshSlot (ρ : List (VarId × VarId)) (next : Nat) (x : VarId) : VarId × Nat :=
  let cand : VarId := if 6 < x && !(ρ.any fun (u, u') => u != x && u' == x) then x else next
  (cand, max next (cand + 1))

def remapArgs (ρ : List (VarId × VarId)) : List VarId → Option (List VarId)
  | [] => some []
  | x :: xs => do
    let x' ← ρ.lookup x
    let xs' ← remapArgs ρ xs
    some (x' :: xs')

def initMap (sh : Shape) : List (VarId × VarId) :=
  match sh.predW with
  | some pw => [(pw, 6), (sh.accId, 1)]
  | none => [(sh.accId, 1)]

def stepAt (fn : String) (pred : VarId) (ρ : List (VarId × VarId)) (next : Nat) : Code → Except Stop Code
  | here@(.letLit x (.scalar s) (.word t w) k) =>
    if x != pred && s == t then
      let (x', next') := freshSlot ρ next x
      (stepAt fn pred ((x, x') :: ρ) next' k).map (.letLit x' (.scalar s) (.word t w))
    else .error here
  | here@(.letOp x (.scalar s) op xs k) =>
    if x != pred && scalarOp op then
      match remapArgs ρ xs with
      | some xs' =>
        let (x', next') := freshSlot ρ next x
        (stepAt fn pred ((x, x') :: ρ) next' k).map (.letOp x' (.scalar s) op xs')
      | none => .error here
    else .error here
  | here@(.call x (.scalar .i64) f [p, y] (.ret z)) =>
    if f == fn && p == pred && x == z then
      match ρ.lookup y with
      | some y' => .ok (.jmp 0 [6, y'])
      | none => .error here
    else .error here
  | here => .error here

def jumpAt? (fn : String) (pred : VarId) (ρ : List (VarId × VarId)) (next : Nat) (k : Code) : Option Code :=
  (stepAt fn pred ρ next k).toOption

theorem jumpAt_eq (fn : String) (pred : VarId) (ρ : List (VarId × VarId)) (next : Nat) (k : Code) :
    jumpAt? fn pred ρ next k = match k with
      | .letLit x (.scalar s) (.word t w) k =>
        if x != pred && s == t then
          let (x', next') := freshSlot ρ next x
          (jumpAt? fn pred ((x, x') :: ρ) next' k).map (.letLit x' (.scalar s) (.word t w))
        else none
      | .letOp x (.scalar s) op xs k =>
        if x != pred && scalarOp op then
          match remapArgs ρ xs with
          | some xs' =>
            let (x', next') := freshSlot ρ next x
            (jumpAt? fn pred ((x, x') :: ρ) next' k).map (.letOp x' (.scalar s) op xs')
          | none => none
        else none
      | .call x (.scalar .i64) f [p, y] (.ret z) =>
        if f == fn && p == pred && x == z then
          match ρ.lookup y with
          | some y' => some (.jmp 0 [6, y'])
          | none => none
        else none
      | _ => none := by
  unfold jumpAt?
  rw [stepAt.eq_def]
  split
  · split <;> simp only [Except.toOption, Except.map, Bool.false_eq_true, ↓reduceIte, *] <;>
      cases stepAt fn pred _ _ _ <;> rfl
  · split
    · split <;> simp only [Except.toOption, Except.map, ↓reduceIte, *] <;>
        try (cases stepAt fn pred _ _ _ <;> rfl)
    · simp only [Except.toOption, Bool.false_eq_true, ↓reduceIte, *]
  · split
    · split <;> simp only [Except.toOption, ↓reduceIte, *]
    · simp only [Except.toOption, Bool.false_eq_true, ↓reduceIte, *]
  · simp

def loop (k : Code) : Code :=
  .cases 0 [.litAlt (.word .i64 0) (.ret 1)] (some <|
    .letLit 4 (.scalar .i64) (.word .i64 1) <| .letOp 6 (.scalar .i64) (.sub .i64) [0,4] k)

def guarded (orig k : Code) : Code :=
  .call 2 (.scalar .i8) isScalarSym [0] <| branch .i8 2
    (.call 3 (.scalar .i64) unboxSym [0] <|
      .jp 0 words (loop k) (.jmp 0 [3,1])) orig

def guardSlots (nId accId : VarId) (orig : Code) : VarId × VarId :=
  if nId == 0 && accId == 1 && !orig.usesVar 2 then (2, 3)
  else
    let m := max (max nId accId) orig.maxVar + 1
    (m, m + 1)

def guardedAt (nId accId : VarId) (orig k : Code) : Code :=
  let (tag, tmp) := guardSlots nId accId orig
  .call tag (.scalar .i8) isScalarSym [nId] <| branch .i8 tag
    (.call tmp (.scalar .i64) unboxSym [nId] <|
      .jp 0 words (loop k) (.jmp 0 [tmp, accId])) orig

def wrapGuarded (ps : List Param) (orig j : Code) : Code :=
  match ps with
  | [p0, p1] => guardedAt p0.id p1.id orig j
  | _ => guarded orig j

def extractBase? (nId accId : VarId) : Code → Bool
  | .rcDec n1 1 (.ret a1) => n1 == nId && a1 == accId
  | _ => false

def extractStep? (nId accId z0 eq : VarId) (ord : ArmOrder) : Code → Option (Shape × Code)
  | .letLit one .obj (.imm 1) (.call pred .obj g [n2, one'] (.rcDec n3 1 tailArm)) =>
    if g == subSym && n2 == nId && one' == one && n3 == nId then
      match tailArm with
      | .call pw (.scalar .i64) u [pred'] k =>
        if u == castSym && pred' == pred then
          let sh : Shape := ⟨nId, accId, z0, eq, one, pred, some pw, ord⟩
          if sh.ok then some (sh, k) else none
        else
          let sh : Shape := ⟨nId, accId, z0, eq, one, pred, none, ord⟩
          if sh.ok then some (sh, tailArm) else none
      | k =>
        let sh : Shape := ⟨nId, accId, z0, eq, one, pred, none, ord⟩
        if sh.ok then some (sh, k) else none
    else none
  | _ => none

def extractAt (nId accId : VarId) : Code → Option (Shape × Code)
  | .letLit z0 .obj (.imm 0) (.call eq (.scalar .i8) f [n0, z0'] (.cases eq' alts df)) =>
    if f == eqSym && n0 == nId && z0' == z0 && eq' == eq then
      match alts, df with
      | [.litAlt (.word .i8 b) armA, .litAlt (.word .i8 c) armB], none =>
        if b == 1 && c == 0 && extractBase? nId accId armA then
          extractStep? nId accId z0 eq .oneZero armB
        else if b == 0 && c == 1 && extractBase? nId accId armB then
          extractStep? nId accId z0 eq .zeroOne armA
        else none
      | [.litAlt (.word .i8 b) armA], some armB =>
        if b == 0 && extractBase? nId accId armB then
          extractStep? nId accId z0 eq .zeroDefault armA
        else if b == 1 && extractBase? nId accId armA then
          extractStep? nId accId z0 eq .oneDefault armB
        else none
      | _, _ => none
    else none
  | _ => none

inductive Kept where
  /-- The declaration is not a countdown over an owned `Nat`. -/
  | shape
  /-- A countdown, but its step holds something the loop cannot take. -/
  | step (at_ : Stop)

def countdown (d : Decl) : Except Kept Code :=
  match d.params, d.retTy, d.recursive with
  | [⟨nId, _, .obj, false⟩, ⟨accId, _, .scalar .i64, false⟩], .scalar .i64, true =>
    match extractAt nId accId d.body with
    | some (sh, k) => (stepAt d.name sh.pred (initMap sh) 7 k).mapError .step
    | none => .error .shape
  | _, _, _ => .error .shape

def candidate (d : Decl) : Option Code := (countdown d).toOption

theorem candidate_eq (d : Decl) : candidate d =
    match d.params, d.retTy, d.recursive with
    | [⟨nId, _, .obj, false⟩, ⟨accId, _, .scalar .i64, false⟩], .scalar .i64, true =>
      match extractAt nId accId d.body with
      | some (sh, k) => jumpAt? d.name sh.pred (initMap sh) 7 k
      | none => none
    | _, _, _ => none := by
  unfold candidate countdown
  split
  · split
    · unfold jumpAt?; cases stepAt d.name _ _ _ _ <;> rfl
    · rfl
  · rfl

def clear (m : Module) : Prop :=
  ∀ s ∈ [eqSym, subSym, castSym, isScalarSym, unboxSym], m.decls.find? (·.name == s) = none

instance (m : Module) : Decidable (clear m) := by
  unfold clear
  exact List.decidableBAll _ _

/-- This checks module syntax only. Refinement also requires `admitted`: the entry
environment must bind the accumulator slot for the initial jump. `typed` makes sure that
the `Nat` parameter, which the guard tests, holds an object at every call. `NatShimSpec` is
an IR-level oracle contract for 64-bit tags, not a proof of C shim conformance. -/
def enabled (m : Module) : Bool := m.decls.any (fun d => (candidate d).isSome) && decide (clear m) &&
  Analysis.ObjTypes.typed m

def runDecl (d : Decl) : Decl :=
  { d with body := match candidate d with
    | some j => wrapGuarded d.params d.body j
    | none => d.body }

def mapped (m : Module) : Module := { m with decls := m.decls.map runDecl }

def runModule (m : Module) : Module := if enabled m then mapped m else m
end LeanNative.Transform.NatCountdownSpec
