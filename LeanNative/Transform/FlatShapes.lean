import Lean

/-! # Loop variables as arguments (`LeanNative/Transform/FlatShapes.lean`)

`for` over a range, an array or a list, and `while`, keep their variables in one tuple when there are several. Compiled,
the tuple lives in the heap: it is allocated or refilled in every round, and a `UInt64` or `Float` in it is boxed. For
every such loop of 2 to `maxVars` variables `Transform/FlatLoops.lean` defines one that passes the variables as arguments, and proves
that the loop of the library is equal to it, for every monad (`while`: for `Id`) and without a monad law.
The index into an array is a machine word if the length fits in one, as in every array that memory can hold, else a `Nat`.

The function that stands for the loop takes what the loop takes, in the same order and each once, so an effect in computing one
of them (`dbgTrace`) happens as before. The proof about `while` is part of the function, a `partial_fixpoint`. It says that a result is the
library's, not that there is one: a version that repeats a finished round for ever would be accepted too
(`Tests/FlatLoopsTests.lean` shows it). That this one stops when the library's does is read off its text.

The definitions and proofs are written once, as text over the number of variables (`shapeText`), and `flat_loops`
elaborates them there when the compiler is built. `build-exe` takes them from the `.olean` of that file that has the digest
recorded then (`Driver/PinnedModule.lean`), and adds them to a program after Lean has compiled it
(`Driver/FlatLoops.lean`). -/

namespace LeanNative.Transform.FlatLoops
open Lean Elab

/-- What a loop runs over. `while` is a loop over `Lean.Loop`. -/
inductive Kind where
  | while | range | array | list
  deriving BEq, Hashable, Repr

def Kind.name : Kind → String
  | .while => "while" | .range => "range" | .array => "array" | .list => "list"

/-- The kind of the collection of a `forIn`, from its type. -/
def Kind.of? (type : Expr) : Option Kind :=
  match type.consumeMData.getAppFn with
  | .const ``Lean.Loop _ => some .while
  | .const ``Std.Legacy.Range _ => some .range
  | .const ``Array _ => some .array
  | .const ``List _ => some .list
  | _ => none

/-- A loop with a tuple: what it runs over, `MProd` or `Prod`, and the number of variables. -/
structure Shape where
  kind : Kind
  isMProd : Bool
  vars : Nat
  deriving BEq, Hashable, Repr

def Shape.base (s : Shape) : String :=
  s.kind.name ++ toString s.vars ++ (if s.isMProd then "M" else "P")

def Shape.eqName (s : Shape) : Name := .str `LeanNative.Flat (s.base ++ "_eq")

/-- With more variables than this the last argument is the tuple of the rest. -/
def maxVars : Nat := 8

/-- What the shapes of a kind have in common. -/
def Kind.text : Kind → String
  | .while => "
namespace LeanNative.Flat
universe u

theorem while_step {β : Type u} (f : Unit → β → Id (ForInStep β)) (b : β) :
    forIn (m := Id) Lean.Loop.mk b f = match f () b with
      | .done s => s
      | .yield s => forIn (m := Id) Lean.Loop.mk s f :=
  Lean.Loop.forIn_eq_of_monadTail (m := Id)

section
open Lean.Order

/-- There is one such value, so any order on them will do, and a recursion that gives them is monotone. -/
@[reducible] def oneValue {α : Sort u} (x : α) : CCPO { s : α // s = x } where
  rel _ _ := True
  rel_refl := trivial
  rel_trans _ _ := trivial
  rel_antisymm {a b} _ _ := Subtype.ext (a.2.trans b.2.symm)
  has_csup _ := ⟨⟨x, rfl⟩, fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩

end

end LeanNative.Flat
"
  | .range => "
namespace LeanNative.Flat

theorem steps_zero (r : Std.Legacy.Range) {i : Nat} (h : (r.stop - i + r.step - 1) / r.step = 0) : ¬ i < r.stop := fun hi =>
  Nat.not_lt.2 (Nat.le_sub_of_add_le (Nat.add_comm r.step 1 ▸ Nat.add_le_add_right (Nat.sub_pos_of_lt hi) r.step))
    ((Nat.div_eq_zero_iff_lt r.step_pos).1 h)

theorem steps_succ (r : Std.Legacy.Range) {i k : Nat} (h : (r.stop - i + r.step - 1) / r.step = k + 1) :
    i < r.stop ∧ (r.stop - (i + r.step) + r.step - 1) / r.step = k := by
  have none : (0 + r.step - 1) / r.step = 0 := Nat.div_eq_of_lt (by rw [Nat.zero_add]; exact Nat.sub_lt r.step_pos Nat.one_pos)
  have hi : i < r.stop := Nat.lt_of_not_le fun hle => by
    rw [Nat.sub_eq_zero_of_le hle, none] at h
    exact Nat.noConfusion h
  rw [Nat.sub_add_comm (Nat.sub_pos_of_lt hi), Nat.add_div_right _ r.step_pos] at h
  refine ⟨hi, ?_⟩
  rw [Nat.sub_add_eq]
  by_cases hs : r.step ≤ r.stop - i
  · rw [Nat.sub_add_cancel hs]; exact Nat.succ.inj h
  · have hs := Nat.lt_of_not_le hs
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hs), none, ← Nat.succ.inj h]
    exact (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hs)).symm

end LeanNative.Flat
"
  | .array => "
namespace LeanNative.Flat

theorem usize_succ {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (USize.lt_iff_toNat_lt.1 h) n.toNat_lt_two_pow_numBits)]

end LeanNative.Flat
"
  | .list => ""

/-- The loop of a shape with its variables as arguments, and the theorem that the loop of the library is this one. -/
def shapeText (s : Shape) : String := Id.run do
  let idx := List.range s.vars
  let names (c : String) := idx.map fun i => s!"{c}{i}"
  let tuple (c : String) := "⟨" ++ ", ".intercalate (names c) ++ "⟩"
  let args (c : String) := " ".intercalate (names c)
  let prod := if s.isMProd then "MProd" else "Prod"
  let types := names "α"
  let S := types.dropLast.foldr (fun t acc => s!"({prod} {t} {acc})") types.getLast!
  let binders := " ".intercalate (idx.map fun i => s!"(a{i} : α{i})")
  let n := s.base
  let head := s!"
namespace LeanNative.Flat
universe u v w
"
  let blanks := " ".intercalate (idx.map fun _ => "_")
  let monadic := s!"\{m : Type u → Type v} [Monad m] \{{args "α"} : Type u}"
  let body := match s.kind with
    | .while => s!"
section
attribute [local instance] oneValue

@[specialize] def {n}Core \{{args "α"} : Type u} (f : Unit → {S} → Id (ForInStep {S})) {binders} :
    \{ s : {S} // s = forIn (m := Id) Lean.Loop.mk ({tuple "a"} : {S}) f } :=
  match h : f () {tuple "a"} with
  | .done s => ⟨s, by rw [while_step, h]⟩
  | .yield {tuple "b"} => ⟨({n}Core f {args "b"}).val,
      ({n}Core f {args "b"}).property.trans (by rw [while_step f {tuple "a"}, h])⟩
partial_fixpoint monotonicity (show Lean.Order.monotone _ from fun _ _ _ {blanks} => trivial)
end

@[inline] def {n} \{{args "α"} : Type u} {binders} (f : Unit → {S} → Id (ForInStep {S})) : Id {S} :=
  ({n}Core f {args "a"}).val

theorem {n}_eq \{{args "α"} : Type u} {binders} (f : Unit → {S} → Id (ForInStep {S})) :
    forIn (m := Id) Lean.Loop.mk ({tuple "a"} : {S}) f = {n} {args "a"} f :=
  ({n}Core f {args "a"}).property.symm
"
    | .range => s!"
@[specialize] def {n}N {monadic} (r : Std.Legacy.Range)
    (f : Nat → {S} → m (ForInStep {S})) {binders} (i : Nat) : m {S} := do
  if i < r.stop then
    match ← f i {tuple "a"} with
    | .done s => pure s
    | .yield {tuple "b"} => {n}N r f {args "b"} (i + r.step)
  else pure {tuple "a"}
termination_by r.stop - i
decreasing_by exact Nat.sub_lt_sub_left (by assumption) (Nat.lt_add_of_pos_right r.step_pos)

theorem {n}_loop {monadic} (r : Std.Legacy.Range)
    (f : Nat → {S} → m (ForInStep {S})) (k : Nat) : ∀ {binders} (i : Nat),
    (r.stop - i + r.step - 1) / r.step = k →
    forIn (List.range' i k r.step) ({tuple "a"} : {S}) f = {n}N r f {args "a"} i := by
  induction k with
  | zero =>
    intro {args "a"} i hk
    unfold {n}N
    rw [ite_eq_right (steps_zero r hk)]
    rfl
  | succ k ih =>
    intro {args "a"} i hk
    have hs := steps_succ r hk
    unfold {n}N
    rw [ite_eq_left hs.1, List.range'_succ, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done s => rfl
    | yield s => exact ih {blanks} _ hs.2

@[inline] def {n} {monadic} (r : Std.Legacy.Range) {binders}
    (f : Nat → {S} → m (ForInStep {S})) : m {S} := {n}N r f {args "a"} r.start

theorem {n}_eq {monadic} (r : Std.Legacy.Range) {binders}
    (f : Nat → {S} → m (ForInStep {S})) :
    forIn r ({tuple "a"} : {S}) f = {n} r {args "a"} f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact {n}_loop r f _ {args "a"} r.start rfl
"
    | .array => s!"
@[specialize] def {n}N {monadic} \{γ : Type w} (r : Array γ)
    (f : γ → {S} → m (ForInStep {S})) {binders} (i : Nat) : m {S} := do
  if h : i < r.size then
    match ← f r[i] {tuple "a"} with
    | .done s => pure s
    | .yield {tuple "b"} => {n}N r f {args "b"} (i + 1)
  else pure {tuple "a"}
termination_by r.size - i
decreasing_by exact Nat.sub_succ_lt_self _ _ h

theorem {n}_loop {monadic} \{γ : Type w} (r : Array γ)
    (f : γ → {S} → m (ForInStep {S})) (k : Nat) : ∀ {binders} (i : Nat), r.size - i = k →
    forIn (r.toList.drop i) ({tuple "a"} : {S}) f = {n}N r f {args "a"} i := by
  induction k with
  | zero =>
    intro {args "a"} i hk
    unfold {n}N
    rw [dite_eq_right (Nat.not_lt.2 (Nat.le_of_sub_eq_zero hk)), List.drop_eq_nil_of_le (Nat.le_of_sub_eq_zero hk)]
    rfl
  | succ k ih =>
    intro {args "a"} i hk
    have hi : i < r.size := Nat.lt_of_sub_eq_succ hk
    unfold {n}N
    rw [dite_eq_left hi, List.drop_eq_getElem_cons (l := r.toList) hi, List.forIn_cons, Array.getElem_toList]
    congr 1; funext s
    cases s with
    | done s => rfl
    | yield s => exact ih {blanks} _ (by rw [Nat.sub_add_eq, hk]; rfl)

@[specialize] def {n}W {monadic} \{γ : Type w} (r : Array γ)
    (f : γ → {S} → m (ForInStep {S})) (e : USize) (he : e.toNat = r.size) {binders} (i : USize) : m {S} := do
  if h : i < e then
    match ← f (r.uget i (he ▸ USize.lt_iff_toNat_lt.1 h)) {tuple "a"} with
    | .done s => pure s
    | .yield {tuple "b"} => {n}W r f e he {args "b"} (i + 1)
  else pure {tuple "a"}
termination_by e.toNat - i.toNat
decreasing_by rw [usize_succ h]; exact Nat.sub_succ_lt_self _ _ (USize.lt_iff_toNat_lt.1 h)

theorem {n}W_eq {monadic} \{γ : Type w} (r : Array γ)
    (f : γ → {S} → m (ForInStep {S})) (e : USize) (he : e.toNat = r.size) (k : Nat) : ∀ {binders} (i : USize),
    e.toNat - i.toNat = k → {n}W r f e he {args "a"} i = {n}N r f {args "a"} i.toNat := by
  induction k with
  | zero =>
    intro {args "a"} i hk
    have hi := Nat.not_lt.2 (Nat.le_of_sub_eq_zero hk)
    unfold {n}W {n}N
    rw [dite_eq_right (fun h => hi (USize.lt_iff_toNat_lt.1 h)), dite_eq_right (he ▸ hi)]
  | succ k ih =>
    intro {args "a"} i hk
    have hi := Nat.lt_of_sub_eq_succ hk
    unfold {n}W {n}N
    rw [dite_eq_left (USize.lt_iff_toNat_lt.2 hi), dite_eq_left (he ▸ hi)]
    congr 1; funext s
    cases s with
    | done s => rfl
    | yield s =>
      have hs := usize_succ (USize.lt_iff_toNat_lt.2 hi)
      exact (ih {blanks} (i + 1) (by rw [hs, Nat.sub_add_eq, hk]; rfl)).trans (by rw [hs])

@[inline] def {n} {monadic} \{γ : Type w} (r : Array γ)
    {binders} (f : γ → {S} → m (ForInStep {S})) : m {S} :=
  if h : r.usize.toNat = r.size then {n}W r f r.usize h {args "a"} 0 else {n}N r f {args "a"} 0

theorem {n}_eq {monadic} \{γ : Type w} (r : Array γ) {binders}
    (f : γ → {S} → m (ForInStep {S})) :
    forIn r ({tuple "a"} : {S}) f = {n} r {args "a"} f := by
  rw [← Array.forIn_toList]
  refine ({n}_loop r f _ {args "a"} 0 rfl).trans ?_
  unfold {n}
  by_cases h : r.usize.toNat = r.size
  · rw [dite_eq_left h]; exact ({n}W_eq r f _ h _ {blanks} 0 rfl).symm
  · rw [dite_eq_right h]
"
    | .list => s!"
@[specialize] def {n}N {monadic} \{γ : Type w} (f : γ → {S} → m (ForInStep {S}))
    (r : List γ) {binders} : m {S} := do
  match r with
  | [] => pure {tuple "a"}
  | x :: r =>
    match ← f x {tuple "a"} with
    | .done s => pure s
    | .yield {tuple "b"} => {n}N f r {args "b"}

@[inline] def {n} {monadic} \{γ : Type w} (r : List γ) {binders}
    (f : γ → {S} → m (ForInStep {S})) : m {S} := {n}N f r {args "a"}

theorem {n}_eq {monadic} \{γ : Type w} (r : List γ) {binders}
    (f : γ → {S} → m (ForInStep {S})) :
    forIn r ({tuple "a"} : {S}) f = {n} r {args "a"} f := by
  unfold {n}
  induction r generalizing {args "a"} with
  | nil => rfl
  | cons x r ih =>
    unfold {n}N
    rw [List.forIn_cons]
    congr 1; funext s
    cases s with
    | done s => rfl
    | yield s => exact ih {blanks}
"
  return head ++ body ++ "
end LeanNative.Flat
"

def shapes : List Shape :=
  [.while, .range, .array, .list].flatMap fun kind => [true, false].flatMap fun isMProd =>
    (List.range (maxVars - 1)).map fun i => { kind, isMProd, vars := i + 2 }

/-- Elaborates the commands of a text of this module. -/
def elabText (text : String) : Command.CommandElabM Unit := do
  let input := Parser.mkInputContext text "<flat loops>"
  let mut state : Parser.ModuleParserState := {}
  for _ in [0:text.length + 1] do
    let scope ← Command.getScope
    let ctx := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (stx, next, messages) := Parser.parseCommand input ctx state {}
    if messages.hasErrors then throwError "{← messages.toList.mapM (·.toString)}"
    if Parser.isTerminalCommand stx then return
    state := next
    Command.elabCommand stx
  throwError "the text has more commands than characters"

elab "flat_loops" : command => do
  for k in [Kind.while, .range, .array] do elabText k.text
  for s in shapes do elabText (shapeText s)

end LeanNative.Transform.FlatLoops
