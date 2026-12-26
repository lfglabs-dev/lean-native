import Lean

/-! # Loop variables as arguments

`for` over a range, an array or a list, and `while`, keep their variables in one tuple when there are several. Compiled,
the tuple lives in the heap: it is allocated or refilled in every round, and a `UInt64` or `Float` in it is boxed. This module elaborates the
program and gives every definition `f` with such a loop a second one, `f._flat`, whose loops pass the variables as
arguments, with the theorem `f._flat_eq : f = f._flat`. The theorem is registered as `@[csimp]`, Lean's own way to
compile one constant as another, so code compiled later calls `f._flat`.

Nothing here has to be believed about the program that is built: the kernel checks `f._flat` and the theorem, whose axioms
have to be among those of `f` and the three of Lean, and `f` itself stays as it was. A definition for which a step fails
keeps its compiled form. The loops are those of `shapeText`, proved equal to the ones of the library in the environment of
the program; only the numbers of variables that occur are added.

Left alone: a program that imports Lean's compiler, since it may change it. Not covered: loops of `main`
(no Lean code calls it), of recursive and `partial` definitions, over other collections, and `while` in other monads than `Id`. -/

namespace LeanNative.Driver.FlatLoops
open Lean Meta Elab

abbrev offFlag := "--no-flat-loops"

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

end LeanNative.Flat
"
  | .range => "
namespace LeanNative.Flat

theorem steps_zero {stop i step : Nat} (hp : 0 < step) (h : (stop - i + step - 1) / step = 0) : ¬ i < stop := fun hi =>
  Nat.not_lt.2 (Nat.le_sub_of_add_le (Nat.add_comm step 1 ▸ Nat.add_le_add_right (Nat.sub_pos_of_lt hi) step))
    ((Nat.div_eq_zero_iff_lt hp).1 h)

theorem steps_succ {stop i step k : Nat} (hp : 0 < step) (h : (stop - i + step - 1) / step = k + 1) :
    i < stop ∧ (stop - (i + step) + step - 1) / step = k := by
  have none : (0 + step - 1) / step = 0 := Nat.div_eq_of_lt (by rw [Nat.zero_add]; exact Nat.sub_lt hp Nat.one_pos)
  have hi : i < stop := Nat.lt_of_not_le fun hle => by
    rw [Nat.sub_eq_zero_of_le hle, none] at h
    exact Nat.noConfusion h
  rw [Nat.sub_add_comm (Nat.sub_pos_of_lt hi), Nat.add_div_right _ hp] at h
  refine ⟨hi, ?_⟩
  rw [Nat.sub_add_eq]
  by_cases hs : step ≤ stop - i
  · rw [Nat.sub_add_cancel hs]; exact Nat.succ.inj h
  · have hs := Nat.lt_of_not_le hs
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hs), none, ← Nat.succ.inj h]
    exact (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hs)).symm

end LeanNative.Flat
"
  | .array | .list => ""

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
local instance \{α : Sort u} (x : α) : Nonempty \{ s : α // s = x } := ⟨⟨x, rfl⟩⟩

@[specialize] partial def {n}Core \{{args "α"} : Type u} (f : Unit → {S} → Id (ForInStep {S})) {binders} :
    \{ s : {S} // s = forIn (m := Id) Lean.Loop.mk ({tuple "a"} : {S}) f } :=
  match h : f () {tuple "a"} with
  | .done s => ⟨s, by rw [while_step, h]⟩
  | .yield {tuple "b"} => ⟨({n}Core f {args "b"}).val,
      ({n}Core f {args "b"}).property.trans (by rw [while_step f {tuple "a"}, h])⟩
end

@[inline] def {n} \{{args "α"} : Type u} (f : Unit → {S} → Id (ForInStep {S})) {binders} : Id {S} :=
  ({n}Core f {args "a"}).val

theorem {n}_eq \{{args "α"} : Type u} {binders} (l : Lean.Loop) (f : Unit → {S} → Id (ForInStep {S})) :
    forIn (m := Id) l ({tuple "a"} : {S}) f = {n} f {args "a"} :=
  ({n}Core f {args "a"}).property.symm
"
    | .range => s!"
@[specialize] def {n} {monadic} (r : Std.Legacy.Range)
    (f : Nat → {S} → m (ForInStep {S})) {binders} (i : Nat) : m {S} := do
  if i < r.stop then
    match ← f i {tuple "a"} with
    | .done s => pure s
    | .yield {tuple "b"} => {n} r f {args "b"} (i + r.step)
  else pure {tuple "a"}
termination_by r.stop - i
decreasing_by exact Nat.sub_lt_sub_left (by assumption) (Nat.lt_add_of_pos_right r.step_pos)

theorem {n}_loop {monadic} (r : Std.Legacy.Range)
    (f : Nat → {S} → m (ForInStep {S})) (k : Nat) : ∀ {binders} (i : Nat),
    (r.stop - i + r.step - 1) / r.step = k →
    forIn (List.range' i k r.step) ({tuple "a"} : {S}) f = {n} r f {args "a"} i := by
  induction k with
  | zero =>
    intro {args "a"} i hk
    unfold {n}
    rw [ite_eq_right (steps_zero r.step_pos hk)]
    rfl
  | succ k ih =>
    intro {args "a"} i hk
    have hs := steps_succ r.step_pos hk
    unfold {n}
    rw [ite_eq_left hs.1, List.range'_succ, List.forIn_cons]
    congr 1; funext s
    cases s with
    | done s => rfl
    | yield s => exact ih {blanks} _ hs.2

theorem {n}_eq {monadic} (r : Std.Legacy.Range) {binders}
    (f : Nat → {S} → m (ForInStep {S})) :
    forIn r ({tuple "a"} : {S}) f = {n} r f {args "a"} r.start := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact {n}_loop r f _ {args "a"} r.start rfl
"
    | .array => s!"
@[specialize] def {n} {monadic} \{γ : Type w} (r : Array γ)
    (f : γ → {S} → m (ForInStep {S})) {binders} (i : Nat) : m {S} := do
  if h : i < r.size then
    match ← f r[i] {tuple "a"} with
    | .done s => pure s
    | .yield {tuple "b"} => {n} r f {args "b"} (i + 1)
  else pure {tuple "a"}
termination_by r.size - i
decreasing_by exact Nat.sub_succ_lt_self _ _ h

theorem {n}_loop {monadic} \{γ : Type w} (r : Array γ)
    (f : γ → {S} → m (ForInStep {S})) (k : Nat) : ∀ {binders} (i : Nat), r.size - i = k →
    forIn (r.toList.drop i) ({tuple "a"} : {S}) f = {n} r f {args "a"} i := by
  induction k with
  | zero =>
    intro {args "a"} i hk
    unfold {n}
    rw [dite_eq_right (Nat.not_lt.2 (Nat.le_of_sub_eq_zero hk)), List.drop_eq_nil_of_le (Nat.le_of_sub_eq_zero hk)]
    rfl
  | succ k ih =>
    intro {args "a"} i hk
    have hi : i < r.size := Nat.lt_of_sub_eq_succ hk
    unfold {n}
    rw [dite_eq_left hi, List.drop_eq_getElem_cons (l := r.toList) hi, List.forIn_cons, Array.getElem_toList]
    congr 1; funext s
    cases s with
    | done s => rfl
    | yield s => exact ih {blanks} _ (by rw [Nat.sub_add_eq, hk]; rfl)

theorem {n}_eq {monadic} \{γ : Type w} (r : Array γ) {binders}
    (f : γ → {S} → m (ForInStep {S})) :
    forIn r ({tuple "a"} : {S}) f = {n} r f {args "a"} 0 := by
  rw [← Array.forIn_toList]
  exact {n}_loop r f _ {args "a"} 0 rfl
"
    | .list => s!"
@[specialize] def {n} {monadic} \{γ : Type w} (f : γ → {S} → m (ForInStep {S}))
    (r : List γ) {binders} : m {S} := do
  match r with
  | [] => pure {tuple "a"}
  | x :: r =>
    match ← f x {tuple "a"} with
    | .done s => pure s
    | .yield {tuple "b"} => {n} f r {args "b"}

theorem {n}_eq {monadic} \{γ : Type w} (r : List γ) {binders}
    (f : γ → {S} → m (ForInStep {S})) :
    forIn r ({tuple "a"} : {S}) f = {n} f r {args "a"} := by
  induction r generalizing {args "a"} with
  | nil => rfl
  | cons x r ih =>
    unfold {n}
    rw [List.forIn_cons]
    congr 1; funext s
    cases s with
    | done s => rfl
    | yield s => exact ih {blanks}
"
  return head ++ body ++ "
end LeanNative.Flat
"

/-- The variables of a tuple written with the constructor, and whether it is an `MProd`. -/
def tuple? : Expr → Option (Bool × Nat)
  | .mdata _ e => tuple? e
  | .app (.app (.app (.app (.const c _) _) _) _) rest =>
    if c == ``Prod.mk || c == ``MProd.mk then
      let isMProd := c == ``MProd.mk
      match tuple? rest with
      | some (m, n) => some (isMProd, if m == isMProd then n + 1 else 2)
      | none => some (isMProd, 2)
    else none
  | _ => none

/-- The shapes of the loops in a term. It says what to look for; the theorems say what is there. -/
def shapesOf (e : Expr) : Array Shape := Id.run do
  let mut found := #[]
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while h : 0 < todo.size do
    let e := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
    -- `@forIn m ρ α inst β range init f`
    if e.isApp && e.getAppFn.isConstOf ``ForIn.forIn && e.getAppNumArgs ≥ 8 then
      let args := e.getAppArgs
      if let (some kind, some (isMProd, vars)) := (Kind.of? args[1]!, tuple? args[6]!) then
        let shape : Shape := { kind, isMProd, vars := min vars maxVars }
        unless found.contains shape do found := found.push shape
  return found

/-- May `f` get another compiled form? Only an ordinary function whose code nobody has said anything about. -/
def eligible (info : DefinitionVal) : CoreM Bool := do
  let env ← getEnv
  let n := info.name
  return info.safety == .safe && n != `main && !(← isRecursiveDefinition n) && !env.contains (n ++ `_unsafe_rec) &&
    !n.isInternalDetail && !isNoncomputable env n && !isExtern env n && (Compiler.getImplementedBy? env n).isNone &&
    (Compiler.getInlineAttribute? env n).isNone && !Compiler.hasSpecializeAttribute env n &&
    !Compiler.hasNospecializeAttribute env n && !hasInitAttr env n && !hasNeverExtractAttribute env n &&
    (getExportNameFor? env n).isNone && !(← isReducible n) && !(← isInstance n) &&
    (← Compiler.CSimp.replaceConstant? env (mkConst n)).isNone

/-- One command, whether it was the last, and everything that was said about it: by the parser, by the elaborator, and by
    the tasks it started. `Frontend.processCommand` keeps the second only, until the next command. -/
def command : Frontend.FrontendM (Bool × MessageLog) := do
  let state ← Frontend.getCommandState
  let scope := state.scopes.head!
  let ctx := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  Frontend.updateCmdPos
  let (stx, parser, parsed) := Parser.parseCommand (← Frontend.getInputContext) ctx (← Frontend.getParserState) {}
  Frontend.setParserState parser
  Frontend.elabCommandAtFrontend stx
  let state ← Frontend.getCommandState
  let tasks := state.snapshotTasks.flatMap (·.get.getAll) |>.map (·.diagnostics.msgLog)
  Frontend.setCommandState { state with messages := {}, snapshotTasks := #[] }
  return (Parser.isTerminalCommand stx, tasks.foldl (· ++ ·) (parsed ++ state.messages))

/-- Elaborates text of this module in the environment of the program. -/
def elabText (env : Environment) (text : String) : IO Environment := do
  let input := Parser.mkInputContext text "<LeanNative.Flat>"
  let rec all : (fuel : Nat) → Frontend.FrontendM Unit
    | 0 => throw <| IO.userError "the text has more commands than characters"
    | fuel + 1 => do
      let (done, messages) ← command
      for m in messages.toList do
        if m.severity == .error then throw <| IO.userError s!"{← m.toString}"
      unless done do all fuel
  let state : Frontend.State := { commandState := Command.mkState env {} {}, parserState := {}, cmdPos := 0 }
  let (_, state) ← ((all (text.length + 1)).run { inputCtx := input }).run state
  return state.commandState.env

/-- `f._flat`, the theorem, and its registration. -/
def flatten (info : DefinitionVal) (shapes : Array Shape) : MetaM Unit := do
  let n := info.name
  let mut thms : SimpTheorems := {}
  -- the longest tuple first: a shorter shape takes the last variables as one
  for s in shapes do thms ← thms.addConst s.eqName (prio := 1000 + s.vars)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems) (config := {
    zeta := false, beta := false, eta := false, proj := false, decide := false, zetaDelta := false, letToHave := false,
    zetaUnused := false, zetaHave := false })
  let (r, _) ← simp info.value ctx
  let some proof := r.proof? | throwError "no loop of {n} was rewritten"
  let flat := n ++ `_flat
  let thm := n ++ `_flat_eq
  let levels := info.levelParams.map mkLevelParam
  addDecl <| .defnDecl { info with name := flat, value := r.expr, all := [flat] }
  let type ← mkEq (mkConst n levels) (mkConst flat levels)
  addDecl <| .thmDecl { name := thm, levelParams := info.levelParams, type, value := ← mkExpectedTypeHint proof type }
  let own ← collectAxioms n
  for ax in ← collectAxioms thm do
    unless own.contains ax || [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{thm} uses the axiom {ax}"
  compileDecls #[flat]
  Compiler.CSimp.add thm .global

/-- What was done: the flat definitions, and those with such a loop that kept their form, with the reason. -/
structure Report where
  flat : Array Name := #[]
  kept : Array (Name × String) := #[]
  deriving Inhabited

/-- The definitions among the constants `seen` does not have, in no particular order. -/
def newDefinitions (env : Environment) (seen : NameSet) : Array DefinitionVal × NameSet :=
  env.constants.foldStage2 (s := ((#[], seen) : Array DefinitionVal × NameSet)) fun (found, seen) n info =>
    if seen.contains n then (found, seen) else
      (match info with | .defnInfo d => found.push d | _ => found, seen.insert n)

/-- The text for the shapes `need` when that of the shapes `had` is there. -/
def newText (had need : Array Shape) : String :=
  let new := need.filter (!had.contains ·)
  let kinds := [Kind.while, .range, .array, .list].filter fun k => new.any (·.kind == k) && !had.any (·.kind == k)
  String.join (kinds.map Kind.text ++ new.toList.map shapeText)

/-- Flattens the definitions of one command. A failure leaves the environment of before that definition. -/
def replaceLoops (defs : Array DefinitionVal) (shapes : IO.Ref (Array Shape)) (report : IO.Ref Report) :
    Command.CommandElabM Unit := do
  for info in defs.qsort (·.name.quickLt ·.name) do
    let need := shapesOf info.value
    if need.isEmpty || !(← Command.liftCoreM (eligible info)) then continue
    let before ← getEnv
    let had ← shapes.get
    let failed (why : String) : Command.CommandElabM Unit := do
      setEnv before
      shapes.set had
      report.modify fun r => { r with kept := r.kept.push (info.name, why) }
    let text := newText had need
    match ← (elabText before text).toBaseIO with
    | .error e => failed e.toString
    | .ok env =>
      setEnv env
      shapes.set (had ++ need.filter (!had.contains ·))
      let result ← Command.liftTermElabM <| tryCatchRuntimeEx (do flatten info need; return none) fun e =>
        return some (← e.toMessageData.toString)
      match result with
      | some why => failed why
      | none => report.modify fun r => { r with flat := r.flat.push info.name }

/-- The commands of the program, each followed by its flat definitions. What the program says, or `none` for an error. -/
def commands (shapes : IO.Ref (Array Shape)) (report : IO.Ref Report) :
    (fuel : Nat) → (seen : NameSet) → (said : MessageLog) → Frontend.FrontendM (Option MessageLog)
  | 0, _, _ => return none
  | fuel + 1, seen, said => do
    let (done, messages) ← command
    if messages.hasErrors then return none
    let (defs, _) := newDefinitions (← Frontend.getCommandState).env seen
    unless defs.isEmpty do Frontend.runCommandElabM (replaceLoops defs shapes report)
    let (_, seen) := newDefinitions (← Frontend.getCommandState).env seen
    if done then return some (said ++ messages) else commands shapes report fuel seen (said ++ messages)

/-- Does the text have a loop at all? If not, the ordinary elaboration is taken. -/
def mayLoop (src : String) : Bool :=
  ["for ", "while ", "repeat"].any fun w => (src.splitOn w).length > 1

/-- The environment of the program with its flat definitions, or `none`: the ordinary elaboration decides, and reports.
    So it is for a program with an error, and for one without the word of a loop. -/
def run (src filePath : String) (modName : Name) (opts : Options) : IO (Option (Environment × Report)) := do
  unless mayLoop src do return none
  let input := Parser.mkInputContext src filePath
  let (header, parserState, messages) ← Parser.parseHeader input
  if HeaderSyntax.isModule header || messages.hasErrors then return none
  let (env, messages) ← processHeader header opts messages input (mainModule := modName)
  if messages.hasErrors then return none
  -- whoever imports the compiler can change it, for `f` by its name
  if env.contains ``Lean.Compiler.LCNF.PassInstaller then return none
  let shapes ← IO.mkRef #[]
  let report ← IO.mkRef {}
  let state : Frontend.State :=
    { commandState := Command.mkState (env.setMainModule modName) {} opts, parserState, cmdPos := parserState.pos }
  let (some said, state) ← ((commands shapes report (src.length + 1) {} messages).run { inputCtx := input }).run state
    | return none
  let env := state.commandState.env
  let report ← report.get
  -- somebody has said later what the code of such a definition is
  if report.flat.any fun n => (Compiler.getImplementedBy? env n).isSome || isExtern env n then return none
  for m in said.toList do IO.print (← m.toString)
  return some (env, report)

/-- `Lean.Elab.runFrontend`, with the flat definitions if `on`. `allow` lets the initializers of the imported modules run;
    Lean takes that back after every import. -/
def runFrontend (allow : IO Unit) (on : Bool) (src : String) (opts : Options) (filePath : String) (modName : Name) :
    IO (Option Environment) := do
  allow
  if on then
    if let some (env, _) ← run src filePath modName opts then return some env
    allow
  Lean.Elab.runFrontend src opts filePath modName

end LeanNative.Driver.FlatLoops
