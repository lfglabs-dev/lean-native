import LeanNative.Transform.Pipeline

/-!
# Planted faults for the comparison of passes on, off and stock

`scripts/ComparePasses.lean` builds one program with stock Lean, without the passes and with them, and compares what the
three print. Here are the faults that it plants to show that it sees a wrong pass: one constant changed in what one
stage of the pipeline hands to the next. The compiler cannot be asked for one, only that script.
-/

namespace LeanNative.Tests.PassComparison
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform

mutual

def numberAlt (f : Nat → Code → Code) : Alt Code → StateM Nat (Alt Code)
  | .ctorAlt tag objs scalars body => return .ctorAlt tag objs scalars (← number f body)
  | .litAlt lit body => return .litAlt lit (← number f body)

def numberAlts (f : Nat → Code → Code) : List (Alt Code) → StateM Nat (List (Alt Code))
  | [] => return []
  | a :: rest => return (← numberAlt f a) :: (← numberAlts f rest)

/-- `f` on every instruction that loads a constant, with its number in the order of the text. -/
def number (f : Nat → Code → Code) : Code → StateM Nat Code
  | .letLit dst ty .unit k => return .letLit dst ty .unit (← number f k)
  | .letLit dst ty lit k => do
    let n ← getModify (· + 1)
    return f n (.letLit dst ty lit (← number f k))
  | .letOp dst ty op args k => return .letOp dst ty op args (← number f k)
  | .alloc dst tag objs scalars k => return .alloc dst tag objs scalars (← number f k)
  | .reuse dst slot tag objs scalars k => return .reuse dst slot tag objs scalars (← number f k)
  | .rcInc src n k => return .rcInc src n (← number f k)
  | .rcDec src n k => return .rcDec src n (← number f k)
  | .call dst ty callee args k => return .call dst ty callee args (← number f k)
  | .cases scrut alts default? => do
    let alts ← numberAlts f alts
    match default? with
    | some d => return .cases scrut alts (some (← number f d))
    | none => return .cases scrut alts none
  | .jp id params body k => return .jp id params (← number f body) (← number f k)
  | .guard cond fast slow => return .guard cond (← number f fast) (← number f slow)
  | c@(.jmp ..) | c@(.ret _) | c@.unreachable => return c

end

/-- The lowest bit of a constant is wrong. -/
def off : Lit → Lit
  | .word ty bits => .word ty (ty.clamp (bits ^^^ 1))
  | .imm tag => .imm (tag ^^^ 1)
  | .unit => .unit

/-- The constant that this instruction loads is wrong. -/
def wrong : Code → Code
  | .letLit dst ty lit k => .letLit dst ty (off lit) k
  | c => c

/-- An endless loop. LLVM keeps it, whereas `.unreachable` would allow it anything. -/
def stall (id : JoinPointId) : Code := .jp id [] (.jmp id []) (.jmp id [])

/-- `change` on the body of `decl`. -/
def edit (decl : String) (change : Code → Code) (m : Module) : Module :=
  { m with decls := m.decls.map fun d => if d.name == decl then { d with body := change d.body } else d }

/-- `change` on the instruction that loads constant `site`. -/
def atSite (site : Nat) (change : Code → Code) (body : Code) : Code :=
  (number (fun n c => if n == site then change c else c) body 0).1

/-- The constants that the code reads after loading them. To change another one changes nothing. -/
def readSites (body : Code) : List Nat :=
  let drop : Code → Code
    | c@(.letLit dst _ _ k) => if k.usesVar dst then k else c
    | c => c
  (List.range (number (fun _ c => c) body 0).2).filter fun site => !(atSite site drop body).exactEq body

/-- A fault in what stage `stage` of the pipeline hands to the next one. -/
structure Place where
  stage : Nat
  pass : String
  decl : String
  sites : List Nat

/-- The pipeline with `change` in the declaration that the stage hands on. -/
def Place.run (x : Place) (change : Code → Code) (m : Module) : Module :=
  defaultPasses.zipIdx.foldl (fun cur (p, i) =>
    let next := p.runModule cur
    if i == x.stage then edit x.decl change next else next) m

/-- The declarations that a stage changes, those that `native` holds for and that read a constant. -/
def places (native : String → Bool) (m : Module) : List Place :=
  (defaultPasses.zipIdx.foldl (init := (m, [])) fun (cur, found) (p, i) =>
    let next := p.runModule cur
    let hits := (cur.decls.zip next.decls).filter fun (d, d') => native d.name && !d.exactEq d' && readSites d'.body != []
    (next, found ++ hits.map fun (_, d) => ⟨i, p.name, d.name, readSites d.body⟩)).2

/-- For each stage the first constant that is read, in the order of the text, that `runs` says is executed. The rule looks at no
output, so it cannot pick the faults that are easy to see. -/
def firstRun {m : Type → Type} [Monad m] (runs : Place → (Code → Code) → m Bool) (xs : List Place) :
    m (List (Place × Nat)) := do
  let mut found := []
  for x in xs do
    if found.any (·.1.stage == x.stage) || !(← runs x fun c => stall (c.maxJp + 1)) then continue
    for site in x.sites do
      if ← runs x fun c => atSite site (fun _ => stall (c.maxJp + 1)) c then
        found := found ++ [(x, site)]
        break
  return found

section Tests

def f (body : Code) : Decl := { name := "f", params := [{ id := 0, ty := .scalar .i64 }], retTy := .scalar .i64, body }
def module (d : Decl) : Module := { moduleName := "m", decls := [d] }

/-- A constant in the head, one in each arm, one behind a join point. -/
def spread : Decl := f <|
  .letLit 1 (.scalar .i64) (.word .i64 4) <| .jp 0 [] (.letLit 2 (.scalar .i64) (.word .i64 5) (.ret 2)) <|
  .cases 0 [.litAlt (.word .i64 0) (.letLit 3 (.scalar .i64) (.word .i64 6) (.ret 3))]
    (some (.letLit 4 .obj (.imm 7) (.jmp 0 [])))

/-- `x * 8`, which word-peephole makes a shift. -/
def scaled : Module := module <| f <|
  .letLit 1 (.scalar .i64) (.word .i64 8) (.letOp 2 (.scalar .i64) (.mul .i64) [0, 1] (.ret 2))

def constants (d : Decl) : Nat := (number (fun _ c => c) d.body 0).2
def planted (site : Nat) : Decl := (edit "f" (atSite site wrong) (module spread)).decls.head!

#guard constants spread == 4
#guard (List.range 4).all fun i => !(planted i).exactEq spread && constants (planted i) == 4
#guard (planted 4).exactEq spread
#guard (edit "g" (atSite 0 wrong) (module spread)).decls.head!.exactEq spread
#guard readSites spread.body == [1, 2]
#guard off (.word .i1 1) == .word .i1 0

-- A planted fault reaches the end of the pipeline; without a native declaration there is no place for one.
#guard (places (fun _ => true) scaled).map (fun x => (x.stage, x.pass)) == [(13, "word-peephole")]
#guard (places (fun _ => true) scaled).all fun x =>
  !((x.run (atSite 1 wrong) scaled).decls == (optimizeModuleCore scaled).decls)
#guard (places (fun _ => false) scaled).isEmpty

-- The first stage is `InlineGuard`: where its check refuses the result, here for a name that occurs twice, it has no place.
def inlined (twice : Bool) : Module :=
  let g := { f (.letLit 1 (.scalar .i64) (.word .i64 5) (.ret 1)) with name := "g" }
  let f := f (.call 1 (.scalar .i64) "g" [0] (.ret 1))
  { moduleName := "m", decls := if twice then [g, g, f] else [g, f] }
def firstPlaces (m : Module) : List String := ((places (fun _ => true) m).filter (·.stage == 0)).map (·.decl)
#guard firstPlaces (inlined false) == ["f"] && firstPlaces (inlined true) == []
#guard !((InlineCases.runModule (inlined true)).decls == (inlined true).decls)

-- One fault for each stage, never in a declaration or at a constant that is not executed. The factor 8 is no longer
-- read once `x * 8` is a shift by 3.
#guard ((firstRun (m := Id) (fun _ _ => true) (places (fun _ => true) scaled)).map (·.2)) == [1]
#guard (firstRun (m := Id) (fun _ _ => false) (places (fun _ => true) scaled)).isEmpty
def later : Code := .rcInc 0 1 spread.body
#guard (firstRun (m := Id) (fun x change => x.decl == "b" &&
    !(change later).exactEq (atSite 0 (fun _ => stall 1) later))
  [⟨0, "p", "a", [0, 1]⟩, ⟨0, "p", "b", [0, 1]⟩, ⟨0, "p", "c", [0, 1]⟩]).map (fun (x, n) => (x.decl, n)) == [("b", 1)]

end Tests

end LeanNative.Tests.PassComparison
