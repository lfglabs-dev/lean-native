import LeanNative.IR.LNIR0
import LeanNative.IR.ColdName

/-!
# The arm of a failed test as a function of its own (`LeanNative.Transform.Outline`)

`cut i d` looks for the code that `Guarded.guarded` makes: a straight line of tests, then a choice whose default is a join
point `i` that is entered at once from the parameters of `d`, a loop for instance. That default becomes the body of a new
function with the parameters of `d`, and `d` calls it. Join points in front of the tests, which both arms may enter, stand in
both functions. What is left in `d` is the code for tests that hold, which LLVM then compiles as if there were nothing else.
The mark `cold` asks LLVM not to copy the new function back. Like every function of the module it is a global symbol of the
object file; `unused` looks for its name in this module only. `cut` fails unless the new function reads nothing but the
parameters and never calls `d`: a round that went through both functions would need stack.
`Proofs/Passes/OutlineProofs.lean` proves the step for every module and every choice of `i`.
-/

namespace LeanNative.Transform.Outline
open LeanNative.IR LeanNative.IR.LNIR0

/-- `c` with a call of `f` for its default, and the body for `f`. `r` gets the result. No test may bind one of `args`. -/
def cutCode (i : JoinPointId) (f : String) (args : List VarId) (ty : LNIRType) (r : VarId) : Code → Option (Code × Code)
  | .jp j ps b k => (cutCode i f args ty r k).map fun (k, s) => (.jp j ps b k, .jp j ps b s)
  | .letLit d t l k => if args.contains d then none else (cutCode i f args ty r k).map fun (k, s) => (.letLit d t l k, s)
  | .letOp d t o xs k => if args.contains d then none else (cutCode i f args ty r k).map fun (k, s) => (.letOp d t o xs k, s)
  | .call d t g xs k => if args.contains d then none else (cutCode i f args ty r k).map fun (k, s) => (.call d t g xs k, s)
  | .cases x as (some (.jp j ps b (.jmp j' args'))) =>
    if j == i && args' == args then some (.cases x as (some (.call r ty f args (.ret r))), .jp j ps b (.jmp j' args')) else none
  | _ => none

/-- Does `c` read no other variable than `xs`? -/
def readsOnly (xs : List VarId) (c : Code) : Bool := (List.range (c.maxVar + 1)).all fun x => xs.contains x || !c.usesVar x

def cut (i : JoinPointId) (d : Decl) : Option (Decl × Decl) :=
  match cutCode i (coldName d.name) (d.params.map (·.id)) d.retTy (d.maxVar + 1) d.body with
  | some (body, slow) =>
    if readsOnly (d.params.map (·.id)) slow && !slow.callees.contains d.name then
      some ({ d with body }, { d with name := coldName d.name, body := slow, recursive := true })
    else none
  | none => none

/-- No function of the module or from outside has a name that `cut` may give, and no call mentions one. -/
def unused (m : Module) : Bool :=
  (m.decls.all fun d => !isCold d.name && d.body.callees.all (!isCold ·)) && !m.externSigs.any (isCold ·.1)

/-- Both parts of `d`, or `d` as it is. -/
def parts (d : Decl × Option JoinPointId) : Decl × Option Decl :=
  match d.2.bind (cut · d.1) with
  | some (a, b) => (a, some b)
  | none => (d.1, none)

/-- `m` with the functions `ds`, each cut at the join point next to it. The new functions come last. -/
def run (ds : List (Decl × Option JoinPointId)) (m : Module) : Module :=
  let m := { m with decls := ds.map (·.1) }
  if unused m then
    let ps := ds.map parts
    { m with decls := ps.map (·.1) ++ ps.filterMap (·.2) }
  else m

end LeanNative.Transform.Outline
