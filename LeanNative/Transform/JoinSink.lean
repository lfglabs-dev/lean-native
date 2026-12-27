import LeanNative.Transform.CopyForward

/-! Take an object apart before the join that receives it.
When a join body starts by reading and dropping its parameters, that prefix moves to
every jump, and the join receives its results instead of the object. The prefix may
hold any reads and reference-count steps, so neither the constructor, its number of
fields nor their types matter, and a jump that passes an unknown object stays correct.
The moved steps meet the same heap as before, because a jump does not change it. At a jump that passes a fresh object, the ordinary
tuple pass then forwards the reads and deletes the allocation. -/
namespace LeanNative.Transform.ScalarJoinArgs
open LeanNative.IR LeanNative.IR.LNIR0

abbrev Rename := VarId → VarId
def Rename.set (σ : Rename) (d n : VarId) : Rename := fun x => if x = d then n else σ x

/-- One step that may move from the body of a join to its jumps. -/
inductive Step where
  | lit (d : VarId) (t : LNIRType) (l : Lit)
  | op (d : VarId) (t : LNIRType) (o : PrimOp) (args : List VarId)
  | inc (x : VarId) (n : Nat)
  | dec (x : VarId) (n : Nat)

def Step.code : Step → Code → Code
  | .lit d t l, k => .letLit d t l k
  | .op d t o args, k => .letOp d t o args k
  | .inc x n, k => .rcInc x n k
  | .dec x n, k => .rcDec x n k

def Step.binds : Step → List Param
  | .lit d t _ | .op d t _ _ => [{ id := d, ty := t }]
  | .inc .. | .dec .. => []

def Step.reads : Step → List VarId
  | .lit .. => []
  | .op _ _ _ args => args
  | .inc x _ | .dec x _ => [x]

def build (P : List Step) (k : Code) : Code := P.foldr Step.code k

/-- The first steps that may move, at most `w`. -/
def take : Nat → Code → List Step × Code
  | w+1, .letLit d t l k => let (P, r) := take w k; (.lit d t l :: P, r)
  | w+1, .letOp d t o args k => let (P, r) := take w k; (.op d t o args :: P, r)
  | w+1, .rcInc x n k => let (P, r) := take w k; (.inc x n :: P, r)
  | w+1, .rcDec x n k => let (P, r) := take w k; (.dec x n :: P, r)
  | _, k => ([], k)

/-- Every step binds a new name and reads bound names, or names of the surrounding code. -/
def closed (outer scope : List VarId) : List Step → Bool
  | [] => true
  | s :: P => s.reads.all (fun x => scope.contains x || outer.contains x) &&
      s.binds.all (fun p => !scope.contains p.id) && closed outer (s.binds.map Param.id ++ scope) P

structure Split where
  params : List Param
  steps : List Step
  rest : Code
  /-- Names of the surrounding code that the steps read. -/
  outer : List VarId
  /-- What the join still needs. A field, so that a jump does not search `rest` again. -/
  kept : List Param

def ids (ps : List Param) : List VarId := ps.map Param.id

/-- The old parameters and the results of the prefix that `rest` uses. -/
def keep (params : List Param) (steps : List Step) (rest : Code) : List Param :=
  (params ++ steps.flatMap Step.binds).filter fun p => rest.usesVar p.id

/-- A longer prefix would copy more code to every jump than the object costs. -/
def maxSteps : Nat := 32

def Step.drops (scope : List VarId) : Step → Bool
  | .dec x _ => scope.contains x
  | _ => false

/-- Why a join keeps its parameters, in the order in which the pass tests. -/
inductive Kept where
  /-- The declaration is above `maxWork`; the pass leaves it alone. -/
  | work
  /-- No jump passes an object that was made in this declaration. -/
  | fresh
  /-- The join only borrows every such object, so its body does not free it. -/
  | borrowed
  /-- The first `maxSteps` steps free no such object, and the pass does not look further. -/
  | long (at_ : Stop)
  /-- The prefix ends here, and up to this point it frees no such object. -/
  | prefix (at_ : Stop)
  /-- Two names of the prefix or of the surrounding code clash. -/
  | names
  /-- The join would need a parameter of unit type. -/
  | unit
  /-- The object that the prefix drops is used after it. -/
  | used

/-- The steps to move and the code after them, if the steps drop a parameter that may be a fresh
object. They end at the last drop of a parameter or result; later steps gain nothing. Only the
first `maxSteps` steps are looked at, so most joins are refused without a walk over the code. -/
def cut (fresh : VarId → Bool) (ps : List Param) (b : Code) : Except Kept (List Step × Code) :=
  if ps.any (fun p => fresh p.id) then
    if ps.any (fun p => fresh p.id && !p.borrow) then
      let (P, r) := take maxSteps b
      let scope := ids ps ++ (P.flatMap Step.binds).map Param.id
      let n := P.length - P.reverse.findIdx (Step.drops scope)
      let steps := P.take n
      if ps.any (fun p => fresh p.id && !p.borrow &&
          steps.any (fun | .dec x 1 => x == p.id | _ => false)) then .ok (steps, build (P.drop n) r)
      else .error (if P.length = maxSteps then .long r else .prefix r)
    else .error .borrowed
  else .error .fresh

def candidate (fresh : VarId → Bool) (ps : List Param) (b : Code) : Option (List Step × Code) :=
  (cut fresh ps b).toOption

mutual
/-- `CopyForward.binders k ++ acc`, in one step for each step of `k`: no list is copied twice. -/
def bindersTo (acc : List VarId) : Code → List VarId
  | .letLit d _ _ k | .letOp d _ _ _ k | .alloc d _ _ _ k | .reuse d _ _ _ _ k
  | .call d _ _ _ k => d :: bindersTo acc k
  | .rcInc _ _ k | .rcDec _ _ k => bindersTo acc k
  | .cases _ as df => altBindersTo (optBindersTo acc df) as
  | .jp _ ps b k => ids ps ++ bindersTo (bindersTo acc k) b
  | .guard _ f r => bindersTo (bindersTo acc r) f
  | .ret _ | .unreachable | .jmp .. => acc
def altBindersTo (acc : List VarId) : List (Alt Code) → List VarId
  | [] => acc
  | .litAlt _ b :: as => bindersTo (altBindersTo acc as) b
  | .ctorAlt _ os ss b :: as => os ++ (ss.map Prod.fst ++ bindersTo (altBindersTo acc as) b)
def optBindersTo (acc : List VarId) : Option Code → List VarId
  | none => acc
  | some b => bindersTo acc b
end

/-- Split a join body when that removes a parameter which may be a fresh object.
Neither the body nor the code `k` with the jumps may bind an outer name again: then
each jump sees the value that the join captured. -/
def divide (fresh : VarId → Bool) (ps : List Param) (b k : Code) : Except Kept Split :=
  match cut fresh ps b with
  | .ok (steps, rest) =>
    let scope := ids ps ++ (steps.flatMap Step.binds).map Param.id
    let bound := ids ps ++ bindersTo (bindersTo [] k) b
    let s : Split := {
      params := ps, steps, rest, kept := keep ps steps rest
      outer := (steps.flatMap Step.reads).filter (fun x => !scope.contains x) }
    if (ids ps).Nodup ∧ closed s.outer (ids ps) s.steps ∧
        s.outer.all (fun x => !bound.contains x) then
      if s.kept.all (fun p => p.ty != .unit) then
        if ps.any (fun p => fresh p.id && !p.borrow && !s.rest.usesVar p.id &&
            s.steps.any (fun | .dec x 1 => x == p.id | _ => false)) then .ok s
        else .error .used
      else .error .unit
    else .error .names
  | .error why => .error why

def split (fresh : VarId → Bool) (ps : List Param) (b k : Code) : Option Split :=
  (divide fresh ps b k).toOption

theorem candidate_eq (fresh : VarId → Bool) (ps : List Param) (b : Code) : candidate fresh ps b =
  if ps.any (fun p => fresh p.id) then
    let (P, r) := take maxSteps b
    let scope := ids ps ++ (P.flatMap Step.binds).map Param.id
    let n := P.length - P.reverse.findIdx (Step.drops scope)
    let steps := P.take n
    if ps.any (fun p => fresh p.id && !p.borrow &&
        steps.any (fun | .dec x 1 => x == p.id | _ => false)) then some (steps, build (P.drop n) r)
    else none
  else none := by
  have none_owned (f : Param → Bool) (h : ¬ps.any (fun p => fresh p.id && !p.borrow) = true) :
      ps.any (fun p => fresh p.id && !p.borrow && f p) = false := by
    simp only [List.any_eq_true, not_exists, not_and] at h
    simp only [List.any_eq_false, Bool.and_eq_true]
    exact fun p hp hf => h p hp (by simpa using hf.1)
  simp only [candidate, cut, toOption_ite, toOption_ok, toOption_error]
  split
  · split
    · rfl
    · rename_i h; simp [none_owned _ h]
  · rfl

theorem ite_and' {α : Type} {p q : Prop} [Decidable p] [Decidable q] [Decidable (p ∧ q)] (a b : α) :
    (if p ∧ q then a else b) = if p then if q then a else b else b := by
  by_cases p <;> by_cases q <;> simp_all

theorem split_eq (fresh : VarId → Bool) (ps : List Param) (b k : Code) : split fresh ps b k =
  match candidate fresh ps b with
  | some (steps, rest) =>
    let scope := ids ps ++ (steps.flatMap Step.binds).map Param.id
    let bound := ids ps ++ bindersTo (bindersTo [] k) b
    let s : Split := {
      params := ps, steps, rest, kept := keep ps steps rest
      outer := (steps.flatMap Step.reads).filter (fun x => !scope.contains x) }
    if (ids ps).Nodup ∧ closed s.outer (ids ps) s.steps ∧
        s.outer.all (fun x => !bound.contains x) ∧
        s.kept.all (fun p => p.ty != .unit) ∧
        ps.any (fun p => fresh p.id && !p.borrow && !s.rest.usesVar p.id &&
          s.steps.any (fun | .dec x 1 => x == p.id | _ => false)) then some s else none
  | none => none := by
  unfold split divide candidate
  cases cut fresh ps b with
  | error => rfl
  | ok v =>
    simp only [toOption_ok, toOption_ite, toOption_error, ite_and']

/-- The prefix at one jump, with new names from `n` upwards. -/
def site (j : JoinPointId) (kept : List VarId) (σ : Rename) (n : Nat) : List Step → Code
  | [] => .jmp j (kept.map σ)
  | .lit d t l :: P => .letLit n t l (site j kept (σ.set d n) (n+1) P)
  | .op d t o args :: P => .letOp n t o (args.map σ) (site j kept (σ.set d n) (n+1) P)
  | .inc x k :: P => .rcInc (σ x) k (site j kept σ n P)
  | .dec x k :: P => .rcDec (σ x) k (site j kept σ n P)

def bindArgs : List VarId → List VarId → Rename
  | p :: ps, a :: args => Rename.set (bindArgs ps args) p a
  | _, _ => id

def above (args : List VarId) (n : Nat) : Nat := args.foldl (fun m a => max m (a + 1)) n

def jump (s : Split) (j : JoinPointId) (args : List VarId) (n : Nat) : Code × Nat :=
  if args.length = s.params.length then
    let m := above (args ++ s.outer) n
    (site j (ids s.kept) (bindArgs (ids s.params) args) m s.steps, m + s.steps.length)
  else (.jmp j args, n)

/-- Remove the first `n` steps, which now stand at the jumps. -/
def dropSteps : Nat → Code → Code
  | n+1, .letLit _ _ _ k | n+1, .letOp _ _ _ _ k | n+1, .rcInc _ _ k | n+1, .rcDec _ _ k => dropSteps n k
  | _, k => k

abbrev Splits := JoinPointId → Option Split
def Splits.set (S : Splits) (j : JoinPointId) (o : Option Split) : Splits :=
  fun i => if i = j then o else S i

/- `n` is the next unused name. The result does not depend on it for its meaning;
   later passes only want distinct binders. -/
mutual
def sink (fresh : VarId → Bool) (S : Splits) (n : Nat) : Code → Code × Nat
  | .letLit d t l k => let r := sink fresh S n k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k => let r := sink fresh S n k; (.letOp d t op args r.1, r.2)
  | .alloc d tag os ss k => let r := sink fresh S n k; (.alloc d tag os ss r.1, r.2)
  | .reuse d slot tag os ss k => let r := sink fresh S n k; (.reuse d slot tag os ss r.1, r.2)
  | .rcInc x c k => let r := sink fresh S n k; (.rcInc x c r.1, r.2)
  | .rcDec x c k => let r := sink fresh S n k; (.rcDec x c r.1, r.2)
  | .call d t f args k => let r := sink fresh S n k; (.call d t f args r.1, r.2)
  | .cases x as df =>
    let r := sinkAlts fresh S n as
    let q := sinkOpt fresh S r.2 df
    (.cases x r.1 q.1, q.2)
  | .jp j ps b k =>
    let o := split fresh ps b k
    let r := sink fresh (S.set j o) n b
    let q := sink fresh (S.set j o) r.2 k
    match o with
    | some s => (.jp j s.kept (dropSteps s.steps.length r.1) q.1, q.2)
    | none => (.jp j ps r.1 q.1, q.2)
  | .jmp j args =>
    match S j with
    | some s => jump s j args n
    | none => (.jmp j args, n)
  | .guard c f r =>
    let a := sink fresh S n f
    let b := sink fresh S a.2 r
    (.guard c a.1 b.1, b.2)
  | .ret x => (.ret x, n)
  | .unreachable => (.unreachable, n)
def sinkAlts (fresh : VarId → Bool) (S : Splits) (n : Nat) : List (Alt Code) → List (Alt Code) × Nat
  | [] => ([], n)
  | .litAlt l b :: as =>
    let r := sink fresh S n b
    let q := sinkAlts fresh S r.2 as
    (.litAlt l r.1 :: q.1, q.2)
  | .ctorAlt t os ss b :: as =>
    let r := sink fresh S n b
    let q := sinkAlts fresh S r.2 as
    (.ctorAlt t os ss r.1 :: q.1, q.2)
def sinkOpt (fresh : VarId → Bool) (S : Splits) (n : Nat) : Option Code → Option Code × Nat
  | none => (none, n)
  | some b => let r := sink fresh S n b; (some r.1, r.2)
end

/-- Where fresh objects are made and how names flow into join parameters.
Only the choice of joins depends on this, never the correctness of the result. -/
structure Flow where
  fresh : List VarId := []
  links : List (VarId × VarId) := []
  jumps : Bool := false

abbrev Scope := List (JoinPointId × List VarId)

mutual
def flow (js : Scope) (f : Flow) : Code → Flow
  | .letOp d _ .copy [x] k => flow js { f with links := (x, d) :: f.links } k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => flow js f k
  | .alloc d _ _ _ k => flow js { f with fresh := d :: f.fresh } k
  | .cases _ as df => flowOpt js (flowAlts js f as) df
  | .jp j ps b k => let js := (j, ids ps) :: js; flow js (flow js f b) k
  | .jmp j args => { f with links := args.zip ((js.lookup j).getD []) ++ f.links, jumps := true }
  | .guard _ a b => flow js (flow js f a) b
  | .ret _ | .unreachable => f
def flowAlts (js : Scope) (f : Flow) : List (Alt Code) → Flow
  | [] => f
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => flowAlts js (flow js f b) as
def flowOpt (js : Scope) (f : Flow) : Option Code → Flow
  | none => f
  | some b => flow js f b
end

/-- Follow the links a fixed number of times; a longer chain is only a missed gain.
The set is a bit mask, so that a proof can evaluate the pass. -/
def Flow.reach (f : Flow) : Nat :=
  let add := fun (s : Nat) x => if s.testBit x then s else s ||| 1 <<< x
  (List.range 8).foldl (fun s _ => f.links.foldl (fun s p => if s.testBit p.1 then add s p.2 else s) s)
    (f.fresh.foldl add 0)

/-- The number of variables of a condition, and the steps that `readVars` takes to list them: it
copies the list of the first part of each conjunction. -/
def condCost : GuardCond → Nat × Nat
  | .constBool _ => (0, 1)
  | .varTrue _ | .nonZero .. | .hasTag .. | .isUniqueObj _ => (1, 1)
  | .wordEq .. | .wordUlt .. | .ptrDisjoint .. => (2, 2)
  | .conj a b => let (v, c) := condCost a; let (v', c') := condCost b; (v + v', c + c' + v + 1)

mutual
/-- The number of steps and operands, and for all joins together the number of names that a split
looks for in the rest of the code: parameters, results and operands of the prefix. -/
def weigh (a : Nat × Nat) : Code → Nat × Nat
  | .letLit _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => weigh (a.1 + 1, a.2) k
  | .letOp _ _ _ args k | .call _ _ _ args k => weigh (a.1 + 1 + args.length, a.2) k
  | .alloc _ _ os ss k | .reuse _ _ _ os ss k => weigh (a.1 + 1 + os.length + ss.length, a.2) k
  | .cases _ as df => weighOpt (weighAlts (a.1 + 1, a.2) as) df
  | .jp _ ps b k =>
    let P := (take maxSteps b).1
    weigh (weigh (a.1 + 1 + ps.length, P.foldl (fun n s => n + 1 + s.reads.length) (a.2 + 2 + ps.length)) b) k
  | .jmp _ args => (a.1 + 1 + args.length, a.2)
  | .guard c f r => weigh (weigh (a.1 + 1 + (condCost c).2, a.2) f) r
  | .ret _ | .unreachable => (a.1 + 1, a.2)
def weighAlts (a : Nat × Nat) : List (Alt Code) → Nat × Nat
  | [] => a
  | .litAlt _ b :: as => weighAlts (weigh (a.1 + 1, a.2) b) as
  | .ctorAlt _ os ss b :: as => weighAlts (weigh (a.1 + 1 + os.length + ss.length, a.2) b) as
def weighOpt (a : Nat × Nat) : Option Code → Nat × Nat
  | none => a
  | some b => weigh a b
end

/-- Above this much work the pass leaves the declaration alone. -/
def maxWork : Nat := 2 ^ 24

/-- An upper bound for the work of one round. A split walks the declaration twice for
the binders and once for each name it looks for, and a step on the bit mask of `Flow.reach` touches
one word for 64 names. `maxVar` lists the variables of every condition, so it runs only below the limit. -/
def work (d : Decl) : Nat :=
  let (size, joins) := weigh (0, 0) d.body
  if joins = 0 || maxWork < size * joins then size * joins else size * (joins + d.maxVar / 64)

/-- The names that may hold a fresh object. Without a jump there is nothing to sink. -/
def findFresh (d : Decl) : Except Kept Nat :=
  if maxWork < work d then .error .work
  else
    let f := flow [] {} d.body
    .ok (if f.jumps then f.reach else 0)

def freshNames (d : Decl) : Nat := (findFresh d).toOption.getD 0

theorem freshNames_eq (d : Decl) : freshNames d =
  if maxWork < work d then 0
  else
    let f := flow [] {} d.body
    if f.jumps then f.reach else 0 := by
  unfold freshNames findFresh; split <;> rfl

def sinkDecl (d : Decl) : Decl :=
  { d with body := (sink (freshNames d).testBit (fun _ => none) (d.maxVar + 1) d.body).1 }

def sinkModule (m : Module) : Module := { m with decls := m.decls.map sinkDecl }

/-- A join that only passes its parameter on gets the prefix of the next join in one
round and loses it in the following one. -/
def rounds : Nat := 4
def sinkDecls : Nat → Decl → Decl
  | 0, d => d
  | n+1, d => if freshNames d = 0 then d else sinkDecls n (sinkDecl d)
def sinkRounds (n : Nat) (m : Module) : Module := { m with decls := m.decls.map (sinkDecls n) }

end LeanNative.Transform.ScalarJoinArgs
