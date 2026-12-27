import Lean.Compiler.LCNF.PhaseExt

/-! # The cells that a function allocates in its loops (`LeanNative/Driver/LoopCells.lean`)

A loop that is a function of its own returns its variables in a new tuple. Lean's own loop takes a tuple and fills the same one
again, so for an inner loop with few rounds the form of `Transform/FlatShapes.lean` can allocate more than Lean's. This file counts
on the compiled code how many cells a path allocates, for each depth of loops, and `Driver/FlatLoops.lean` keeps Lean's function
if the new one has more. The count is an estimate, and no correctness rests on it: its answer only selects between two functions
that are equal. It does not know how often a loop runs, or what a function allocates that the file does not define for `f`. -/

namespace LeanNative.Driver.LoopCells
open Lean Compiler LCNF

/-- Cells by depth: how many are allocated once, how many in each round of a loop, in each round of a loop in that, ... -/
abbrev Cells := List Nat

def Cells.add : Cells → Cells → Cells
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: Cells.add a b

/-- `a` has more cells than `b` at the greatest depth where they differ. -/
def Cells.more : Cells → Cells → Bool
  | [], _ => false
  | x :: a, b => Cells.more a b.tail || (!Cells.more b.tail a && x > b.headD 0)
termination_by a b => a.length + b.length
decreasing_by all_goals (cases b <;> simp <;> omega)

def Cells.max (a b : Cells) : Cells := if Cells.more b a then b else a

/-- The most expensive path that ends, if one does, and the most expensive one to each function whose code is being run already:
    another round of the loop that this function is. -/
structure Paths where
  ends : Option Cells := none
  back : List (Name × Cells) := []
  deriving Inhabited

def larger : Option Cells → Option Cells → Option Cells
  | some a, some b => some (a.max b)
  | a, b => a <|> b

/-- One or the other. -/
def Paths.or (p q : Paths) : Paths where
  ends := larger p.ends q.ends
  back := q.back.foldl (init := p.back) fun all (n, c) =>
    (n, ((all.lookup n).map (·.max c)).getD c) :: all.filter (·.1 != n)

/-- One after the other. -/
def Paths.andThen (p q : Paths) : Paths :=
  let rest := q.back.foldl (init := q.ends) fun all (_, c) => larger all (some c)
  let first := { p with ends := none, back := p.back.map fun (n, c) => (n, c.add (rest.getD [])) }
  match p.ends with
  | none => first
  | some c => first.or { ends := q.ends.map c.add, back := q.back.map fun (n, d) => (n, c.add d) }

def cells (n : Nat) : Paths := { ends := some [n] }

/-- The variables that say whether an object is shared, among them the parameters of a join point that get one. -/
partial def sharedFlags (c : Code .impure) (flags : Std.HashSet FVarId) : Std.HashSet FVarId :=
  let next := go c {} flags
  if next.size == flags.size then flags else sharedFlags c next
where
  go (c : Code .impure) (jps : Std.HashMap FVarId (Array (Param .impure))) (s : Std.HashSet FVarId) : Std.HashSet FVarId :=
    match c with
    | .let d k => go k jps (if d.value matches .isShared .. then s.insert d.fvarId else s)
    | .jp d k =>
      let jps := jps.insert d.fvarId d.params
      go k jps (go d.value jps s)
    | .jmp j args => ((jps.getD j #[]).zip args).foldl (init := s) fun s (p, a) =>
        match a with
        | .fvar x => if s.contains x then s.insert p.fvarId else s
        | _ => s
    | .cases c => c.alts.foldl (init := s) fun s a => go a.getCode jps s
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. | .inc (k := k) .. | .dec (k := k) ..
    | .del (k := k) .. => go k jps s
    | .return .. | .unreach .. => s

variable (code : Name → Option (Code .impure))

mutual

/-- The paths through `n` when the functions of `running` are being run. -/
partial def ofFun (n : Name) (running : List Name) : Paths :=
  if running.contains n then { back := [(n, [])] } else
  match code n with
  | none => cells 0
  | some c =>
    let p := ofCode (sharedFlags c {}) (n :: running) {} c
    match p.back.lookup n with
    | none => p
    | some round => (Paths.mk (some (0 :: round)) []).andThen { p with
        ends := some (p.ends.getD []), back := p.back.filter (·.1 != n) }

/-- An object that is not shared is filled again, so of a test for it only that path counts. -/
partial def ofCode (flags : Std.HashSet FVarId) (running : List Name) (jps : Std.HashMap FVarId Paths) : Code .impure → Paths
  | .let d k =>
    let here := match d.value with
      | .ctor i .. => cells (if i.isRef then 1 else 0)
      | .box t .. => cells (if [``UInt64, ``USize, ``Float].any t.isConstOf then 1 else 0)
      | .pap g .. => (cells 1).andThen (ofFun g running)
      | .fap g .. => ofFun g running
      | _ => cells 0
    here.andThen (ofCode flags running jps k)
  | .jp d k => ofCode flags running (jps.insert d.fvarId (ofCode flags running jps d.value)) k
  | .jmp j _ => jps.getD j (cells 0)
  | .cases c =>
    let own := c.alts.filter fun a => !flags.contains c.discr || (a matches .ctorAlt { cidx := 0, .. } _)
    (if own.isEmpty then c.alts else own).foldl (init := {}) fun p a => p.or (ofCode flags running jps a.getCode)
  | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. | .inc (k := k) .. | .dec (k := k) ..
  | .del (k := k) .. => ofCode flags running jps k
  | .return .. => cells 0
  | .unreach .. => {}

end

/-- The cells of `root`, with those of the functions that `helper` holds for. -/
def ofRoot (env : Environment) (root : Name) (helper : Name → Bool) : Cells :=
  let all := impureExt.getState env
  let code (n : Name) := if n == root || helper n then
      match all.find? n with
      | some { value := .code c, .. } => some c
      | _ => none
    else none
  (ofFun code root []).ends.getD []

end LeanNative.Driver.LoopCells
