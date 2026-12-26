import LeanNative.IR.LNIR0

/-! Loops over small naturals carry them as unboxed words.
A self-recursive declaration gets a second copy of its body as a join point. In that copy
every parameter used as a natural number is a tagged immediate, passed as its word and boxed
again at the head, so the backend sees the tag and drops the paths for big naturals. A tail
call tests its arguments: immediates go to the join point, anything else to the original. -/
namespace LeanNative.Transform.SmallLoop
open LeanNative.IR LeanNative.IR.LNIR0

/-- Runtime calls whose object arguments are all natural numbers. -/
def natCall (f : String) : Bool :=
  "lean_native_rt_nat_".toList.isPrefixOf f.toList ||
    ["lean_native_rt_uint8_of_nat", "lean_native_rt_uint16_of_nat", "lean_native_rt_uint32_of_nat",
     "lean_native_rt_uint64_of_nat", "lean_native_rt_usize_of_nat"].contains f

mutual
/-- `x` is an argument of a `natCall`. -/
def natUse (x : VarId) : Code → Bool
  | .call _ _ f xs k => (natCall f && xs.contains x) || natUse x k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k => natUse x k
  | .cases _ as df => natUseAlts x as || natUseOpt x df
  | .jp _ _ b k => natUse x b || natUse x k
  | .guard _ f r => natUse x f || natUse x r
  | .jmp .. | .ret _ | .unreachable => false
def natUseAlts (x : VarId) : List (Alt Code) → Bool
  | [] => false
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => natUse x b || natUseAlts x as
def natUseOpt (x : VarId) : Option Code → Bool
  | none => false
  | some b => natUse x b
end

/-- Go to the loop `j` if every marked argument is an immediate, else to `no`. -/
def enter (j : JoinPointId) (no : Code) : Nat → List (Bool × VarId) → List VarId → Code
  | _, [], acc => .jmp j acc.reverse
  | n, (false, x) :: r, acc => enter j no n r (x :: acc)
  | n, (true, x) :: r, acc =>
    .call n (.scalar .i8) "lean_native_rt_is_scalar" [x] <|
      .cases n [.litAlt (.word .i8 1) <|
        .call (n + 1) (.scalar .i64) "lean_native_rt_unbox" [x] <| enter j no (n + 2) r ((n + 1) :: acc)]
        (some no)

structure Loop where
  fn : String
  j : JoinPointId
  n : Nat
  mask : List Bool

mutual
/-- Send the tail calls of the declaration to the loop. -/
def tails (l : Loop) : Code → Code
  | .call z t f xs (.ret z') =>
    let c := .call z t f xs (.ret z')
    if f == l.fn && z == z' && xs.length == l.mask.length then enter l.j c l.n (l.mask.zip xs) [] else c
  | .call z t f xs k => .call z t f xs (tails l k)
  | .letLit d t v k => .letLit d t v (tails l k)
  | .letOp d t op xs k => .letOp d t op xs (tails l k)
  | .alloc d tag os ss k => .alloc d tag os ss (tails l k)
  | .reuse d x tag os ss k => .reuse d x tag os ss (tails l k)
  | .rcInc x n k => .rcInc x n (tails l k)
  | .rcDec x n k => .rcDec x n (tails l k)
  | .cases x as df => .cases x (tailsAlts l as) (tailsOpt l df)
  | .jp i ps b k => .jp i ps (tails l b) (tails l k)
  | .guard g f r => .guard g (tails l f) (tails l r)
  | .jmp i xs => .jmp i xs
  | .ret x => .ret x
  | .unreachable => .unreachable
def tailsAlts (l : Loop) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt v b :: as => .litAlt v (tails l b) :: tailsAlts l as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (tails l b) :: tailsAlts l as
def tailsOpt (l : Loop) : Option Code → Option Code
  | none => none
  | some b => some (tails l b)
end

mutual
def hasTail (fn : String) : Code → Bool
  | .call z _ f _ (.ret z') => f == fn && z == z'
  | .call _ _ _ _ k | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k => hasTail fn k
  | .cases _ as df => hasTailAlts fn as || hasTailOpt fn df
  | .jp _ _ b k => hasTail fn b || hasTail fn k
  | .guard _ f r => hasTail fn f || hasTail fn r
  | .jmp .. | .ret _ | .unreachable => false
def hasTailAlts (fn : String) : List (Alt Code) → Bool
  | [] => false
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => hasTail fn b || hasTailAlts fn as
def hasTailOpt (fn : String) : Option Code → Bool
  | none => false
  | some b => hasTail fn b
end

def small (d : Decl) (p : Param) : Bool := p.ty == .obj && natUse p.id d.body

/-- The loop parameters: the word `w + id` in place of a marked parameter. -/
def words (w : Nat) : List (Bool × Param) → List Param
  | [] => []
  | (false, p) :: r => p :: words w r
  | (true, p) :: r => { id := w + p.id, ty := .scalar .i64 } :: words w r

def rebox (w : Nat) (b : Code) : List (Bool × Param) → Code
  | [] => b
  | (false, _) :: r => rebox w b r
  | (true, p) :: r => .call p.id .obj "lean_native_rt_box" [w + p.id] (rebox w b r)

def marked (d : Decl) : List (Bool × Param) := d.params.map fun p => (small d p, p)

/-- All variables of the declaration are below this. -/
def bound (d : Decl) : Nat := d.maxVar + 1

/-- The join point holding the unchanged body. -/
def orig (d : Decl) : JoinPointId := d.body.maxJp + 1

def loopOf (d : Decl) : Loop :=
  { fn := d.name, j := orig d + 1, n := bound d + bound d, mask := (marked d).map (·.1) }

/-- Why the pass leaves a declaration as it is. -/
inductive Refusal
  | notRecursive
  /-- No boxed parameter is an argument of a `natCall`. -/
  | noNatParam
  | noTailCall
  /-- A body that already unboxes a natural was specialized before. -/
  | specialized
  | repeatedParam
  /-- The module itself defines a runtime call that the loop uses. -/
  | definesRuntime (fn : String)
  deriving Repr, DecidableEq

/-- The first reason against a copy of the body, `none` if the loop is built. -/
def refusal? (d : Decl) : Option Refusal :=
  if !d.recursive then some .notRecursive
  else if !(marked d).any (·.1) then some .noNatParam
  else if !hasTail d.name d.body then some .noTailCall
  else if d.body.callees.contains "lean_native_rt_unbox" then some .specialized
  else if (d.params.map (·.id)).Nodup then none
  else some .repeatedParam

def fires (d : Decl) : Bool := (refusal? d).isNone

def head (d : Decl) : Code := rebox (bound d) (tails (loopOf d) d.body) (marked d)

def looped (d : Decl) : Code :=
  .jp (orig d) [] d.body <| .jp (loopOf d).j (words (bound d) (marked d)) (head d) <|
    enter (loopOf d).j (.jmp (orig d) []) (loopOf d).n ((marked d).map fun q => (q.1, q.2.id)) []

def runDecl (d : Decl) : Decl := if fires d then { d with body := looped d } else d

/-- The module must not define the runtime calls that the loop uses. -/
def blocked? (m : Module) : Option Refusal :=
  (["lean_native_rt_is_scalar", "lean_native_rt_unbox", "lean_native_rt_box"].find? fun f =>
    (m.decls.find? (·.name == f)).isSome).map .definesRuntime

def enabled (m : Module) : Bool := m.decls.any fires && (blocked? m).isNone

/-- The decision for each declaration: the reason against the loop, or `none` where it is built. -/
def decisions (m : Module) : List (String × Option Refusal) :=
  m.decls.map fun d => (d.name, (blocked? m).or (refusal? d))

def runModule (m : Module) : Module :=
  if enabled m then { m with decls := m.decls.map runDecl } else m

end LeanNative.Transform.SmallLoop
