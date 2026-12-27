import LeanNative.Transform.Stop

/-! Fold fresh scalar record initialization before projection forwarding.
Only accept straight-line byte setters as emitted by `sset`, in any order.
`uset` takes a slot index, not a byte offset, and is deliberately separate.
Keep the literal and replace the call by a unit binding so that even captured
continuations have exactly the original environment. -/
namespace LeanNative.Transform.FoldScalarInit
open LeanNative.IR LeanNative.IR.LNIR0

def shim : ScalarTy → Option String
  | .i8 => some "lean_native_rt_ctor_set_uint8"
  | .i16 => some "lean_native_rt_ctor_set_uint16"
  | .i32 => some "lean_native_rt_ctor_set_uint32"
  | .i64 => some "lean_native_rt_ctor_set_uint64"
  | _ => none

abbrev Slots := List (VarId × ScalarTy)

def shims : List String := [ScalarTy.i8, .i16, .i32, .i64].filterMap shim

/-- The setters that the module does not define itself. Computed once, so that a write looks at
four names and not at every declaration. -/
def runtimeSetters (ds : List Decl) : List String := shims.filter fun fn => !ds.any (·.name == fn)

/-- Require a local consumer: only projections may read the object before the unique drop.
The walk ends at the next allocation or call, so all walks together are linear. -/
def localUse (d : VarId) : Code → Except Stop Unit
  | here@(.letOp y (.scalar t) (.projScalar _ s) [x] k) =>
    if y != d && (x != d || t == s) then localUse d k else .error here
  | here@(.letOp y .obj (.projObj _) [_] k) => if y != d then localUse d k else .error here
  | here@(.letLit y _ _ k) => if y != d then localUse d k else .error here
  | here@(.letOp y _ _ args k) => if y != d && !args.contains d then localUse d k else .error here
  | here@(.rcInc x _ k) => if x != d then localUse d k else .error here
  | here@(.rcDec x 1 _) => if x == d then .ok () else .error here
  | here => .error here

/-- The field at a byte offset, with the fields before and after it. -/
def field? : Nat → Slots → Option (Slots × (VarId × ScalarTy) × Slots)
  | _, [] => none
  | off, (z,s)::ss =>
    if off = 0 then some ([], (z,s), ss)
    else if s.byteSize ≤ off then
      match field? (off - s.byteSize) ss with
      | some (pre, f, post) => some ((z,s)::pre, f, post)
      | none => none
    else none

/-- At most this many fields, and this many writes to one object. Each write looks at the fields
and at the names bound by the writes before it. -/
def maxFields : Nat := 256

/-- Each of the next `w` writes replaces the operand of one field, in any order; `base` is the
offset of the first scalar field and `bound` holds the names bound since the allocation. The old
value of the field does not matter. The base case checks that no other write or alias precedes the
drop. -/
def gather (free : List String) (d : VarId) (base : Nat) :
    Nat → List VarId → Slots → Code → Except Stop (Slots × Code)
  | w+1, bound, ss, .letLit i (.scalar .i32) (.word .i32 off) here@(.call r .unit fn [a,b,x] k) =>
    match field? (off.toNat - base) ss with
    | some (pre, (_,s), post) =>
      if a = d ∧ b = i ∧ i ≠ d ∧ r ≠ d ∧ x ≠ i ∧ x ∉ bound ∧ shim s = some fn ∧ fn ∈ free ∧
          (ScalarTy.i32.clamp off).toNat = off.toNat ∧ base ≤ off.toNat ∧ off.toNat % s.byteSize = 0 then
        match gather free d base w (r::i::bound) (pre ++ (x,s)::post) k with
        | .ok (vs, body) => .ok (vs,
            .letLit i (.scalar .i32) (.word .i32 off) (.letLit r .unit .unit body))
        | .error e => .error e
      else .error here
    | none => .error here
  | _, _, ss, k =>
    match localUse d k with
    | .ok _ => .ok (ss, k)
    | .error e => .error e

def collect (free : List String) (d : VarId) (base w : Nat) (bound : List VarId) (ss : Slots) (k : Code) :
    Option (Slots × Code) := (gather free d base w bound ss k).toOption

theorem collect_eq (free : List String) (d : VarId) (base w : Nat) (bound : List VarId) (ss : Slots) (k : Code) :
    collect free d base w bound ss k = match w, bound, ss, k with
    | w+1, bound, ss, .letLit i (.scalar .i32) (.word .i32 off) (.call r .unit fn [a,b,x] k) =>
      match field? (off.toNat - base) ss with
      | some (pre, (_,s), post) =>
        if a = d ∧ b = i ∧ i ≠ d ∧ r ≠ d ∧ x ≠ i ∧ x ∉ bound ∧ shim s = some fn ∧ fn ∈ free ∧
            (ScalarTy.i32.clamp off).toNat = off.toNat ∧ base ≤ off.toNat ∧ off.toNat % s.byteSize = 0 then
          match collect free d base w (r::i::bound) (pre ++ (x,s)::post) k with
          | some (vs, body) => some (vs,
              .letLit i (.scalar .i32) (.word .i32 off) (.letLit r .unit .unit body))
          | none => none
        else none
      | none => none
    | _, _, ss, k => if (localUse d k).toOption.isSome then some (ss, k) else none := by
  unfold collect
  rw [gather.eq_def]
  split
  · dsimp only
    split
    · split
      · cases gather free d base _ _ _ _ <;> rfl
      · rfl
    · rfl
  · cases hu : localUse d k <;> simp_all

/-- The code starts like a write to a field. Without this there is nothing to fold. -/
def startsWrite : Code → Bool
  | .letLit _ _ _ (.call ..) => true
  | _ => false

/-- Why an allocation keeps its fields, in the order in which the pass tests. -/
inductive Kept where
  /-- The code after it does not start like a write. -/
  | start
  /-- It has no scalar field. -/
  | scalar
  /-- It has more than `maxFields` scalar fields. -/
  | fields
  /-- A write that does not fit, one write too many, or another use before the drop: the walk stopped here. -/
  | step (at_ : Stop)

def fill (free : List String) (d : VarId) (os : List VarId) (ss : Slots) (k : Code) : Except Kept (Slots × Code) :=
  if !startsWrite k then .error .start
  else if ss.isEmpty then .error .scalar
  else if !(ss.drop maxFields).isEmpty then .error .fields
  else (gather free d (8 * os.length) maxFields [d] ss k).mapError .step

def window (free : List String) (d : VarId) (tag : Nat) (os : List VarId) (ss : Slots) (k : Code) : Code :=
  match fill free d os ss k with
  | .ok (vs, body) => .alloc d tag os vs body
  | .error _ => .alloc d tag os ss k

theorem window_eq (free : List String) (d : VarId) (tag : Nat) (os : List VarId) (ss : Slots) (k : Code) :
    window free d tag os ss k =
  if startsWrite k ∧ !ss.isEmpty ∧ (ss.drop maxFields).isEmpty then
    match collect free d (8 * os.length) maxFields [d] ss k with
    | some (vs, body) => .alloc d tag os vs body
    | none => .alloc d tag os ss k
  else .alloc d tag os ss k := by
  unfold window fill collect
  cases startsWrite k <;> cases ss.isEmpty <;> cases (ss.drop maxFields).isEmpty <;> try rfl
  cases gather free d (8 * os.length) maxFields [d] ss k <;> rfl

/- Bottom-up traversal: each window sees already rewritten code. -/
mutual
def foldCode (free : List String) : Code → Code
  | .letLit d t l k => .letLit d t l (foldCode free k)
  | .letOp d t op args k => .letOp d t op args (foldCode free k)
  | .alloc d tag os ss k => window free d tag os ss (foldCode free k)
  | .reuse d slot tag os ss k => .reuse d slot tag os ss (foldCode free k)
  | .rcInc x n k => .rcInc x n (foldCode free k)
  | .rcDec x n k => .rcDec x n (foldCode free k)
  | .call d t f args k => .call d t f args (foldCode free k)
  | .cases x as df => .cases x (foldAlts free as) (foldOpt free df)
  | .jp i ps b k => .jp i ps (foldCode free b) (foldCode free k)
  | .guard c f r => .guard c (foldCode free f) (foldCode free r)
  | .ret x => .ret x
  | .jmp i args => .jmp i args
  | .unreachable => .unreachable
def foldAlts (free : List String) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (foldCode free b) :: foldAlts free as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (foldCode free b) :: foldAlts free as
def foldOpt (free : List String) : Option Code → Option Code
  | none => none
  | some b => some (foldCode free b)
end

def runDecl (free : List String) (d : Decl) : Decl := { d with body := foldCode free d.body }
def runModule (m : Module) : Module :=
  let free := runtimeSetters m.decls
  { m with decls := m.decls.map (runDecl free) }

end LeanNative.Transform.FoldScalarInit
