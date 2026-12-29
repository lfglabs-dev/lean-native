import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Transform.Stop

/-!
# Pass 2: Scalar & Non-Escaping Tuple Unboxing (`LeanNative.Transform.UnboxScalarTuple`)

Deterministic verified default pass #2:
1. **Scalar `box` → `unbox` roundtrip elimination**:
   Rewrites `unbox s (box s x) → copy x` and removes dead `box s x` bindings when the boxed
   temporary has zero remaining uses.
2. **Constructor field projection forwarding & non-escaping flat tuple unboxing**:
   Forwards `projObj idx` / `projScalar byteOff s` on locally allocated tuples/records (`alloc t tag objs scalars`)
   directly to `copy obj_idx` / `copy sc_var` (matching `m_objs[0]` byte layout `objs.length * 8 + cumulativeScalarByteOffset`),
   and eliminates non-escaping `alloc t ... (.rcDec t 1 k)`
   allocations (emitting balanced `rcDec obj_i 1` drops for any object fields `objs` so reference counts
   of caller-held objects remain exact!).
-/

namespace LeanNative.Transform.UnboxScalarTuple

open LeanNative.IR
open LeanNative.IR.LNIR0

structure UnboxEnv where
  boxedScalars : List (VarId × ScalarTy × VarId) := []
  localTuples  : List (VarId × Nat × List VarId × List (VarId × ScalarTy)) := []
  /-- Tuples built before some later drop. That drop may have freed a field, so forwarding an
      object field from here needs a witness that the field is still alive. -/
  heldTuples   : List (VarId × Nat × List VarId × List (VarId × ScalarTy)) := []
  /-- Scalar-only tuple layouts (`(tupleVar, numObjs, scalars)`): preserved across drops and
      across rebinding of object-field variables, never forwarding `projObj`. -/
  weakTuples   : List (VarId × Nat × List (VarId × ScalarTy)) := []
  /-- Steps that the search for the drop of one tuple may take. `runDecl` sets it. -/
  fuel         : Nat := 256
  /-- Field reads that may still become copies on this path. `CopyForward` looks through the rest
      of the code for each copy, so a fixed number keeps it linear. -/
  copies       : Nat := 128
  deriving Repr, Inhabited

def UnboxEnv.erase (u : UnboxEnv) (x : VarId) : UnboxEnv :=
  { fuel         := u.fuel
    copies       := u.copies
    boxedScalars := u.boxedScalars.filter (fun (b, _, src) => b != x && src != x)
    localTuples  := u.localTuples.filter (fun (t, _, objs, scs) =>
      t != x && !objs.contains x && !scs.any (·.1 == x))
    heldTuples   := u.heldTuples.filter (fun (t, _, objs, scs) =>
      t != x && !objs.contains x && !scs.any (·.1 == x))
    weakTuples   := u.weakTuples.filter (fun (t, _, scs) =>
      t != x && !scs.any (·.1 == x)) }

/-- Forget every tuple: a call or a reuse may write to its cell. -/
def UnboxEnv.clearTuples (u : UnboxEnv) : UnboxEnv :=
  { fuel := u.fuel, copies := u.copies, boxedScalars := u.boxedScalars }

/-- How many steps, tuples or fields one scan looks at. A fixed number keeps the pass linear in
    the size of the code; what lies further away is only a missed gain. -/
def reach : Nat := 32

/-- `l` has at most `n` elements. Looks at `n` of them. -/
def atMost {α : Type} (n : Nat) (l : List α) : Bool := (l.drop n).isEmpty

/-- A drop may free cells, and it never changes the fields of a cell that stays alive.
    Only the newest few tuples are kept, because every later binding looks at them. -/
def UnboxEnv.drop (u : UnboxEnv) : UnboxEnv :=
  { fuel := u.fuel
    copies := u.copies
    boxedScalars := u.boxedScalars
    heldTuples := ((u.localTuples.take reach ++ u.heldTuples).take reach).filter
      (fun (_, _, objs, scs) => atMost reach objs && atMost reach scs)
    weakTuples := (u.weakTuples.take reach).filter
      (fun (_, _, scs) => atMost reach scs) }

/-- One more field read became a copy. After the last one no tuple is known any more. -/
def UnboxEnv.copied (u : UnboxEnv) : UnboxEnv :=
  if u.copies ≤ 1 then { fuel := u.fuel, copies := 0, boxedScalars := u.boxedScalars }
  else { u with copies := u.copies - 1 }

def UnboxEnv.bindBox (u : UnboxEnv) (dst : VarId) (s : ScalarTy) (src : VarId) : UnboxEnv :=
  let u1 := u.erase dst
  if dst == src then u1
  else { u1 with boxedScalars := (dst, s, src) :: u1.boxedScalars }

def UnboxEnv.bindTuple (u : UnboxEnv) (dst : VarId) (tag : Nat)
    (objs : List VarId) (scalars : List (VarId × ScalarTy)) : UnboxEnv :=
  let u1 := u.erase dst
  if u.copies == 0 || objs.contains dst || scalars.any (·.1 == dst) then u1
  else
    { u1 with
      localTuples := (dst, tag, objs, scalars) :: u1.localTuples
      weakTuples  := (dst, objs.length, scalars) :: u1.weakTuples }

def UnboxEnv.lookupBox? (u : UnboxEnv) (b : VarId) (s : ScalarTy) : Option VarId :=
  (u.boxedScalars.find? (fun (id, s', _) => id == b && s' == s)).map (fun (_, _, src) => src)

def UnboxEnv.lookupObjField? (u : UnboxEnv) (t : VarId) (idx : Nat) : Option VarId := do
  let (_, _, objs, _) ← u.localTuples.find? (fun (id, _, _, _) => id == t)
  objs[idx]?

/-- Look up a scalar variable of exact type `s` at byte offset `off` inside a constructor's scalar payload list. -/
def lookupScalarVarAtByte? : Nat → ScalarTy → List (VarId × ScalarTy) → Option VarId
  | _, _, [] => none
  | 0, s, (v, sStored) :: _ =>
    if sStored == s then some v else none
  | off, s, (_, sStored) :: rest =>
    let w := sStored.byteSize
    if off < w then none else lookupScalarVarAtByte? (off - w) s rest

def UnboxEnv.lookupScalarField? (u : UnboxEnv) (t : VarId) (byteOff : Nat) (s : ScalarTy) : Option VarId := do
  let (_, _, objs, scs) ← u.localTuples.find? (fun (id, _, _, _) => id == t)
  let objBytes := objs.length * 8
  if byteOff < objBytes then none
  else lookupScalarVarAtByte? (byteOff - objBytes) s scs

def UnboxEnv.weakScalarField? (u : UnboxEnv) (t : VarId) (byteOff : Nat) (s : ScalarTy) : Option VarId := do
  let (_, numObjs, scs) ← u.weakTuples.find? (fun (id, _, _) => id == t)
  let objBytes := numObjs * 8
  if byteOff < objBytes then none
  else lookupScalarVarAtByte? (byteOff - objBytes) s scs

/-- One of the next `w` steps of `k`, the last of them included, needs `x` alive, so `x` is alive before `k`. -/
def witnessed (x : VarId) : Nat → Code → Bool
  | w+1, .rcInc y _ k | w+1, .rcDec y _ k => y == x || witnessed x w k
  | w+1, .letLit dst _ _ k | w+1, .letOp dst _ _ _ k => dst != x && witnessed x w k
  | _+1, .alloc _ _ objs _ _ => (objs.take reach).contains x
  | _+1, .ret y => y == x
  | _, _ => false

/-- The variable that holds object field `idx` of `t`; `dst` is its new name in `k`. -/
def UnboxEnv.objField? (u : UnboxEnv) (t : VarId) (idx : Nat) (dst : VarId) (k : Code) : Option VarId :=
  match u.lookupObjField? t idx with
  | some x => some x
  | none => if witnessed dst reach k then { u with localTuples := u.heldTuples }.lookupObjField? t idx else none

/-- The variable that holds the scalar of type `s` at `byteOff` of `t`. -/
def UnboxEnv.scalarField? (u : UnboxEnv) (t : VarId) (byteOff : Nat) (s : ScalarTy) : Option VarId :=
  match u.lookupScalarField? t byteOff s with
  | some x => some x
  | none =>
    match { u with localTuples := u.heldTuples }.lookupScalarField? t byteOff s with
    | some x => some x
    | none => u.weakScalarField? t byteOff s

/-- Why an instruction stays, in the order in which the pass tests. -/
inductive Kept where
  /-- The instruction reads another type than it binds. -/
  | type
  /-- The scalar has more than 32 bits. -/
  | wide
  /-- The pass knows no variable that holds the value. -/
  | unknown
  /-- An increment of another number than one. -/
  | count
  /-- No matching drop: the walk stopped here. -/
  | drop (at_ : Stop)
  /-- The steps of the search ran out here; the pass does not look further. -/
  | far (at_ : Stop)

/-- The scalar in the box `src`. -/
def UnboxEnv.raw (u : UnboxEnv) (src : VarId) (s s' : ScalarTy) : Except Kept VarId :=
  if s == s' then
    if s.bits ≤ 32 then
      match u.lookupBox? src s with
      | some x => .ok x
      | none => .error .unknown
    else .error .wide
  else .error .type

/-- The scalar field at `byteOff` of `src`. -/
def UnboxEnv.field (u : UnboxEnv) (src : VarId) (byteOff : Nat) (s s' : ScalarTy) : Except Kept VarId :=
  if s == s' then
    match u.scalarField? src byteOff s with
    | some x => .ok x
    | none => .error .unknown
  else .error .type

/-- Look for `x` among the variables of a condition, in at most `w` steps. -/
def seekCond (x : VarId) (w : Nat) : GuardCond → Bool × Nat
  | .constBool _ => (false, w - 1)
  | .varTrue v | .nonZero _ v | .hasTag v _ | .isUniqueObj v => (w != 0 && v == x, w - 1)
  | .wordEq _ a b | .wordUlt _ a b | .ptrDisjoint a b => (w != 0 && (a == x || b == x), w - 1)
  | .conj g1 g2 =>
    if w == 0 then (false, 0)
    else
      let r := seekCond x (w - 1) g1
      if r.1 then r else seekCond x r.2 g2

/-- What a search for a use found: `used`, the steps that are `left`, and the code it came to last. When no steps are left,
that is where they ran out. -/
structure Look where
  used : Bool
  left : Nat
  last : Stop

/-- Search on in the next part of the code, unless the use is found or no steps are left. -/
def Look.on (r : Look) (next : Nat → Look) : Look := if r.used || r.left == 0 then r else next r.left

mutual

/-- Look for a use of `x` in the next `w` steps of all branches together. `used` implies `Code.usesVar`. Not `used` with
steps left means that there is no use: the search saw everything up to the end or to a new binding of `x`. -/
def look (x : VarId) (w : Nat) : Code → Look
  | here@(.letLit dst _ _ k) => if w == 0 || dst == x then ⟨false, w - 1, here⟩ else look x (w - 1) k
  | here@(.letOp dst _ _ args k) | here@(.call dst _ _ args k) =>
    if (args.take w).contains x then ⟨true, w, here⟩
    else if w == 0 || dst == x then ⟨false, w - 1 - (args.take w).length, here⟩
    else look x (w - 1 - (args.take w).length) k
  | here@(.alloc dst _ objs scalars k) =>
    if (objs.take w).contains x || (scalars.take w).any (·.1 == x) then ⟨true, w, here⟩
    else if w == 0 || dst == x then ⟨false, w - 1 - (objs.take w).length - (scalars.take w).length, here⟩
    else look x (w - 1 - (objs.take w).length - (scalars.take w).length) k
  | here@(.reuse dst slot _ objs scalars k) =>
    if w == 0 then ⟨false, 0, here⟩
    else if slot == x || (objs.take w).contains x || (scalars.take w).any (·.1 == x) then ⟨true, w, here⟩
    else if dst == x then ⟨false, w - 1 - (objs.take w).length - (scalars.take w).length, here⟩
    else look x (w - 1 - (objs.take w).length - (scalars.take w).length) k
  | here@(.rcInc y _ k) | here@(.rcDec y _ k) =>
    if w == 0 then ⟨false, 0, here⟩ else if y == x then ⟨true, w, here⟩ else look x (w - 1) k
  | here@(.cases scrut alts default?) =>
    if w == 0 then ⟨false, 0, here⟩ else if scrut == x then ⟨true, w, here⟩
    else (lookAlts here x (w - 1) alts).on fun w => lookOpt here x w default?
  | here@(.jp _ params body k) =>
    if w == 0 || !atMost w params then ⟨false, 0, here⟩
    else
      let w' := w - 1 - params.length
      (if params.any (·.id == x) then ⟨false, w', here⟩ else look x w' body).on fun w => look x w k
  | here@(.jmp _ args) => ⟨(args.take w).contains x, w - 1 - (args.take w).length, here⟩
  | here@(.guard cond fast ref) =>
    if w == 0 then ⟨false, 0, here⟩
    else
      let r := seekCond x (w - 1) cond
      ((Look.mk r.1 r.2 here).on fun w => look x w fast).on fun w => look x w ref
  | here@(.ret src) => ⟨w != 0 && src == x, w - 1, here⟩
  | .unreachable => ⟨false, w - 1, .unreachable⟩

/-- The alternatives of the `cases` that `here` starts with. -/
def lookAlts (here : Stop) (x : VarId) (w : Nat) : List (Alt Code) → Look
  | [] => ⟨false, w, here⟩
  | .litAlt _ body :: rest =>
    if w == 0 then ⟨false, 0, here⟩ else (look x (w - 1) body).on fun w => lookAlts here x w rest
  | .ctorAlt _ ob sb body :: rest =>
    if w == 0 || !atMost w ob || !atMost w sb then ⟨false, 0, here⟩
    else
      let w' := w - 1 - ob.length - sb.length
      (if ob.contains x || sb.any (·.1 == x) then ⟨false, w', here⟩ else look x w' body).on fun w =>
        lookAlts here x w rest

def lookOpt (here : Stop) (x : VarId) (w : Nat) : Option Code → Look
  | none => ⟨false, w, here⟩
  | some d => look x w d

end

/-- `look` without the place. The proofs are about these. -/
def Look.out (r : Look) : Bool × Nat := (r.used, r.left)
def seek (x : VarId) (w : Nat) (k : Code) : Bool × Nat := (look x w k).out
def seekAlts (x : VarId) (w : Nat) (as : List (Alt Code)) : Bool × Nat := (lookAlts .unreachable x w as).out
def seekOpt (x : VarId) (w : Nat) (d : Option Code) : Bool × Nat := (lookOpt .unreachable x w d).out

theorem look_zero (x : VarId) (c : Code) : (look x 0 c).out = (false, 0) := by
  cases c <;> simp [look, Look.out]

theorem lookAlts_zero (h : Stop) (x : VarId) (as : List (Alt Code)) : (lookAlts h x 0 as).out = (false, 0) := by
  rcases as with _ | ⟨_ | _, _⟩ <;> simp [lookAlts, Look.out]

theorem lookOpt_out (h : Stop) (x : VarId) (w : Nat) (d : Option Code) : (lookOpt h x w d).out = seekOpt x w d := by
  cases d <;> simp only [seekOpt, lookOpt, Look.out]

theorem lookOpt_zero (h : Stop) (x : VarId) (d : Option Code) : (lookOpt h x 0 d).out = (false, 0) := by
  cases d
  · rfl
  · exact look_zero ..

theorem on_out (r : Look) (f : Nat → Look) (h : (f 0).out = (false, 0)) :
    (r.on f).out = if r.out.1 then r.out else (f r.out.2).out := by
  obtain ⟨u, l, p⟩ := r
  cases u <;> cases l <;> simp_all [Look.on, Look.out]

theorem lookAlts_out (h : Stop) (x : VarId) : ∀ (as : List (Alt Code)) (w : Nat), (lookAlts h x w as).out = seekAlts x w as
  | [], _ => by simp only [seekAlts, lookAlts, Look.out]
  | .litAlt _ b :: as, w | .ctorAlt _ _ _ b :: as, w => by
    have ih := lookAlts_out h x as
    simp only [seekAlts, lookAlts] at ih ⊢
    split
    · rfl
    · rw [on_out _ _ (lookAlts_zero ..), on_out _ _ (lookAlts_zero ..)]; simp only [ih] <;> split <;> rfl

theorem seek_eqs (x : VarId) (w : Nat) :
    (∀ dst ty l k, seek x w (.letLit dst ty l k) = if w == 0 || dst == x then (false, w - 1) else seek x (w - 1) k) ∧
    (∀ dst ty op args k, seek x w (.letOp dst ty op args k) =
      if (args.take w).contains x then (true, w)
      else if w == 0 || dst == x then (false, w - 1 - (args.take w).length)
      else seek x (w - 1 - (args.take w).length) k) ∧
    (∀ dst ty fn args k, seek x w (.call dst ty fn args k) =
      if (args.take w).contains x then (true, w)
      else if w == 0 || dst == x then (false, w - 1 - (args.take w).length)
      else seek x (w - 1 - (args.take w).length) k) ∧
    (∀ dst tag objs scalars k, seek x w (.alloc dst tag objs scalars k) =
      if (objs.take w).contains x || (scalars.take w).any (·.1 == x) then (true, w)
      else if w == 0 || dst == x then (false, w - 1 - (objs.take w).length - (scalars.take w).length)
      else seek x (w - 1 - (objs.take w).length - (scalars.take w).length) k) ∧
    (∀ dst slot tag objs scalars k, seek x w (.reuse dst slot tag objs scalars k) =
      if w == 0 then (false, 0)
      else if slot == x || (objs.take w).contains x || (scalars.take w).any (·.1 == x) then (true, w)
      else if dst == x then (false, w - 1 - (objs.take w).length - (scalars.take w).length)
      else seek x (w - 1 - (objs.take w).length - (scalars.take w).length) k) ∧
    (∀ y n k, seek x w (.rcInc y n k) =
      if w == 0 then (false, 0) else if y == x then (true, w) else seek x (w - 1) k) ∧
    (∀ y n k, seek x w (.rcDec y n k) =
      if w == 0 then (false, 0) else if y == x then (true, w) else seek x (w - 1) k) ∧
    (∀ scrut alts default?, seek x w (.cases scrut alts default?) =
      if w == 0 then (false, 0) else if scrut == x then (true, w)
      else
        let r := seekAlts x (w - 1) alts
        if r.1 then r else seekOpt x r.2 default?) ∧
    (∀ j params body k, seek x w (.jp j params body k) =
      if w == 0 || !atMost w params then (false, 0)
      else
        let w' := w - 1 - params.length
        let r := if params.any (·.id == x) then (false, w') else seek x w' body
        if r.1 then r else seek x r.2 k) ∧
    (∀ j args, seek x w (.jmp j args) = ((args.take w).contains x, w - 1 - (args.take w).length)) ∧
    (∀ cond fast ref, seek x w (.guard cond fast ref) =
      if w == 0 then (false, 0)
      else
        let r := seekCond x (w - 1) cond
        if r.1 then r
        else
          let r := seek x r.2 fast
          if r.1 then r else seek x r.2 ref) ∧
    (∀ src, seek x w (.ret src) = (w != 0 && src == x, w - 1)) ∧
    seek x w .unreachable = (false, w - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [seek, look]
  case refine_8 =>
    split
    · rfl
    · split
      · rfl
      · rw [on_out _ _ (lookOpt_zero ..)]; simp only [lookAlts_out, lookOpt_out]
  case refine_9 =>
    split
    · rfl
    · rw [on_out _ _ (look_zero ..)]; split <;> rfl
  case refine_11 =>
    split
    · rfl
    · rw [on_out _ _ (look_zero ..), on_out _ _ (look_zero ..)]
      generalize seekCond _ _ _ = r
      obtain ⟨_ | _, _⟩ := r <;> rfl
  all_goals repeat' split
  all_goals rfl

theorem seekAlts_eqs (x : VarId) (w : Nat) :
    seekAlts x w [] = (false, w) ∧
    (∀ l body rest, seekAlts x w (.litAlt l body :: rest) =
      if w == 0 then (false, 0)
      else
        let r := seek x (w - 1) body
        if r.1 then r else seekAlts x r.2 rest) ∧
    (∀ tag ob sb body rest, seekAlts x w (.ctorAlt tag ob sb body :: rest) =
      if w == 0 || !atMost w ob || !atMost w sb then (false, 0)
      else
        let w' := w - 1 - ob.length - sb.length
        let r := if ob.contains x || sb.any (·.1 == x) then (false, w') else seek x w' body
        if r.1 then r else seekAlts x r.2 rest) ∧
    seekOpt x w none = (false, w) ∧ (∀ d, seekOpt x w (some d) = seek x w d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [seekAlts, seekOpt, lookAlts, lookOpt, seek] <;> try rfl
  all_goals
    split
    · rfl
    · rw [on_out _ _ (lookAlts_zero ..)]
      first
        | rfl
        | split <;> rfl

/-- Find the one drop of `t`, a new tuple with the fields `objs`, and put drops of the fields in its
place. Only pure steps, increments and other drops may come before it, none of them may touch `t` or
a field, and nothing may use `t` after it. The search takes at most `w` steps and refuses when they
run out. The second result is what is left of them. -/
def dropTuple (t : VarId) (objs : List VarId) (w : Nat) : Code → Except Kept Code × Nat
  | here@(.rcDec src n k) =>
    let w' := w - 1 - objs.length
    if w' == 0 then (.error (.far here), 0)
    else if src == t then
      if n == 1 then
        let r := look t w' k
        (if r.used then .error (.drop here)
          else if r.left == 0 then .error (.far r.last)
          else .ok (objs.foldr (fun oi acc => .rcDec oi 1 acc) k), r.left)
      else (.error (.drop here), w')
    else if objs.contains src then (.error (.drop here), w')
    else let r := dropTuple t objs w' k; (r.1.map (.rcDec src n), r.2)
  | here@(.letLit dst ty lit k) =>
    let w' := w - 1 - objs.length
    if w' == 0 then (.error (.far here), 0)
    else if dst == t || objs.contains dst then (.error (.drop here), w')
    else let r := dropTuple t objs w' k; (r.1.map (.letLit dst ty lit), r.2)
  | here@(.letOp dst ty op args k) =>
    let w' := w - 1 - objs.length - (args.take w).length
    if w' == 0 then (.error (.far here), 0)
    else if dst == t || objs.contains dst || args.contains t || op == .isShared then (.error (.drop here), w')
    else let r := dropTuple t objs w' k; (r.1.map (.letOp dst ty op args), r.2)
  | here@(.rcInc src n k) =>
    if w - 1 == 0 then (.error (.far here), 0)
    else if src == t then (.error (.drop here), w - 1)
    else let r := dropTuple t objs (w - 1) k; (r.1.map (.rcInc src n), r.2)
  | here@(.alloc dst tag objs2 scs2 k) =>
    let w' := w - 1 - objs.length - (objs2.take w).length - (scs2.take w).length
    if w' == 0 then (.error (.far here), 0)
    else if dst == t || objs.contains dst || objs2.contains t || scs2.any (·.1 == t) then
      (.error (.drop here), w')
    else let r := dropTuple t objs w' k; (r.1.map (.alloc dst tag objs2 scs2), r.2)
  | here => (.error (.drop here), w - 1)

def dropTuple? (t : VarId) (objs : List VarId) (w : Nat) (k : Code) : Option Code × Nat :=
  ((dropTuple t objs w k).1.toOption, (dropTuple t objs w k).2)

theorem dropTuple_eqs (t : VarId) (objs : List VarId) (w : Nat) :
    (∀ src n k, dropTuple? t objs w (.rcDec src n k) =
      let w' := w - 1 - objs.length
      if w' == 0 then (none, 0)
      else if src == t then
        if n == 1 then
          let r := seek t w' k
          (if !r.1 && r.2 != 0 then some (objs.foldr (fun oi acc => .rcDec oi 1 acc) k) else none, r.2)
        else (none, w')
      else if objs.contains src then (none, w')
      else let r := dropTuple? t objs w' k; (r.1.map (.rcDec src n), r.2)) ∧
    (∀ dst ty lit k, dropTuple? t objs w (.letLit dst ty lit k) =
      let w' := w - 1 - objs.length
      if w' == 0 then (none, 0)
      else if dst == t || objs.contains dst then (none, w')
      else let r := dropTuple? t objs w' k; (r.1.map (.letLit dst ty lit), r.2)) ∧
    (∀ dst ty op args k, dropTuple? t objs w (.letOp dst ty op args k) =
      let w' := w - 1 - objs.length - (args.take w).length
      if w' == 0 then (none, 0)
      else if dst == t || objs.contains dst || args.contains t || op == .isShared then (none, w')
      else let r := dropTuple? t objs w' k; (r.1.map (.letOp dst ty op args), r.2)) ∧
    (∀ src n k, dropTuple? t objs w (.rcInc src n k) =
      if w - 1 == 0 then (none, 0)
      else if src == t then (none, w - 1)
      else let r := dropTuple? t objs (w - 1) k; (r.1.map (.rcInc src n), r.2)) ∧
    (∀ dst tag objs2 scs2 k, dropTuple? t objs w (.alloc dst tag objs2 scs2 k) =
      let w' := w - 1 - objs.length - (objs2.take w).length - (scs2.take w).length
      if w' == 0 then (none, 0)
      else if dst == t || objs.contains dst || objs2.contains t || scs2.any (·.1 == t) then (none, w')
      else let r := dropTuple? t objs w' k; (r.1.map (.alloc dst tag objs2 scs2), r.2)) ∧
    (∀ d s g os ss k, dropTuple? t objs w (.reuse d s g os ss k) = (none, w - 1)) ∧
    (∀ d ty f as k, dropTuple? t objs w (.call d ty f as k) = (none, w - 1)) ∧
    (∀ y as d, dropTuple? t objs w (.cases y as d) = (none, w - 1)) ∧
    (∀ j ps b k, dropTuple? t objs w (.jp j ps b k) = (none, w - 1)) ∧
    (∀ j as, dropTuple? t objs w (.jmp j as) = (none, w - 1)) ∧
    (∀ c f r, dropTuple? t objs w (.guard c f r) = (none, w - 1)) ∧
    (∀ y, dropTuple? t objs w (.ret y) = (none, w - 1)) ∧
    dropTuple? t objs w .unreachable = (none, w - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [dropTuple?, dropTuple, seek, Look.out] <;> repeat' split
  all_goals simp_all

/-- Delete the drop that balances an increment of `x`, if it is one of the next `w` steps. Only
    pure steps and other increments may stand between them, and `x` must stay in use, so its
    owner still holds it. The second result counts the steps looked at. -/
def pair (x : VarId) : Nat → Code → Except Kept Code × Nat
  | 0, here => (.error (.far here), 1)
  | _+1, here@(.rcDec y n k) =>
    if y == x && n == 1 then
      let r := look x reach k
      (if r.used then .ok k else .error (if r.left == 0 then .far r.last else .drop here), 1 + (reach - r.left))
    else (.error (.drop here), 1)
  | w+1, here@(.letLit dst ty lit k) =>
    if dst == x then (.error (.drop here), 1)
    else let r := pair x w k; (r.1.map (.letLit dst ty lit), r.2 + 1)
  | w+1, here@(.letOp dst ty op args k) =>
    if dst == x || op == .isShared then (.error (.drop here), 1)
    else let r := pair x w k; (r.1.map (.letOp dst ty op args), r.2 + 1)
  | w+1, .rcInc y n k => let r := pair x w k; (r.1.map (.rcInc y n), r.2 + 1)
  | _+1, here => (.error (.drop here), 1)

def dropPair? (x : VarId) (w : Nat) (k : Code) : Option Code × Nat :=
  ((pair x w k).1.toOption, (pair x w k).2)

theorem pair_eqs :
    (∀ x w y n k, dropPair? x (w+1) (.rcDec y n k) =
      if y == x && n == 1 then
        let r := seek x reach k
        (if r.1 then some k else none, 1 + (reach - r.2))
      else (none, 1)) ∧
    (∀ x w dst ty lit k, dropPair? x (w+1) (.letLit dst ty lit k) =
      if dst == x then (none, 1)
      else let r := dropPair? x w k; (r.1.map (.letLit dst ty lit), r.2 + 1)) ∧
    (∀ x w dst ty op args k, dropPair? x (w+1) (.letOp dst ty op args k) =
      if dst == x || op == .isShared then (none, 1)
      else let r := dropPair? x w k; (r.1.map (.letOp dst ty op args), r.2 + 1)) ∧
    (∀ x w y n k, dropPair? x (w+1) (.rcInc y n k) =
      let r := dropPair? x w k; (r.1.map (.rcInc y n), r.2 + 1)) ∧
    (∀ x k, dropPair? x 0 k = (none, 1)) ∧
    (∀ x w d g os ss k, dropPair? x (w+1) (.alloc d g os ss k) = (none, 1)) ∧
    (∀ x w d s g os ss k, dropPair? x (w+1) (.reuse d s g os ss k) = (none, 1)) ∧
    (∀ x w d ty f as k, dropPair? x (w+1) (.call d ty f as k) = (none, 1)) ∧
    (∀ x w y as d, dropPair? x (w+1) (.cases y as d) = (none, 1)) ∧
    (∀ x w j ps b k, dropPair? x (w+1) (.jp j ps b k) = (none, 1)) ∧
    (∀ x w j as, dropPair? x (w+1) (.jmp j as) = (none, 1)) ∧
    (∀ x w c f r, dropPair? x (w+1) (.guard c f r) = (none, 1)) ∧
    (∀ x w y, dropPair? x (w+1) (.ret y) = (none, 1)) ∧
    (∀ x w, dropPair? x (w+1) .unreachable = (none, 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [dropPair?, pair, seek, Look.out] <;> repeat' split
  all_goals simp_all

/-- The code after an increment, without the drop that balances it. -/
def balance (x : VarId) (n : Nat) (k : Code) : Except Kept Code × Nat :=
  if n == 1 then pair x reach k else (.error .count, 1)

/-- A deleted drop may have hidden the drop of a later increment: try the next `w` increments
    again, the last one first. Only a deletion causes another try, and each deletion removes an
    increment, so the steps of all calls together stay linear in the size of the code. -/
def settle : Nat → Code → Code × Nat
  | w+1, .rcInc x n k =>
    let a := settle w k
    let r := balance x n a.1
    match r.1 with
    | .ok k' => let b := settle w k'; (b.1, a.2 + r.2 + b.2)
    | .error _ => (.rcInc x n a.1, a.2 + r.2)
  | _, k => (k, 1)

/-- An increment in front of settled code, unless a later drop balances it. When nothing is
    deleted, `k` stays as it is and is not looked at again. -/
def incStep (x : VarId) (n : Nat) (k : Code) : Code × Nat :=
  let r := balance x n k
  match r.1 with
  | .ok k' => let b := settle reach k'; (b.1, r.2 + b.2)
  | .error _ => (.rcInc x n k, r.2)

theorem settle_eq (w : Nat) (x : VarId) (n : Nat) (k : Code) : settle (w+1) (.rcInc x n k) =
    let a := settle w k
    if n == 1 then
      let r := dropPair? x reach a.1
      match r.1 with
      | some k' => let b := settle w k'; (b.1, a.2 + r.2 + b.2)
      | none => (.rcInc x n a.1, a.2 + r.2)
    else (.rcInc x n a.1, a.2 + 1) := by
  cases h : n == 1 <;>
    simp only [settle, balance, dropPair?, h, Bool.false_eq_true, ite_true, ite_false]
  cases (pair x reach (settle w k).1).1 <;> rfl

theorem incStep_eq (x : VarId) (n : Nat) (k : Code) : incStep x n k =
    if n == 1 then
      let r := dropPair? x reach k
      match r.1 with
      | some k' => let b := settle reach k'; (b.1, r.2 + b.2)
      | none => (.rcInc x n k, r.2)
    else (.rcInc x n k, 1) := by
  cases h : n == 1 <;>
    simp only [incStep, balance, dropPair?, h, Bool.false_eq_true, ite_true, ite_false]
  cases (pair x reach k).1 <;> rfl

mutual

def unboxAlt (u : UnboxEnv) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl UnboxEnv.erase u
    .ctorAlt tag ob sb (unboxCode u' body)
  | .litAlt l body =>
    .litAlt l (unboxCode u body)

def unboxAltList (u : UnboxEnv) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => unboxAlt u a :: unboxAltList u rest

def unboxOpt (u : UnboxEnv) : Option Code → Option Code
  | none => none
  | some d => some (unboxCode u d)

/-- Total single-pass scalar `box`/`unbox` & non-escaping tuple unboxing over `LNIR0.Code`. -/
def unboxCode (u : UnboxEnv) : Code → Code
  | .letLit dst ty lit k =>
    .letLit dst ty lit (unboxCode (u.erase dst) k)
  | .letOp dst .obj (.box s) [src] k =>
    if s.bits ≤ 32 then
      let k' := unboxCode (u.bindBox dst s src) k
      if !k'.usesVar dst then k'
      else .letOp dst .obj (.box s) [src] k'
    else
      .letOp dst .obj (.box s) [src] (unboxCode (u.erase dst) k)
  | .letOp dst (.scalar s) (.unbox s') [src] k =>
    match u.raw src s s' with
    | .ok rawScalar =>
      .letOp dst (.scalar s) .copy [rawScalar] (unboxCode (u.erase dst) k)
    | .error _ =>
      .letOp dst (.scalar s) (.unbox s') [src] (unboxCode (u.erase dst) k)
  | .letOp dst .obj (.projObj idx) [src] k =>
    match u.objField? src idx dst k with
    | some fieldVar =>
      .letOp dst .obj .copy [fieldVar] (unboxCode (u.erase dst).copied k)
    | none =>
      .letOp dst .obj (.projObj idx) [src] (unboxCode (u.erase dst) k)
  | .letOp dst (.scalar s) (.projScalar byteOff s') [src] k =>
    match u.field src byteOff s s' with
    | .ok fieldVar =>
      .letOp dst (.scalar s) .copy [fieldVar] (unboxCode (u.erase dst).copied k)
    | .error _ =>
      .letOp dst (.scalar s) (.projScalar byteOff s') [src] (unboxCode (u.erase dst) k)
  | .letOp dst ty op args k =>
    .letOp dst ty op args (unboxCode (u.erase dst) k)
  | .alloc dst tag objs scalars k =>
    let k' := unboxCode (u.bindTuple dst tag objs scalars) k
    match (dropTuple? dst objs u.fuel k').1 with
    | some kElim => kElim
    | none => .alloc dst tag objs scalars k'
  | .reuse dst slot tag objs scalars k =>
    let uCleared := (u.erase slot).clearTuples
    .reuse dst slot tag objs scalars (unboxCode (uCleared.bindTuple dst tag objs scalars) k)
  | .rcInc src n k =>
    (incStep src n (unboxCode u k)).1
  | .rcDec src n k =>
    if n == 0 then unboxCode u k
    else .rcDec src n (unboxCode u.drop k)
  | .call dst ty fn args k =>
    let u' := (args.foldl UnboxEnv.erase (u.erase dst)).clearTuples
    .call dst ty fn args (unboxCode u' k)
  | .cases scrut alts default? =>
    .cases scrut (unboxAltList u alts) (unboxOpt u default?)
  | .jp id params body k =>
    let uBody := (params.foldl (fun acc p => acc.erase p.id) u).clearTuples
    .jp id params (unboxCode uBody body) (unboxCode u k)
  | .jmp id args =>
    .jmp id args
  | .guard cond fast ref =>
    .guard cond (unboxCode u fast) (unboxCode u ref)
  | .ret src => .ret src
  | .unreachable => .unreachable

end

mutual
/-- The number of steps and operands of `k`, and the number of its allocations. -/
def tally (a : Nat × Nat) : Code → Nat × Nat
  | .letLit _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => tally (a.1 + 1, a.2) k
  | .letOp _ _ _ args k | .call _ _ _ args k => tally (a.1 + 1 + args.length, a.2) k
  | .alloc _ _ os ss k => tally (a.1 + 1 + os.length + ss.length, a.2 + 1) k
  | .reuse _ _ _ os ss k => tally (a.1 + 1 + os.length + ss.length, a.2) k
  | .cases _ as df => tallyOpt (tallyAlts (a.1 + 1, a.2) as) df
  | .jp _ ps b k => tally (tally (a.1 + 1 + ps.length, a.2) b) k
  | .guard _ f r => tally (tally (a.1 + 1, a.2) f) r
  | .jmp _ args => (a.1 + 1 + args.length, a.2)
  | .ret _ | .unreachable => (a.1 + 1, a.2)
def tallyAlts (a : Nat × Nat) : List (Alt Code) → Nat × Nat
  | [] => a
  | .litAlt _ b :: as => tallyAlts (tally (a.1 + 1, a.2) b) as
  | .ctorAlt _ os ss b :: as => tallyAlts (tally (a.1 + 1 + os.length + ss.length, a.2) b) as
def tallyOpt (a : Nat × Nat) : Option Code → Nat × Nat
  | none => a
  | some b => tally a b
end

/-- The searches for drops share a budget of 32 steps for each step of the code, in equal parts
for the allocations. So they are linear together, however far each one looks. With up to 32
allocations each search has at least as many steps as the code. -/
def dropFuel (k : Code) : Nat :=
  let (size, allocs) := tally (0, 0) k
  32 * size / allocs + 256

def runDecl (d : Decl) : Decl :=
  { d with body := unboxCode { fuel := dropFuel d.body } d.body }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.UnboxScalarTuple
