import Lean.Compiler.LCNF.Basic

/-!
# Shallow deletion as an ordinary drop (`LeanNative.IR.ExpandDel`)

A step from impure LCNF to impure LCNF, before `LCNFIngest`. `del t` frees the cell of `t` and leaves
its fields alone, because the fields have moved to variables. LNIR has no such instruction: `dec t`
would release the fields a second time. If the fields are overwritten with `box(0)` first, `dec t`
has nothing to release. That is right for an exclusive cell with exactly `n` object fields, and the new
code tests both when it runs:

```
del t; k   ==>   jp j := k;
                 if isShared = 0 && !shared t && ctor_num_objs t = n
                 then (t[0] := box(0); ...; dec t; jmp j) else jmp j
```

If a test fails, the cell stays: a leak, but no wrong free. So the new code is safe for every `n` and every
flag (`Proofs/Ingest/ExpandDelProofs.lean`), and `IngestValidate` compares it with the source without asking
where they come from.

They come from Lean's pass `expandResetReuse`, which makes `del` only inside a join point with the parameters
`(t, isShared)`. On the path of an exclusive cell `t` is that cell; on the other path `t` is `box(0)`
and there is nothing to free. The rewrite asks for exactly this shape. The number of fields comes from
the reads of the cell before the join point. If the shape does not fit, `del` stays, and `LCNFIngest`
refuses the declaration as before.
-/

namespace LeanNative.IR.ExpandDel

open Lean Lean.Compiler.LCNF

/-- A tree, since two branches share it: an insertion into a shared hash table copies all of it. -/
abbrev Map (α : Type) := Std.TreeMap FVarId α (Name.quickCmp ·.name ·.name)

/-- What one path knows. -/
structure Facts where
  /-- One more than the highest object field read, for each cell. -/
  reads  : Map Nat := {}
  /-- Object fields of a cell, from the alternative of a `cases` on it. -/
  sizes  : Map Nat := {}
  /-- For a reset token: the flag that is `0` when it is a cell, and the object fields of the cell. -/
  tokens : Map (FVarId × Nat) := {}

def Facts.read (f : Facts) (x : FVarId) (i : Nat) : Facts :=
  { f with reads := f.reads.insert x (max (f.reads.getD x 0) (i + 1)) }

def isTag (tag : Nat) : Alt .impure → Option (Code .impure)
  | .ctorAlt c k _ => if c.cidx == tag then some k else none
  | _ => none

/-- The jump at the end of straight code, and one more than the highest field of `x` read on the way. -/
def tailJump (x : FVarId) : Nat → Nat → Code .impure → Option (FVarId × Array (Arg .impure) × Nat)
  | 0, _, _ => none
  | fuel + 1, n, code =>
    match code with
    | .let d k =>
      match d.value with
      | .oproj i y _ => tailJump x fuel (if y == x then max n (i + 1) else n) k
      | _ => none
    | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => tailJump x fuel n k
    | .jmp j args => some (j, args, n)
    | _ => none

/-- `k` is the test that `expandResetReuse` puts after its join point `j`. Gives the number of object
    fields of the tested cell. -/
def resetFields? (f : Facts) (j : FVarId) (k : Code .impure) : Option Nat := do
  let .let d (.cases (.mk _ _ flag alts)) := k | none
  let .isShared x _ := d.value | none
  guard (flag == d.fvarId && alts.size == 2)
  let hot ← isTag 0 (← alts[0]?)
  let cold ← isTag 1 (← alts[1]?)
  let (j0, #[.fvar cell, .fvar f0], n) ← tailJump x 256 (f.reads.getD x 0) hot | none
  let (j1, #[.erased, .fvar f1], _) ← tailJump x 256 0 cold | none
  guard (j0 == j && j1 == j && cell == x && f0 == flag && f1 == flag)
  match f.sizes[x]? with
  | some size => if size == n then some n else none
  | none => some n

/-- Store `box(0)` in the object fields `0 … n-1` of `t`. -/
def clearFields (t : FVarId) : Nat → Code .impure → Code .impure
  | 0, k => k
  | n + 1, k => clearFields t n (.oset t n .erased k)

def boolInfo (b : Bool) : CtorInfo :=
  { name := if b then ``Bool.true else ``Bool.false, cidx := b.toNat, size := 0, usize := 0, ssize := 0 }

/-- Stands for `lean_ctor_num_objs` in the new code (`LCNFIngest.calleeInfo?`). No source has a name with a number here. -/
def countName : Name := .num `_ln_ctor_num_objs 0

/-- The join point that deletion `i` adds, and the variables of its tests. -/
def joinId (i : Nat) : FVarId := ⟨.num `_ln_del i⟩
def tmpId (i k : Nat) : FVarId := ⟨.num (.num `_ln_del i) k⟩

/-- `if x = b then hot else jmp j`. -/
def when (x : FVarId) (b : Bool) (ty : Expr) (j : FVarId) (hot : Code .impure) : Code .impure :=
  .cases (.mk ``UInt8 ty x #[.ctorAlt (boolInfo b) hot, .default (.jmp j #[])])

/-- What `del t; k` becomes. The drop stands behind the tests and the stores, so the backend sees that it only
has to free the cell. -/
def expanded (i : Nat) (t flag : FVarId) (n : Nat) (ty : Expr) (k : Code .impure) : Code .impure :=
  let j := joinId i
  let u32 := .const ``UInt32 []
  .jp (.mk j .anonymous #[] ty k) <| when flag false ty j <|
    .let ⟨tmpId i 0, .anonymous, .const ``UInt8 [], .isShared t⟩ <| when (tmpId i 0) false ty j <|
    .let ⟨tmpId i 1, .anonymous, u32, .fap countName #[.fvar t]⟩ <|
    .let ⟨tmpId i 2, .anonymous, u32, .lit (.uint32 (.ofNat n))⟩ <|
    .let ⟨tmpId i 3, .anonymous, .const ``UInt8 [], .fap ``UInt32.decEq #[.fvar (tmpId i 1), .fvar (tmpId i 2)]⟩ <|
    when (tmpId i 3) true ty j <| clearFields t n (.dec t 1 true false none (.jmp j #[]))

/-- One walk over the code. The state numbers the new join points. -/
def expandCode : Nat → Facts → Expr → Code .impure → StateM Nat (Code .impure)
  | 0, _, _, code => return code
  | fuel + 1, f, ty, code =>
    match code with
    | .let d k => do
      let f := match d.value with
        | .oproj i x _ => f.read x i
        | _ => f
      return .let d (← expandCode fuel f ty k)
    | .jp (.mk j name ps jty body) k => do
      let inner := match resetFields? f j k, ps with
        | some n, #[t, flag] => { f with tokens := f.tokens.insert t.fvarId (flag.fvarId, n) }
        | _, _ => f
      let body ← expandCode fuel inner jty body
      return .jp (.mk j name ps jty body) (← expandCode fuel f ty k)
    | .cases (.mk tn rt x alts) => do
      let alts ← alts.mapM fun
        | .ctorAlt c k _ =>
          return .ctorAlt c (← expandCode fuel { f with sizes := f.sizes.insert x c.size } rt k)
        | .default k => return .default (← expandCode fuel f rt k)
      return .cases (.mk tn rt x alts)
    | .del t k _ => do
      let k ← expandCode fuel f ty k
      match f.tokens[t]? with
      | some (flag, n) =>
        let i ← getModify (· + 1)
        return expanded i t flag n ty k
      | none => return .del t k
    | .oset x i y k _ => return .oset x i y (← expandCode fuel f ty k)
    | .uset x i y k _ => return .uset x i y (← expandCode fuel f ty k)
    | .sset x i o y t k _ => return .sset x i o y t (← expandCode fuel f ty k)
    | .setTag x i k _ => return .setTag x i (← expandCode fuel f ty k)
    | .inc x n c p k _ => return .inc x n c p (← expandCode fuel f ty k)
    | .dec x n c p o k _ => return .dec x n c p o (← expandCode fuel f ty k)
    | .jmp .. | .return .. | .unreach .. => return code

def hasDel : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .del .. => true
    | .jp (.mk _ _ _ _ body) k => hasDel fuel body || hasDel fuel k
    | .cases (.mk _ _ _ alts) => alts.any fun
      | .ctorAlt _ k _ => hasDel fuel k
      | .default k => hasDel fuel k
    | .let _ k | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
    | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => hasDel fuel k
    | .jmp .. | .return .. | .unreach .. => false

/-- Does the code call `n`? -/
def callsFn (n : Name) : Nat → Code .impure → Bool
  | 0, _ => true
  | fuel + 1, code =>
    match code with
    | .let d k => (match d.value with | .fap f _ => f == n | _ => false) || callsFn n fuel k
    | .jp (.mk _ _ _ _ body) k => callsFn n fuel body || callsFn n fuel k
    | .cases (.mk _ _ _ alts) => alts.any fun
      | .ctorAlt _ k _ => callsFn n fuel k
      | .default k => callsFn n fuel k
    | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .del _ k _
    | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => callsFn n fuel k
    | .jmp .. | .return .. | .unreach .. => false

/-- Expand the shallow deletions of a declaration. One without any is returned as it is. So is the
entry: the driver always leaves `main` to stock C (`closeNativeCone`), and its adapter `main._boxed` can
only call it there while `main` is not ingested.

A function that calls itself keeps its deletions too, so it stays with stock C. There `del` is one call that frees the
cell; the drop here goes through the general release, and a loop pays the difference in every step. `loops` lifts this
in tests; it is a matter of speed only. -/
def expandDecl (d : Decl .impure) (fuel : Nat := 16384) (loops : Bool := false) : Decl .impure :=
  match d.value with
  | .code c =>
    if d.name != `main && hasDel fuel c && (loops || !callsFn d.name fuel c) then
      { d with value := .code ((expandCode fuel {} d.type c).run' 0) } else d
  | .extern _ => d

end LeanNative.IR.ExpandDel
