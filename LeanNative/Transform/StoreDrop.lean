import LeanNative.IR.LNIR0

/-!
# Store the last field and drop (`LeanNative.Transform.StoreDrop`)

`ExpandDel` turns `del t` into stores of `box(0)` and `dec t`. The runtime's `dec` of the last reference is a call that
walks over the fields before it frees the cell, although nothing is left in them. Two instructions become one call:

    ctor_set t i z; dec t    ==>    ctor_set_dec t i z        for z = box(0)

`lean_native_rt_ctor_set_dec` does what the two do, for every cell. Its number `i` lets it see at once that all fields
are blank, and then it frees the cell without the walk. A wrong `i` costs time and changes nothing.
The proof is `Proofs/Passes/StoreDropProofs.lean`.
-/

namespace LeanNative.Transform.StoreDrop
open LeanNative.IR LeanNative.IR.LNIR0

def store : String := "lean_native_rt_ctor_set"
def storeDrop : String := "lean_native_rt_ctor_set_dec"

/-- The code after `dec t`, if the call before it is a store of one of `zs` into `t`. -/
def dropped? (zs : List VarId) (d : VarId) (f : String) (args : List VarId) : Code → Option Code
  | .rcDec t 1 k =>
    match args with
    | [t', _, z] => if f == store && t' == t && d != t && zs.contains z then some k else none
    | _ => none
  | _ => none

mutual
/-- `zs` are variables that hold `box(0)`. -/
def code (zs : List VarId) : Code → Code
  | .letLit d t l k => .letLit d t l (code (match l with | .imm 0 => d :: zs | _ => zs) k)
  | .letOp d t op args k => .letOp d t op args (code zs k)
  | .alloc d t os ss k => .alloc d t os ss (code zs k)
  | .reuse d s t os ss k => .reuse d s t os ss (code zs k)
  | .rcInc x n k => .rcInc x n (code zs k)
  | .rcDec x n k => .rcDec x n (code zs k)
  | .call d t f args k =>
    match code zs k with
    | k' => match dropped? zs d f args k' with
      | some r => .call d t storeDrop args r
      | none => .call d t f args k'
  | .cases x as df => .cases x (codeAlts zs as) (codeOpt zs df)
  | .jp j ps b k => .jp j ps (code zs b) (code zs k)
  | .jmp j args => .jmp j args
  | .guard c f r => .guard c (code zs f) (code zs r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def codeAlts (zs : List VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (code zs b) :: codeAlts zs as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (code zs b) :: codeAlts zs as
def codeOpt (zs : List VarId) : Option Code → Option Code
  | none => none
  | some b => some (code zs b)
end

def runDecl (d : Decl) : Decl := { d with body := code [] d.body }

/-- No store into an object field, or a function of the module has the name of one of the two runtime functions. -/
def idle (m : Module) : Bool :=
  m.decls.all (fun d => !d.body.callees.contains store) || m.decls.any fun d => d.name == store || d.name == storeDrop

def runModule (m : Module) : Module := if idle m then m else { m with decls := m.decls.map runDecl }

theorem runModule_idle {m : Module} (h : idle m = true) : runModule m = m := ite_eq_left h

end LeanNative.Transform.StoreDrop
