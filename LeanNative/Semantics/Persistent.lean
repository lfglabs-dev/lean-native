import LeanNative.Semantics.HeapAndPrim

/-!
# Marking an object persistent (`LeanNative.Semantics.Persistent`)

`Heap.markPersistent h v` is `lean_mark_persistent` (`object.cpp:600`) on the shared heap. C keeps a work list: an
object with `m_rc = 0` is skipped, any other one gets `m_rc = 0`, and all its children go on the list. Here a cell
gets the mark, with 2 as its unused count, and its fields go on the list.

`Heap.PersClosed`: what a marked cell points to is marked too. It is an invariant of runs, not a part of
`Heap.lookup?`. A heap without marks has it. `Proofs/Persistent` proves that marking keeps it, and that no operation
breaks it on a heap whose marked cells lie below `nextAddr` (`PersBelow`), if the declared functions leave marked cells alone.
Marking need not repair a heap that lacks it: like C, it skips the children of an object that already has the mark.

Neither definition is used by the rules of `OmniEval` or `LCNFEval`: the code `EmitC` writes for a function never calls
`lean_mark_persistent` itself. The initializer of a module does (`emitMarkPersistent`), and the runtime at the first read
of a constant through `lean_obj_once`.
-/

namespace LeanNative.Semantics

open LeanNative.IR LeanNative.IR.LNIR0

/-- A live cell with the mark. -/
def Heap.Marked (h : Heap) (a : Addr) : Prop := ∃ o, h.lookup? a = some o ∧ o.pers = true

/-- Every pointer in a marked live cell names a marked live cell. -/
def Heap.PersClosed (h : Heap) : Prop :=
  ∀ a o, h.lookup? a = some o → o.pers = true → ∀ b, Val.ptr b ∈ o.objs → h.Marked b

/-- `o` after marking. The count is never read again; it is 2 because a marked cell with a smaller one is not live. -/
def HeapObj.mark (o : HeapObj) : HeapObj := { o with rc := 2, pers := true }

/-- The loop of `lean_mark_persistent`; stuck on a dangling pointer. -/
def markPersistentAux : Nat → Heap → List Val → Option Heap
  | _, h, [] => some h
  | 0, _, _ :: _ => none
  | fuel + 1, h, .ptr a :: vs => do
    let o ← h.lookup? a
    if o.pers then markPersistentAux fuel h vs
    else markPersistentAux fuel (h.writeCell a o.mark) (o.objs ++ vs)
  | fuel + 1, h, _ :: vs => markPersistentAux fuel h vs

/-- The fields that marking can still put on the work list. -/
def Heap.unmarkedFields (h : Heap) : Nat :=
  (h.cells.map fun c => if c.2.pers then 0 else c.2.objs.length).sum

/-- `lean_mark_persistent v`. -/
def Heap.markPersistent (h : Heap) (v : Val) : Option Heap := markPersistentAux (h.unmarkedFields + 1) h [v]

end LeanNative.Semantics
