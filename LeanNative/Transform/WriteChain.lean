import LeanNative.Transform.Guarded

/-!
# One sharing check for a chain of array writes (`LeanNative.Transform.WriteChain`)

An array write asks whether the array is shared, and copies it if so. The result of a write is never
shared, so in `b := a.set ..; c := b.set ..` the question about `a` answers the one about `b`. `chain`
replaces the writes that follow such an answer, `guardChain` asks once in front.

No pass runs this: the runtime has no write without the question yet (`sets` names what it would export).
The file is the second instance of `Guarded.replace`, and unlike range facts it speaks about the heap.
-/

namespace LeanNative.Transform.WriteChain
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.Guarded

/-- A write, and the same write for an array that is not shared. -/
def sets : List (String × String) :=
  [("lean_native_rt_array_uset", "lean_native_rt_array_uset_unshared"),
   ("lean_native_rt_byte_array_uset", "lean_native_rt_byte_array_uset_unshared")]

/-- Rewrite the writes to `u`, which is not shared here, and to the results of those writes. Any other
    call or count may share an array, so it ends the chain. -/
def chain (u : VarId) : Code → Code
  | .letLit d ty l k => .letLit d ty l (if d = u then k else chain u k)
  | .letOp d ty o xs k => .letOp d ty o xs (if d = u then k else chain u k)
  | .call d ty f (x :: xs) k => match sets.find? (·.1 == f) with
    | some (_, f') => if x = u then .call d ty f' (x :: xs) (chain d k) else .call d ty f (x :: xs) k
    | none => .call d ty f (x :: xs) k
  | c => c

/-- Writes that `chain u` rewrites. -/
def writes (u : VarId) : Code → Nat
  | .letLit d _ _ k | .letOp d _ _ _ k => if d = u then 0 else writes u k
  | .call d _ f (x :: _) k => if x = u && (sets.find? (·.1 == f)).isSome then 1 + writes d k else 0
  | _ => 0

/-- Ask about `u` in the new variable `g`, if two writes or more depend on the answer. -/
def guardChain (g u : VarId) (c : Code) : Code :=
  if 2 ≤ writes u c then
    replace (fun _ => 3) 3 [.read g (.scalar .i8) "lean_native_rt_is_exclusive_obj" [u]] g (chain u c) c
  else c

end LeanNative.Transform.WriteChain
