import Std
open Std
def main : IO Unit := do
  let m : HashMap String Nat := ({} : HashMap String Nat).insert "a" 1 |>.insert "b" 2
  let t : TreeMap Nat String := ({} : TreeMap Nat String).insert 2 "x" |>.insert 1 "y"
  IO.println s!"{m["a"]?} {t.toList} {m.size}"
  let task := Task.spawn fun _ => m.fold (fun s _ v => s + v) 0
  IO.println s!"{task.get} {(3.5 : Float).floor} {"abc".toUpper} {(7 : BitVec 8) + 1}"
