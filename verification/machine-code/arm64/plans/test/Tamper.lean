import Plans.EmitUser
import Plans.GatherUser
import Plans.Name
import ArmLower.Forms

/-! `tamper PLAN...`: the instructions of these plans, with the additions in front, are of forms in the list of `ArmLower/Forms.lean`, which
`difftest/emitted.py` compares with a processor. Then every byte with each of the 255 other values: how many does `checkMoved` accept?
The theorem `checkMoved_unique` says it for every change of any number of bytes, for the same plan and the same choice of registers. -/

open Entry ArmLower

/-- A sum has one object, a filter and a map have two. -/
def movesOf (p : Plan) : Moves := match p.base.out with
  | .word .. => wordMoves
  | _ => objectMoves

def sweep (p : Plan) : IO Nat := do
  let moves := movesOf p
  let some b := compileMoved moves p | throw (.userError s!"{p.name} does not compile")
  let some ws := words b.bytes | throw (.userError "no words")
  let is := ws.filterMap Arm64.decode
  let new := (is.map form).eraseDups.filter fun f => !forms.contains f
  let row (i : Nat) : List (Nat × Nat) :=
    (List.range 255).filterMap fun d =>
      let v := b.bytes.getD i 0 ^^^ BitVec.ofNat 8 (d + 1)
      if checkMoved moves (Keep.check p b.base b.sve) (b.bytes.set i v) then some (i, v.toNat) else none
  let rows := (List.range b.bytes.length).map fun i => Task.spawn fun _ => row i
  let bad := rows.flatMap Task.get
  IO.println s!"{p.name}: {ws.length} instructions, {(is.map form).eraseDups.length} forms, {new.length} not in the list {repr new}; \
    {255 * b.bytes.length} changes, {bad.length} accepted {bad.take 8}"
  return new.length + (ws.length - is.length) + bad.length

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw (.userError "tamper PLAN...")
  let mut bad := 0
  for n in args do
    let some p := planOf? n | throw (.userError s!"{n}: no plan")
    bad := bad + (← sweep p)
  return if bad = 0 then 0 else 1
