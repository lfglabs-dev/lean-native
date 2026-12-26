import Entry.FilterProof
import Entry.Name
import Entry.Sum

/-! Every byte of the entries, with each of the 255 other values: how many does `check` accept?
`lake exe tamper`. The theorem `check_unique` says it for every change of any number of bytes. -/

open Entry

def sweep (p : Plan) (values : Nat := 255) : IO Nat := do
  let some b := compile p | throw (.userError s!"{p.name} does not compile")
  let row (i : Nat) : List (Nat × Nat) :=
    (List.range values).filterMap fun d =>
      let v := b.bytes.getD i 0 ^^^ BitVec.ofNat 8 (d + 1)
      if check p b.base b.fast (b.bytes.set i v) then some (i, v.toNat) else none
  let rows := (List.range b.bytes.length).map fun i => Task.spawn fun _ => row i
  let bad := rows.flatMap Task.get
  IO.println s!"{p.name}: {b.bytes.length} bytes, {values * b.bytes.length} changes, {bad.length} accepted {bad.take 8}"
  return bad.length

/-- `tamper [VALUES [PLAN...]]`: without a plan, those by hand and some of the general translation. -/
def main (args : List String) : IO UInt32 := do
  let values := (args.head?.bind (·.toNat?)).getD 255
  let named (names : List String) := names.mapM fun name =>
    match planOf? name with
    | some p => pure p
    | none => throw (.userError s!"no plan {name}")
  let plans ← match args.drop 1 with
    | [] => do pure ([sumPlan, filterPlan] ++ (← named ["emit_u32_ATLv100_xv5_", "emit_u32_ATErv3_0_v", "emit_u32_Tamv3_1_", "total_u32_u64_0_v", "join_xor_u32_u32_0_v", "join_max_u8_u32_7_v"]))
    | names => named names
  let mut n := 0
  for p in plans do n := n + (← sweep p values)
  return if n = 0 then 0 else 1
