import Plans.Name

/-! The machine code of the measured plans. In `verification/machine-code/arm64/plans`, after `lake build`:
`lake env lean --run Dump.lean DIR`. On `mc-arm64-plans` write `compile` for `Keep.compile`. -/
open Entry
def a := "namv3_1_4294967295_"
def plans : List (String × String) := [("compaction", "emit_u32_ATErv3_0_v"), ("pipeline", s!"total_u32_u64_0_iNn{a}5_0_x{a}h{a}7_0_"),
  ("max", "join_max_u32_u32_0_v"), ("sum", "total_u32_u64_0_v"), ("xor", "join_xor_u32_u32_0_v"), ("map", "emit_u32_Tav1_"), ("bytes", "total_u8_u32_0_v"),
  ("squares", "total_u32_u64_0_mvv"), ("tenths", "total_u32_u64_0_dv10_"), ("thirds", "total_u32_u64_0_iErv3_0_v0_"), ("odd", "emit_u32_Env1_1_v")]
def main (args : List String) : IO Unit := do
  for (n, t) in plans do
    let some p := planOf? t | IO.println s!"{n}: no plan {t}"
    let some b := Keep.compile p | IO.println s!"{n}: no code"
    IO.FS.writeBinFile s!"{args.head!}/{n}.bin" ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩
    IO.println s!"{n} {b.bytes.length} {(repr p.name).pretty}"
