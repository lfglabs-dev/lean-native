import ArmLower.Packed

/-! The bytes of the compiled filters for `x % 3 == 0`, as an assembly file for `filters.c`.
`lake env lean --run test/Filters.lean FILE` -/

open ArmLower LeanNative.Loop LeanNative.Loop.Compact

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: Filters.lean FILE")
  let p : Pred := .dvd 3 0xaaaaaaab
  let mut text := ".text\n"
  for (name, k) in [("boxed_sve", compactArmK "filter" p), ("boxed_base", compactWordK "filter" p),
      ("packed_sve", packedArmK "filter" p), ("packed_base", packedWordK "filter" p)] do
    let some code := compileOn k | throw (.userError s!"{name} does not compile")
    text := text ++ s!".globl {name}\n.type {name}, %function\n.p2align 6\n{name}:\n"
    for b in code do text := text ++ s!".byte {b.toNat}\n"
    text := text ++ s!".size {name}, .-{name}\n"
    IO.println s!"{name}: {code.length} bytes"
  IO.FS.writeFile file (text ++ ".section .note.GNU-stack,\"\",%progbits\n")
  return 0
