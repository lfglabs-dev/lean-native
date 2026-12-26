@[extern "lean_total"] opaque total (a : @& ByteArray) : UInt64
def main : IO Unit := do
  let a : ByteArray := ⟨(Array.range 80).map fun i => if i % 8 == 0 then 3 else 0⟩
  IO.println s!"{total a}"
