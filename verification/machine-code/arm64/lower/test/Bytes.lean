import ArmLower.Instances

/-! Writes the proved bytes of two programs and, from `K.denote`, inputs and results for a C program.
`lake env lean --run test/Bytes.lean DIR` -/

open LeanNative.Loop ArmLower Programs

def rand (seed n : Nat) : ByteArray := Id.run do
  let mut g := mkStdGen seed
  let mut b := ByteArray.empty
  for _ in [0:n] do
    let (x, h) := randNat g 0 255
    g := h; b := b.push x.toUInt8
  return b

def array (name : String) (b : ByteArray) : String :=
  s!"_Alignas(8) static const unsigned char {name}[] = \{{",".intercalate ((b.toList ++ [0]).map toString)}};\n"

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  for (k, code) in [(sumK, sumCode), (compact32K, compact32Code)] do
    unless compile k = some code do throw (.userError s!"{k.name}: other bytes")
    IO.FS.writeBinFile s!"{dir}/{k.name}.bin" ⟨(code.map UInt8.ofBitVec).toArray⟩
  let mut data := ""
  let mut calls := ""
  for (n, i) in [0, 8, 24, 64, 4000].zipIdx do
    let b := rand (n + 1) n
    let .word .i64 r := sumK.denote [.bytes b] | throw (.userError "no word")
    data := data ++ array s!"s{i}" b
    calls := calls ++ s!"  SUM(s{i}, {n / 8}, {r.toNat}ull)\n"
  for (n, i) in [0, 4, 16, 20, 64, 4012].zipIdx do
    for (limit, j) in [0, 2 ^ 31, 2 ^ 32 - 1].zipIdx do
      let b := rand (n + 7) n
      let xs := [.bytes b, .word .i32 (BitVec.ofNat 32 limit)]
      let .buf r := compact32K.denote xs | throw (.userError "no buffer")
      unless compact32K.inBounds xs do throw (.userError "out of bounds")
      data := data ++ array s!"c{i}{j}" b ++ array s!"r{i}{j}" r
      calls := calls ++ s!"  COMPACT(c{i}{j}, {n}, {limit}u, r{i}{j}, {r.size})\n"
  IO.FS.writeFile s!"{dir}/cases.h" (data ++ "#define CASES \\\n" ++ calls.replace "\n" " \\\n" ++ "\n")
