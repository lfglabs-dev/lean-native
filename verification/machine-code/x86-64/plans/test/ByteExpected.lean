import Plans.ByteLoops

/-! `lake env lean --run test/ByteExpected.lean FILE`: what the Lean functions give, for `test/bytes_run.c`. For each function, each of 3 seeds and each
length from 0 to 5000 one word of 4 bytes, the lowest first. The content is that of `content` in the driver. -/

open Entry

def content (seed len : Nat) : ByteArray := Id.run do
  let mut x : UInt64 := UInt64.ofNat (seed * 1000003 + len)
  let mut out := ByteArray.emptyWithCapacity len
  for _ in [0:len] do
    x := x * 6364136223846793005 + 1442695040888963407
    out := out.push (x >>> 56).toUInt8
  return out

def main : List String → IO UInt32
  | [file] => do
    let mut out := ByteArray.empty
    for f in [crc32, crc32c, hashLower, adler] do
      for seed in [0:3] do
        for len in [0:5001] do
          let r := f (content seed len)
          for i in [0:4] do out := out.push (r >>> UInt32.ofNat (8 * i)).toUInt8
    IO.FS.writeBinFile file out
    return 0
  | _ => throw (.userError "ByteExpected.lean FILE")
