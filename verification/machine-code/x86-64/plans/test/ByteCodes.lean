import Plans.ByteLoops
import Plans.ByteSplitProof

/-! `lake env lean --run test/ByteCodes.lean DIR`: the entries of the functions in `Plans/ByteLoops.lean`, each as a file of bytes. -/

open Entry X86Lower

def write {w} (dir name : String) (F : BFold w) (fast : Option LeanNative.Loop.K) : IO Unit := do
  let some b := compile (bytePlan name F fast) | throw (.userError s!"{name}: no entry")
  IO.FS.writeBinFile s!"{dir}/{name}.bin" ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩

def main : List String → IO UInt32
  | [dir] => do
    write dir "crc32" crcLoop none
    write dir "crc32c" castagnoliLoop none
    write dir "hash" hashLoop none
    write dir "adler" adlerLoop none
    write dir "crc32Lanes" crcLoop (splitK "crc32Lanes" crcLoop)
    write dir "crc32cLanes" castagnoliLoop (splitK "crc32cLanes" castagnoliLoop)
    write dir "hashLanes" hashLoop (splitK "hashLanes" hashLoop)
    return 0
  | _ => throw (.userError "ByteCodes.lean DIR")
