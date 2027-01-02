import Plans.ByteLoops
import Plans.ByteSplitProof

/-! `lake env lean --run test/ByteCodes.lean DIR`: the entries of the functions in `Plans/ByteLoops.lean`, each as a file of bytes. -/

open Entry X86Lower

/-! What the search found, as Lean text. -/

def width (w : LeanNative.Backend.TargetIR.IntWidth) : String := s!".i{w.bits}"

def regText : LeanNative.Loop.Mach.VR → String
  | .var l w i => s!".var {l} {width w} {i}" | .ctl l k => s!".ctl {l} {k}" | .tmp n => s!".tmp {n}"
  | .inp j => s!".inp {j}" | .out => ".out" | .arg p => s!".arg {p}" | .res => ".res"
  | .vec l w i => s!".vec {l} {width w} {i}" | .vtmp n => s!".vtmp {n}"

def list {α} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"

def lives (L : LeanNative.Loop.Mach.Live LeanNative.Loop.Mach.VR) : String := list (fun (r : Bool × LeanNative.Loop.Mach.VR) => s!"({r.1}, {regText r.2})") L

def hint : LeanNative.Loop.Mach.Hint LeanNative.Loop.Mach.VR → String
  | .leaf => ".leaf" | .two a b => s!"(.two {hint a} {hint b})" | .loop h a b => s!"(.loop {lives h} {hint a} {hint b})"

def found (f : Found) : String :=
  let len := match f.len with | none => "none" | some .v128 => "some .v128" | some .v256 => "some .v256" | some .v512 => "some .v512"
  s!"⟨{len}, {lives f.zero},\n  {list (fun (p : LeanNative.Loop.Mach.VR × Nat) => s!"({regText p.1}, {p.2})") f.place},\n  {hint f.heads}, {f.keep}⟩"

def write {w} (dir name : String) (F : BFold w) (fast : Option LeanNative.Loop.K) : IO Unit := do
  let some b := compile (bytePlan name F fast) | throw (.userError s!"{name}: no entry")
  IO.FS.writeBinFile s!"{dir}/{name}.bin" ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩
  IO.FS.writeFile s!"{dir}/{name}.base" (found b.base)
  IO.FS.writeFile s!"{dir}/{name}.fast" (found b.fast)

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
