import ArmLower.Compress
import ArmLower.Own
import LeanNative.Roadmap.Loop.CompactPacked

/-! Loops with vectors of 128 bits, each compiled without copies of the body (`_1`) and as `compile` and `compileOn`
do it (`_n`), as an assembly file for `loops.c`. `lake env lean --run test/Loops.lean FILE` -/

open ArmLower ArmLower.Programs LeanNative.Loop LeanNative.Loop.Compact

/-- End of the whole vectors in variable 5, end of the words in variable 6. -/
def ends : List Stmt :=
  [set 5 (.bin .and_ (v64 0) (c64 (2 ^ 64 - 16))), set 6 (.bin .and_ (v64 0) (c64 (2 ^ 64 - 4)))]

/-- The sum of an array of u32 words: each round needs the sum of the round before. -/
def sumVec : K where
  name := "sum_u32"
  params := [.bytes]
  body := block (ends ++ [
    .vset 4 .i32 0 (.splat (.lit 0#32)),
    .for_ 2 (c64 0) (v64 5) (c64 16)
      (.seq (.vload 4 .i32 1 (.inp 0) (v64 2)) (.vset 4 .i32 0 (.bin .add (.var 0) (.var 1))))] ++
    (List.range 4).map (fun i => .lane 4 .i32 (10 + i) (.var 0) i) ++ [
    .set .i32 3 (.bin .add (.bin .add (.var 10) (.var 11)) (.bin .add (.var 12) (.var 13))),
    .for_ 2 (v64 5) (v64 6) (c64 4)
      (.seq (.load .i32 4 (.inp 0) (v64 2)) (.set .i32 3 (.bin .add (.var 3) (.var 4))))])
  out := .word .i32 (.var 3)

/-- `3 * x + 5` for each u32 word: the rounds do not depend on each other. -/
def mapVec : K where
  name := "map_u32"
  params := [.bytes]
  body := block (ends ++ [
    .vset 4 .i32 1 (.splat (.lit 3#32)), .vset 4 .i32 2 (.splat (.lit 5#32)),
    .for_ 2 (c64 0) (v64 5) (c64 16)
      (.seq (.vload 4 .i32 0 (.inp 0) (v64 2))
        (.vstore 4 .i32 0 (v64 2) (.bin .add (.bin .mul (.var 0) (.var 1)) (.var 2)))),
    .for_ 2 (v64 5) (v64 6) (c64 4)
      (.seq (.load .i32 4 (.inp 0) (v64 2))
        (.store .i32 0 (v64 2) (.bin .add (.bin .mul (.var 4) (.lit 3#32)) (.lit 5#32))))])
  out := .into (v64 6)

def p3 : Pred := .dvd 3 0xaaaaaaab

def programs : List (String × K) :=
  [("sum", sumVec), ("map", mapVec), ("compress32", compress32K), ("compress64", compress64K),
   ("packed", packedArmK "filter" p3), ("boxed", compactArmK "filter" p3)]

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: Loops.lean FILE")
  let mut text := ".text\n"
  for (name, k) in programs do
    let (one, all) := match k.out with
      | .into _ => (compileOnAt k 2, compileOn k)
      | _ => (compileAt k 2, compile k)
    for (tag, code) in [("1", one), ("n", all)] do
      let some code := code | throw (.userError s!"{name} does not compile")
      text := text ++ s!".globl {name}_{tag}\n.type {name}_{tag}, %function\n.p2align 6\n{name}_{tag}:\n"
      for b in code do text := text ++ s!".byte {b.toNat}\n"
      text := text ++ s!".size {name}_{tag}, .-{name}_{tag}\n"
      IO.println s!"{name}_{tag}: {code.length} bytes"
  IO.FS.writeFile file (text ++ ".section .note.GNU-stack,\"\",%progbits\n")
  return 0
