import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.VectorScalarize`: which fixed-size `Vector α K` (`1 ≤ K ≤ 16`) round pipelines scalarize into SSA registers, and which must stay -/

namespace LeanNative.Tests.VectorScalarize
open Lean LeanNative.Driver SourceRewrite

/-- Fixed-size `Vector` pipelines (`K = 4`, `K = 8`, `K = 16` ChaCha20 10-double-round block, and scalar projection elimination). -/
def forms : String := "
def rotl32 (x r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))

def qround4 (s : Vector UInt32 4) : Vector UInt32 4 :=
  let s := s.set 0 (s[0] + s[1])
  let s := s.set 3 (rotl32 (s[3] ^^^ s[0]) 16)
  let s := s.set 2 (s[2] + s[3])
  s.set 1 (rotl32 (s[1] ^^^ s[2]) 12)

@[noinline] def y1 (a b c d : UInt32) : Vector UInt32 4 :=
  let s0 : Vector UInt32 4 := #v[a, b, c, d]
  let r := Nat.fold 4 (fun _ _ s => qround4 s) s0
  r.zipWith (· + ·) s0

-- Scalar-returning function whose local `Vector UInt64 4` state is completely eliminated:
@[noinline] def y2 (x y : UInt64) : UInt64 :=
  let v : Vector UInt64 4 := #v[x, y, x ^^^ y, x + 7]
  let v := v.set 2 (v[0] + v[2])
  let v := v.set 1 (v[1] ^^^ v[3])
  v[1] + v[2]

-- Full RFC 8439 ChaCha20 `Vector UInt32 16` 10-double-round (20-round, 160-set + 16-zipWith) block!
abbrev State16 := Vector UInt32 16
def quarter16 (s : State16) (a b c d : Fin 16) : State16 :=
  let s := s.set a (s[a] + s[b])
  let s := s.set d (rotl32 (s[d] ^^^ s[a]) 16)
  let s := s.set c (s[c] + s[d])
  let s := s.set b (rotl32 (s[b] ^^^ s[c]) 12)
  let s := s.set a (s[a] + s[b])
  let s := s.set d (rotl32 (s[d] ^^^ s[a]) 8)
  let s := s.set c (s[c] + s[d])
  s.set b (rotl32 (s[b] ^^^ s[c]) 7)

def doubleRound16 (s : State16) : State16 :=
  let s := quarter16 s 0 4 8 12
  let s := quarter16 s 1 5 9 13
  let s := quarter16 s 2 6 10 14
  let s := quarter16 s 3 7 11 15
  let s := quarter16 s 0 5 10 15
  let s := quarter16 s 1 6 11 12
  let s := quarter16 s 2 7 8 13
  quarter16 s 3 4 9 14

def init16 (k : Vector UInt32 8) (n : Vector UInt32 3) (ctr : UInt32) : State16 :=
  #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, k[0], k[1], k[2], k[3],
     k[4], k[5], k[6], k[7], ctr, n[0], n[1], n[2]]

@[noinline] def y3 (k : Vector UInt32 8) (n : Vector UInt32 3) (ctr : UInt32) : State16 :=
  let s := init16 k n ctr
  let r := Nat.fold 10 (fun _ _ s => doubleRound16 s) s
  r.zipWith (· + ·) s

-- Non-atomic vector element `(a * b).toUInt64` read inside a dynamic `Nat.fold m` must stay bound once outside `m.fold` via `slet` (Opus #3):
@[noinline] def y4 (m : Nat) (a b : Nat) : UInt64 :=
  let v : Vector UInt64 2 := #v[(a * b).toUInt64, 7]
  m.fold (fun _ _ (acc : UInt64) => acc * (3 : UInt64) + v[0]) (0 : UInt64)

-- Sequential `m.fold` passed to a loop-containing helper must NEVER be unfolded/sunk into quadratic nested loops (Astra P1):
def manyHelper (m x : Nat) : Nat :=
  m.fold (fun _ _ (a : Nat) => a + x) 0

@[noinline] def y5 (m : Nat) (x : UInt32) : Nat :=
  let v : Vector UInt32 2 := #v[x, x]
  manyHelper m (m.fold (fun i _ (a : Nat) => a + i) v[0].toNat)

-- Computed `Vector.zipWith` elements `(a * b).toUInt64` read inside a dynamic `m.fold` must also be bound once outside `m.fold` via `slet` (Astra P1 / Opus R2 blocker):
@[noinline] def y6 (m a b : Nat) (x y : UInt64) : UInt64 :=
  let u : Vector UInt64 2 := #v[x, y]
  let v : Vector UInt64 2 := u.zipWith (fun p q => p + q + (a * b).toUInt64) #v[y, x]
  m.fold (fun _ _ (acc : UInt64) => acc * (3 : UInt64) + v[0] + v[1]) (0 : UInt64)
"

/-- Lookalikes that cannot or must not be scalarized (`K > 16`, dynamic round count `m`, dynamic `set` index, or side effects). -/
def lookalikes : String := "
-- Vector width `K = 17 > 16` (silently skipped):
@[noinline] def n1 (x : UInt32) : Vector UInt32 17 :=
  let v : Vector UInt32 17 := #v[x, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  v.set 0 (v[0] + v[16])

-- Dynamic round count `m` (`Nat.fold m` is not statically unrollable):
@[noinline] def n2 (m : Nat) (a b c d : UInt32) : Vector UInt32 4 :=
  let s0 : Vector UInt32 4 := #v[a, b, c, d]
  Nat.fold m (fun _ _ s => qround4 s) s0

-- Dynamic `Vector.set` index `idx : Fin 4`:
@[noinline] def n3 (idx : Fin 4) (a b c d : UInt32) : Vector UInt32 4 :=
  let s0 : Vector UInt32 4 := #v[a, b, c, d]
  s0.set idx (a + b)

-- Side effect (`dbgTrace`) inside scalar update:
@[noinline] def n4 (a b c d : UInt32) : Vector UInt32 4 :=
  let s0 : Vector UInt32 4 := #v[a, b, c, d]
  s0.set 0 (dbgTrace \"vec\" fun _ => s0[0] + s0[1])

-- Curried `zipWith` closure precomputing an unused non-atomic argument before `zipWith`:
@[noinline] def n5 (k : Nat) (a b c d : UInt32) : Vector UInt32 4 :=
  let s0 : Vector UInt32 4 := #v[a, b, c, d]
  s0.zipWith ((fun (_ : Nat) (x y : UInt32) => x + y) (k.fold (fun _ _ r => r + 1) 0)) s0

-- Scalar-returning partial `Vector` update blocked by `@[noinline]` helper must be refused (never claiming `Vector-2-elim` while retaining `Vector.set`, Opus R2 #3):
@[noinline] def opaqueStep (x : UInt64) : UInt64 := x + 9
@[noinline] def n6 (x y : UInt64) : UInt64 :=
  let u : Vector UInt64 2 := #v[x, y]
  let w : Vector UInt64 2 := u.set 0 (opaqueStep u[1])
  w[0] + w[1]
"

/-- RFC 8439 Section 2.1.1 test vector check + positive/negative evaluation! -/
def runs : String := "
#eval show IO Unit from do
  IO.println s!\"y1: {(y1 0x11111111 0x01020304 0x9b8d6f43 0x01234567).toArray}\"
  IO.println s!\"y2: {y2 19 42}\"
  let k : Vector UInt32 8 := #v[0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
                                0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c]
  let n : Vector UInt32 3 := #v[0x09000000, 0x4a000000, 0x00000000]
  let blk := y3 k n 1
  unless blk[0] == 0xe4e7f110 && blk[1] == 0x15593bd1 && blk[15] == 0x4e3c50a2 do
    throw (IO.userError s!\"RFC 8439 vector mismatch: {blk.toArray}\")
  IO.println s!\"y3: {blk.toArray}\"
  IO.println s!\"y4: {y4 100 1234567 7654321} y5: {y5 50 9} y6: {y6 100 1234567 7654321 11 29}\"
  IO.println s!\"n1: {(n1 5).toArray} n2: {(n2 3 1 2 3 4).toArray} n3: {(n3 ⟨2, by omega⟩ 10 20 30 40).toArray} n5: {(n5 3 1 2 3 4).toArray} n6: {n6 5 8}\"
  IO.println s!\"n4: {(n4 1 2 3 4).toArray}\"
"

def reasons : List (String × String) := [
  ("n2", "could not be statically scalarized"),
  ("n3", "could not be statically scalarized"),
  ("n4", "dbgTrace"),
  ("n6", "completely eliminated")]

run_cmd Elab.Command.liftCoreM do
  let fullSrc := forms ++ lookalikes ++ runs
  let (entries, topCalls, new) ← build fullSrc [SourceRewrite.fusedName `y4, SourceRewrite.fusedName `y6]
  let (_, _, old) ← build fullSrc (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 6 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "vector-scalarize" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do
      throwError "{f}: not refused because of '{why}' in {entries}"
  -- Verify compiled impure LCNF call placement for `y4._fused.1` (`#v[...]` literal) and `y6._fused.1` (`Vector.zipWith`):
  -- `Nat.mul` must appear in the top-level `slet` setup of `y4._fused.1` and `y6._fused.1`, each function must directly
  -- call at least one specialized `foldTR.loop` declaration (even when Lean shares specializations), and NO such loop
  -- (nor its `_redArg` worker) may call `Nat.mul`!
  for calls in topCalls do
    unless calls.contains ``Nat.mul do throwError "expected Nat.mul in top-level slet setup, got {calls}"
    unless calls.any (fun g => contains (toString g) "foldTR.loop") do
      throwError "expected direct foldTR.loop callee in {calls}"
  let perFnLoops : List (List Name) := topCalls.map fun calls =>
    calls.filter fun g => contains (toString g) "foldTR.loop"
  let directLoops : List Name := perFnLoops.flatten
  let (missingLoops, badLoops) ← IO.FS.withTempDir fun dir => do
    let file := dir / "P.lean"
    IO.FS.writeFile file fullSrc
    let out ← IO.mkRef []
    let (_, res) ← IO.FS.withIsolatedStreams <|
      BuildExe.withElaboratedFile file.toString `Main (rewrites := some out)
        (wanted := fun s => (SourceRewrite.mentions s "dbgTrace" || ·) <$> SourceRewrite.wanted s) do
        let impMap := Compiler.LCNF.impureExt.getState (← getEnv)
        let missing := directLoops.filter fun dl =>
          !(impMap.contains dl || impMap.contains (dl ++ `_redArg))
        let mut bad : List Name := []
        for (declNm, decl) in impMap.toList do
          let s := toString declNm
          let isTargetLoop :=
            ((contains s "y4._fused" || contains s "y6._fused") && contains s "foldTR.loop") ||
            directLoops.any (fun dl => dl == declNm || dl ++ `_redArg == declNm)
          if isTargetLoop then
            if let .code c := decl.value then
              let (_, used) ← (c.forM fun
                | .let l _ => match l.value with
                  | .fap g _ _ | .pap g _ _ => modify (g :: ·)
                  | _ => pure ()
                | _ => pure () : StateT (List Name) CoreM Unit).run []
              if used.contains ``Nat.mul then bad := declNm :: bad
        return (missing, bad)
    return res
  unless missingLoops.isEmpty do
    throwError "failed to locate direct foldTR.loop bodies in impMap: {missingLoops}"
  unless badLoops.isEmpty do
    throwError "Nat.mul was sunk into dynamic fold loop(s): {badLoops}"

/-- Two-sided regression witness (wrong index update mutant): updating index `1` instead of `2` in `Vector.set` disagrees with `(Vector.mk ...).set 2 v`. -/
def goodSet4 (x : UInt32) : Vector UInt32 4 :=
  (#v[1, 2, 3, 4] : Vector UInt32 4).set 2 x

def buggySet4Mutant (x : UInt32) : Vector UInt32 4 :=
  VectorLaws.slet x (fun y => #v[1, y, 3, 4])

#guard goodSet4 99 != buggySet4Mutant 99
#guard goodSet4 99 == VectorLaws.slet 99 (fun y => #v[1, 2, y, 4])

end LeanNative.Tests.VectorScalarize
