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

-- Literal-reconstruction round fold (`#v[s[0] + 1]` without `Vector.set`) charges scalar-binding credits (`ops=3`, Astra R2):
@[noinline] def y7 (a : UInt32) : Vector UInt32 1 :=
  Nat.fold 3 (fun _ _ (s : Vector UInt32 1) => #v[s[0] + 1]) #v[a]
"

/-- Lookalikes that cannot or must not be scalarized (`K > 16`, dynamic round count `m`, dynamic `set` index, curried closures, partial elimination, or side effects). -/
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

-- Curried `Nat.fold` step closure precomputing an unused `O(k)` loop must be refused (never dropped, Carbon 4 R1 P1):
@[noinline] def n7 (k : Nat) (a b c d : UInt32) : Vector UInt32 4 :=
  let s0 : Vector UInt32 4 := #v[a + k.toUInt32, b, c, d]
  Nat.fold 4 ((fun (_ : Nat) (_i : Nat) (_hi : _i < 4) (s : Vector UInt32 4) => qround4 s)
    (k.fold (fun _ _ r => r + 1) 0)) s0

-- Curried `Nat.fold` step closure precomputing a scalar expression once before `Nat.fold 20` must be refused (never sunk/duplicated 80x, Carbon 4 R1 P1):
@[noinline] def n8 (x y z q : UInt32) (a b c d : UInt32) : Vector UInt32 4 :=
  let s0 : Vector UInt32 4 := #v[a, b, c, d]
  Nat.fold 20 ((fun (w : UInt32) (_i : Nat) (_hi : _i < 20) (s : Vector UInt32 4) =>
    s.set 0 (s[0] + w + w + w + w)) (x * y + z / (q ||| 1))) s0

-- Scalar-returning function with residual `Nat.fold` over `Vector` must be refused (never claiming `Vector-2-elim` on partial elimination, MiniMax R1 #3):
@[noinline] def opaqueVecStep (s : Vector UInt64 2) : Vector UInt64 2 := s.set 0 (s[1] + 9)
@[noinline] def n9 (v : Vector UInt64 2) (x : UInt64) : UInt64 :=
  let a : Vector UInt64 2 := #v[x, x + 1]
  let w : Vector UInt64 2 := Nat.fold 3 (fun _ _ s => opaqueVecStep s) v
  a[0] + w[0]

-- Side effect (`dbgTrace`) in an UNSELECTED lane of a projected canonical vector must never be dropped by `normScalar` Case 1 fast path (Astra R1 §2):
@[noinline] def n10 (a b : UInt64) : UInt64 :=
  let u : Vector UInt64 2 := #v[dbgTrace \"unselected\" fun _ => a, b]
  let v : Vector UInt64 2 := (#v[b, b] : Vector UInt64 2).set 0 u[1]
  v[0]

-- Type-alias (`abbrev`) residual `Nat.fold` over `Vector` must also be refused (Astra R2-01 / Carbon R2 #1 / Opus R2 #1 / MiniMax R2 #1):
abbrev PairState2 := Vector UInt64 2
@[noinline] def opaqueAliasStep (s : PairState2) : PairState2 := s.set 0 (s[1] + 9)
@[noinline] def n11 (v : PairState2) (x : UInt64) : UInt64 :=
  let a : PairState2 := #v[x, x + 1]
  let w : PairState2 := Nat.fold 3 (fun _ _ (s : PairState2) => opaqueAliasStep s) v
  a[0] + w[0]

-- Non-`let` residual `Vector`-returning call `(opaqueAliasStep v)[0]` must be refused (Carbon R2 #1):
@[noinline] def n12 (v : PairState2) (x : UInt64) : UInt64 :=
  let a : Vector UInt64 2 := (#v[x, x + 1] : Vector UInt64 2).set 0 (x + 2)
  a[0] + (opaqueAliasStep v)[0]

-- Unlisted residual `Vector` operation `(v.swapIfInBounds 0 1)[0]` must be refused (Carbon R2 #1):
@[noinline] def n13 (v : Vector UInt64 2) (x : UInt64) : UInt64 :=
  let a : Vector UInt64 2 := (#v[x, x + 1] : Vector UInt64 2).set 0 (x + 2)
  a[0] + (v.swapIfInBounds 0 1)[0]
"

/-- RFC 8439 Section 2.3.2 ChaCha20 block test vector check + positive/negative evaluation! -/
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
  IO.println s!\"y4: {y4 100 1234567 7654321} y5: {y5 50 9} y6: {y6 100 1234567 7654321 11 29} y7: {(y7 10).toArray}\"
  IO.println s!\"n1: {(n1 5).toArray} n2: {(n2 3 1 2 3 4).toArray} n3: {(n3 ⟨2, by omega⟩ 10 20 30 40).toArray} n5: {(n5 3 1 2 3 4).toArray} n6: {n6 5 8}\"
  IO.println s!\"n7: {(n7 3 1 2 3 4).toArray} n8: {(n8 2 3 4 5 1 2 3 4).toArray} n9: {n9 #v[1, 2] 7}\"
  IO.println s!\"n11: {n11 #v[1, 2] 7} n12: {n12 #v[1, 2] 7} n13: {n13 #v[1, 2] 7}\"
  IO.println s!\"n4: {(n4 1 2 3 4).toArray} n10: {n10 5 9}\"
"

def reasons : List (String × String) := [
  ("n2", "could not be statically scalarized"),
  ("n3", "could not be statically scalarized"),
  ("n4", "dbgTrace"),
  ("n6", "completely eliminated"),
  ("n7", "could not be statically scalarized"),
  ("n8", "could not be statically scalarized"),
  ("n9", "completely eliminated"),
  ("n10", "dbgTrace"),
  ("n11", "completely eliminated"),
  ("n12", "completely eliminated"),
  ("n13", "completely eliminated")]

run_cmd Elab.Command.liftCoreM do
  let fullSrc := forms ++ lookalikes ++ runs
  let (entries, topCalls, new) ← build fullSrc [SourceRewrite.fusedName `y4, SourceRewrite.fusedName `y6]
  let (_, _, old) ← build fullSrc (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 7 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "vector-scalarize" do throwError "{e}"
  let some y7Entry := entries.find? (text · "function" == "y7") | throwError "y7 missing"
  unless contains (toString y7Entry) "ops=3" do throwError "expected ops=3 on y7, got {y7Entry}"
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

-- Exact inclusive budget boundary check (`budget = 1` accepts a 1-update pipeline onto a 0-cost terminal literal with `remaining = 0`, Astra R1 R3):
run_cmd Elab.Command.liftTermElabM do
  unless (← getEnv).contains (Carried.here ``VectorLaws.slet) do Carried.add VectorScalarize.laws
  let u32 := mkConst ``UInt32
  let vecTy := mkApp2 (.const ``Vector [0]) u32 (mkNatLit 1)
  Meta.withLocalDeclD `a u32 fun a => do
    let v0 := VectorScalarize.mkCanonicalVec 0 u32 1 #[a]
    let hi ← Meta.mkDecideProof (← Meta.mkAppM ``LT.lt #[mkNatLit 0, mkNatLit 1])
    let e := mkAppN (.const ``Vector.set [0]) #[u32, mkNatLit 1, v0, mkNatLit 0, a, hi]
    let idCtx ← Meta.withLocalDeclD `v vecTy fun v => Meta.mkLambdaFVars #[v] v
    let b1 ← IO.mkRef 1
    let res1 ← VectorScalarize.evalVecCPS b1 u32 0 1 vecTy 0 e idCtx (fun xs => do
      let c := VectorScalarize.mkCanonicalVec 0 u32 1 xs
      return some (c, ← Meta.mkEqRefl c)) 64
    unless res1.isSome && (← b1.get) == 0 do
      throwError "expected exact-fit budget=1 to succeed with remaining=0"
    let b0 ← IO.mkRef 0
    let res0 ← VectorScalarize.evalVecCPS b0 u32 0 1 vecTy 0 e idCtx (fun xs => do
      let c := VectorScalarize.mkCanonicalVec 0 u32 1 xs
      return some (c, ← Meta.mkEqRefl c)) 64
    unless res0.isNone do
      throwError "expected budget=0 on 1-update Vector.set to refuse"

-- Non-`VectorScalarize` `@[csimp]` helper preservation check (`unfoldUserNonRec?` must unfold plain helpers but refuse non-`VectorScalarize` `csimp` helpers, Opus R2 / MiniMax R2):
def plainVecHelper (s : Vector UInt32 2) : Vector UInt32 2 := s.set 0 (s[0] + s[1])
def csimpVecHelper (s : Vector UInt32 2) : Vector UInt32 2 := s.set 0 (s[0] + s[1])
@[noinline] def csimpVecFast (s : Vector UInt32 2) : Vector UInt32 2 := s.set 0 (s[0] + s[1])
@[csimp] theorem csimpVecHelper_eq : @csimpVecHelper = @csimpVecFast := rfl

run_cmd Elab.Command.liftTermElabM do
  let vecTy := mkApp2 (.const ``Vector [0]) (mkConst ``UInt32) (mkNatLit 2)
  Meta.withLocalDeclD `s vecTy fun s => do
    let plainCall := mkApp (.const ``plainVecHelper []) s
    let csimpCall := mkApp (.const ``csimpVecHelper []) s
    unless (← VectorScalarize.unfoldUserNonRec? plainCall).isSome do
      throwError "expected plainVecHelper to unfold in unfoldUserNonRec?"
    unless (← VectorScalarize.unfoldUserNonRec? csimpCall).isNone do
      throwError "expected non-VectorScalarize @[csimp] helper csimpVecHelper NOT to unfold"

end LeanNative.Tests.VectorScalarize
