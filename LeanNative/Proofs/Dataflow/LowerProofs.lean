import LeanNative.Dataflow.LowerSimd
import LeanNative.Proofs.Dataflow.ScheduleSoundness
import LeanNative.Proofs.Dataflow.UnifiedAlgebraSoundness
import LeanNative.Proofs.SimdLoweringProofs
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Passes.F2SimdProofs

namespace LeanNative.Dataflow

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.SimdLower LeanNative.Backend.LLVMAst
open LeanNative.Proofs.SimdLowering LeanNative.Semantics.Wave2Specs
open LeanNative.Certs.F2Simd

def word (x : UInt64) := Val.word .i64 x.toBitVec

def returns (x : UInt64) (v : Val) (h : Heap) := v = word x ∧ h = {}

def Runs (body : Code) (x : UInt64) := OmniEval {} [] [] {} body (returns x)

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem lit64 (x : UInt64) : evalLit (.word .i64 x.toBitVec) = word x := by
  simp [evalLit, word, clamp64]

private theorem add64 (x y : UInt64) :
    evalPrimOp (.add .i64) [word x, word y] {} = some (word (x+y)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec + y.toBitVec))) = _
  rw [clamp64]
  rfl

private theorem mul64 (x : UInt64) :
    evalPrimOp (.mul .i64) [word x, word x] {} = some (word (x*x)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec * x.toBitVec))) = _
  rw [clamp64]
  rfl

def squareStep (z : UInt64) (i : Nat) := z + UInt64.ofNat i * UInt64.ofNat i

private theorem loopSound (hi : UInt64) (i len : Nat) (z : UInt64)
    (bound : i + len = hi.toNat) :
    OmniEval {} [(1,word z),(0,word (UInt64.ofNat i))]
      [.mk 0 loopParams [] [] (squareLoop hi)] {} (squareLoop hi)
      (returns ((List.range' i len).foldl squareStep z)) := by
  induction len generalizing i z
  all_goals
    have small : i < UInt64.size := by have := hi.toNat_lt_size; omega
    have test : evalGuard (.wordUlt .i64 0 2)
        (VarEnv.bind [(1,word z),(0,word (UInt64.ofNat i))] 2 (word hi)) {} =
        some (decide (i < hi.toNat)) := by
      change some ((ScalarTy.i64.clamp (UInt64.ofNat i).toBitVec).ult
        (ScalarTy.i64.clamp hi.toBitVec)) = _
      rw [clamp64, clamp64]
      change some (decide ((UInt64.ofNat i).toNat < hi.toNat)) = _
      rw [show (UInt64.ofNat i).toNat = i from UInt64.toNat_ofNat_of_lt small]
    apply OmniEval.letLit
    rw [lit64]
  case zero =>
    rw [show decide (i < hi.toNat) = false by simp; omega] at test
    exact .guardFalse test (.ret rfl rfl ⟨rfl,rfl⟩)
  case succ k ih =>
    rw [show decide (i < hi.toNat) = true by simp; omega] at test
    refine .guardTrue test (.letOp rfl (mul64 (UInt64.ofNat i))
      (.letOp rfl (add64 z _) (.letLit ?_)))
    rw [lit64]
    refine .letOp rfl (add64 (UInt64.ofNat i) 1) ?_
    rw [List.range'_succ, List.foldl_cons]
    have next := ih (i+1) (squareStep z i) (by omega)
    rw [UInt64.ofNat_add] at next
    exact .jmp rfl rfl rfl next

theorem squareBodySound (lo hi z : UInt64) (h : lo.toNat ≤ hi.toNat) :
    Runs (squareBody lo hi z) ((List.range' lo.toNat (hi.toNat-lo.toNat)).foldl squareStep z) := by
  refine OmniEval.jp (.letLit (.letLit ?_))
  rw [lit64, lit64]
  have next := loopSound hi lo.toNat (hi.toNat-lo.toNat) z (by omega)
  rw [UInt64.ofNat_toNat] at next
  exact .jmp rfl rfl rfl next

theorem blockSound (n z : UInt64) (route : Nat) (hc : f2LaneCert route = true)
    (a b c d : UInt64) :
    VectorLoop.block ⟨n,z,4,route,lanewiseInstrs .mul .i64 4⟩ [a,b,c,d] =
      some [a*a,b*b,c*c,d*d] := by
  have lane : ∀ i, i < 4 → getLane 2 route i = i :=
    LeanNative.Proofs.Passes.F2Simd.checkBoundedUnary_sound
      (bound := 2^2) (f := getLane 2 route) (g := id) hc
  let xs := [a.toBitVec,b.toBitVec,c.toBitVec,d.toBitVec]
  have args : (List.range 4).map (fun i =>
      ([a,b,c,d][getLane 2 route i]?.getD 0).toBitVec) = xs := by
    rw [show List.range 4 = [0,1,2,3] by decide]
    simp only [List.map_cons, lane 0 (by decide), lane 1 (by decide), lane 2 (by decide),
      lane 3 (by decide)]
    rfl
  have run := lanewise_run .mul (t := .i64) (w := .i64) rfl 4 xs xs
  have read := readVec_of (t := .i64) (w := .i64) rfl
    (lookup_bind_self (binInitial .i64 xs xs) outReg
      (vecVal .i64 (List.zipWith (laneFn .mul .i64) xs xs))) (fun x _ => clamp64 x)
  change runSeq (binInitial .i64 xs xs) (lanewiseInstrs .mul .i64 4) = _ at run
  simp only [VectorLoop.block, args, run, Option.bind_eq_bind, Option.bind, read, Option.pure_def]
  simp only [xs, List.zipWith_cons_cons, List.zipWith_nil_left, laneFn, clamp64, List.map_cons]
  rfl

theorem vectorSound (n z : UInt64) (route : Nat) (hc : f2LaneCert route = true)
    (xs : List UInt64) (seed : UInt64) :
    VectorLoop.run ⟨n,z,4,route,lanewiseInstrs .mul .i64 4⟩ xs seed =
      some (xs.foldl (fun acc i => acc + i*i) seed) := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a::b::c::d::rest =>
    rw [VectorLoop.run, blockSound n z route hc]
    exact vectorSound n z route hc rest ((((seed+a*a)+b*b)+c*c)+d*d)

theorem evalLowered_eq_evalPlan (n z : UInt64) (route : Nat) (hc : f2LaneCert route = true) :
    (VectorLoop.eval ⟨n,z,4,route,lanewiseInstrs .mul .i64 4⟩).map Result.scalar =
      some (evalPlan (.fusedMapReduce n z .square .u64Add)) := by
  rw [VectorLoop.eval, vectorSound n z route hc, List.foldl_map]
  rfl

/-- Workers run their own closed LNIR0 with identity seed. Dispatch joins
their results in descriptor order and uses the caller seed exactly once. -/
def Preserves (p : DataflowPlan) (out : Lowered) : Prop :=
  ∃ x, Result.scalar x = evalPlan p ∧ Runs (loweredBody out) x ∧
    match out with
    | .sequential _ => True
    | .multicore _ z ds =>
      ∃ value : ChunkDesc → UInt64, (∀ d ∈ ds, Runs d.body (value d)) ∧
        z + (ds.map value).foldl (· + ·) 0 = x
    | .simd _ v => v.eval = some x

theorem sequentialSound (n z : UInt64) :
    Runs (squareBody 0 n z) (fusedMapReduce n z .square .u64Add) := by
  have hb := squareBodySound 0 n z (by simp)
  simp only [UInt64.toNat_zero, Nat.sub_zero, ← List.range_eq_range'] at hb
  exact hb

theorem lowerChecked_seq_preserves (df : Code) (facts : AlgebraicFacts) (h : HardwareProfile)
    (n z : UInt64) :
    Preserves (.fusedMapReduce n z .square .u64Add)
      (lowerChecked df (.fusedMapReduce n z .square .u64Add) facts h .seq) := by
  exact ⟨_, rfl, sequentialSound n z, trivial⟩

private def sqTerm (i : Nat) : UInt64 := UInt64.ofNat i * UInt64.ofNat i

private theorem lookup_bind_var (env : VarEnv) (x y : Nat) (v : Val) :
    (env.bind x v).lookup? y = if y = x then some v else env.lookup? y := by
  unfold VarEnv.bind VarEnv.lookup?
  by_cases h : y = x
  · simp [h]
  · have h' : ¬ x = y := fun e => h e.symm
    simp only [List.find?_cons, h, ite_false, beq_eq_false_iff_ne.mpr h']
    congr 1
    rw [List.find?_filter]
    congr 1
    funext p
    by_cases hp : p.1 = y <;> simp [hp, h]

private theorem lookup_bind_ne_var (env : VarEnv) {x y : Nat} (v : Val) (hne : x ≠ y) :
    (env.bind y v).lookup? x = env.lookup? x := by
  rw [lookup_bind_var, ite_eq_right hne]

private theorem lookup_bind_self_var (env : VarEnv) (x : Nat) (v : Val) :
    (env.bind x v).lookup? x = some v := by
  rw [lookup_bind_var, ite_eq_left rfl]

private theorem lit64_gen (x : UInt64) : evalLit (.word .i64 x.toBitVec) = word x := lit64 x

private theorem add64_h (x y : UInt64) (h : Heap) :
    evalPrimOp (.add .i64) [word x, word y] h = some (word (x + y)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec + y.toBitVec))) = _
  rw [clamp64]; rfl

private theorem mul64_h (x y : UInt64) (h : Heap) :
    evalPrimOp (.mul .i64) [word x, word y] h = some (word (x * y)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec * y.toBitVec))) = _
  rw [clamp64]; rfl

private theorem lshr64_one (x : UInt64) (h : Heap) :
    evalPrimOp (.lshr .i64) [word x, word 1] h = some (word (x >>> 1)) := by
  have hm : ((1 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64) = (1 : UInt64).toBitVec := by decide
  change some (Val.word .i64 (ScalarTy.i64.clamp ((ScalarTy.i64.clamp x.toBitVec) >>>
    ((1 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64)))) = _
  rw [clamp64, clamp64, hm]; rfl

private theorem shl64_one (x : UInt64) (h : Heap) :
    evalPrimOp (.shl .i64) [word x, word 1] h = some (word (x <<< 1)) := by
  have hm : ((1 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64) = (1 : UInt64).toBitVec := by decide
  change some (Val.word .i64 (ScalarTy.i64.clamp ((ScalarTy.i64.clamp x.toBitVec) <<<
    ((1 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64)))) = _
  rw [clamp64, clamp64, hm]; rfl

private theorem lshr64_two (x : UInt64) (h : Heap) :
    evalPrimOp (.lshr .i64) [word x, word 2] h = some (word (x >>> 2)) := by
  have hm : ((2 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64) = (2 : UInt64).toBitVec := by decide
  change some (Val.word .i64 (ScalarTy.i64.clamp ((ScalarTy.i64.clamp x.toBitVec) >>>
    ((2 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64)))) = _
  rw [clamp64, clamp64, hm]; rfl

private theorem shl64_two (x : UInt64) (h : Heap) :
    evalPrimOp (.shl .i64) [word x, word 2] h = some (word (x <<< 2)) := by
  have hm : ((2 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64) = (2 : UInt64).toBitVec := by decide
  change some (Val.word .i64 (ScalarTy.i64.clamp ((ScalarTy.i64.clamp x.toBitVec) <<<
    ((2 : UInt64).toBitVec &&& ScalarTy.i64.shiftMask64)))) = _
  rw [clamp64, clamp64, hm]; rfl

private theorem align2_toNat (n : UInt64) : ((n >>> 1) <<< 1).toNat = (n.toNat / 2) * 2 := by
  have hlt : n.toNat < 2 ^ 64 := n.toNat_lt_size
  have hr : (n >>> 1).toNat = n.toNat / 2 := by
    change (n.toBitVec >>> (1#64 % 64)).toNat = _
    have hm : (1#64 : BitVec 64) % 64 = 1#64 := by decide
    rw [hm, BitVec.ushiftRight_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  change ((n >>> 1).toBitVec <<< (1#64 % 64)).toNat = _
  have hm : (1#64 : BitVec 64) % 64 = 1#64 := by decide
  rw [hm, BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
      BitVec.toNat_shiftLeft]
  show ((n >>> 1).toNat <<< 1) % 2 ^ 64 = (n.toNat / 2) * 2
  rw [hr, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem align4_toNat (n : UInt64) : ((n >>> 2) <<< 2).toNat = (n.toNat / 4) * 4 := by
  have hlt : n.toNat < 2 ^ 64 := n.toNat_lt_size
  have hr : (n >>> 2).toNat = n.toNat / 4 := by
    change (n.toBitVec >>> (2#64 % 64)).toNat = _
    have hm : (2#64 : BitVec 64) % 64 = 2#64 := by decide
    rw [hm, BitVec.ushiftRight_eq', show (2#64 : BitVec 64).toNat = 2 from rfl,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  change ((n >>> 2).toBitVec <<< (2#64 % 64)).toNat = _
  have hm : (2#64 : BitVec 64) % 64 = 2#64 := by decide
  rw [hm, BitVec.shiftLeft_eq', show (2#64 : BitVec 64).toNat = 2 from rfl,
      BitVec.toNat_shiftLeft]
  show ((n >>> 2).toNat <<< 2) % 2 ^ 64 = (n.toNat / 4) * 4
  rw [hr, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem toNat_u64_ofNat {k : Nat} (hk : k < UInt64.size) :
    (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt hk

private theorem mapM2 {env : VarEnv} {x1 x2 : VarId} {v1 v2 : Val}
    (h1 : env.lookup? x1 = some v1) (h2 : env.lookup? x2 = some v2) :
    [x1, x2].mapM env.lookup? = some [v1, v2] := by
  simp [List.mapM_cons, List.mapM_nil, h1, h2]

private theorem mapM3 {env : VarEnv} {x1 x2 x3 : VarId} {v1 v2 v3 : Val}
    (h1 : env.lookup? x1 = some v1) (h2 : env.lookup? x2 = some v2)
    (h3 : env.lookup? x3 = some v3) :
    [x1, x2, x3].mapM env.lookup? = some [v1, v2, v3] := by
  simp [List.mapM_cons, List.mapM_nil, h1, h2, h3]

private theorem mapM5 {env : VarEnv} {x1 x2 x3 x4 x5 : VarId} {v1 v2 v3 v4 v5 : Val}
    (h1 : env.lookup? x1 = some v1) (h2 : env.lookup? x2 = some v2)
    (h3 : env.lookup? x3 = some v3) (h4 : env.lookup? x4 = some v4)
    (h5 : env.lookup? x5 = some v5) :
    [x1, x2, x3, x4, x5].mapM env.lookup? = some [v1, v2, v3, v4, v5] := by
  simp [List.mapM_cons, List.mapM_nil, h1, h2, h3, h4, h5]

private theorem range'_split : ∀ (s m k : Nat),
    List.range' s (m + k) = List.range' s m ++ List.range' (s + m) k
  | s, 0, k => by simp
  | s, m + 1, k => by
    rw [Nat.succ_add, List.range'_succ, List.range'_succ, List.cons_append,
      range'_split (s + 1) m k, show s + 1 + m = s + (m + 1) by omega]

private theorem range_split_prefix {m n : Nat} (hle : m ≤ n) :
    List.range' 0 m ++ List.range' m (n - m) = List.range n := by
  have h := (range'_split 0 m (n - m)).symm
  rw [Nat.zero_add, Nat.add_sub_of_le hle] at h
  exact h.trans List.range_eq_range'.symm

private theorem u64_pair_reassoc (a0 a1 s0 s1 : UInt64) :
    (a0 + s0) + (a1 + s1) = ((a0 + a1) + s0) + s1 := by
  rw [UInt64.add_assoc a0 s0 (a1 + s1), ← UInt64.add_assoc s0 a1 s1,
      UInt64.add_comm s0 a1, UInt64.add_assoc a1 s0 s1,
      ← UInt64.add_assoc a0 a1 (s0 + s1), ← UInt64.add_assoc (a0 + a1) s0 s1]

private theorem u64_quad_reassoc (a0 a1 a2 a3 s0 s1 s2 s3 : UInt64) :
    ((a0 + s0) + (a1 + s1)) + ((a2 + s2) + (a3 + s3)) =
      (((((a0 + a1) + (a2 + a3)) + s0) + s1) + s2) + s3 := by
  rw [u64_pair_reassoc a0 a1 s0 s1, u64_pair_reassoc a2 a3 s2 s3,
      ← UInt64.add_assoc (((a0 + a1) + s0) + s1) ((a2 + a3) + s2) s3,
      u64_pair_reassoc ((a0 + a1) + s0) (a2 + a3) s1 s2,
      UInt64.add_assoc (a0 + a1) s0 (a2 + a3),
      UInt64.add_comm s0 (a2 + a3),
      ← UInt64.add_assoc (a0 + a1) (a2 + a3) s0]

/-- Remainder `jp 1 [j, acc]` loop soundness for arbitrary `prog`, `capEnv`, `capJps`, `h`, `Q`. -/
private theorem remLoop_omni (prog : ProgEnv) (b : VarId) (n : UInt64)
    (capEnv : VarEnv) (capJps : JPEnv) (h : Heap) (Q : Val → Heap → Prop)
    (hcap : capEnv.lookup? b = some (word n)) :
    let base := b + 1
    let ps1 : List Param := [⟨base + 3, "j", .scalar .i64, false⟩, ⟨base + 4, "acc", .scalar .i64, false⟩]
    let body1 : Code :=
      .guard (.wordUlt .i64 (base + 3) b)
        (.letOp (base + 5) (.scalar .i64) (.mul .i64) [base + 3, base + 3] <|
         .letOp (base + 6) (.scalar .i64) (.add .i64) [base + 4, base + 5] <|
         litWord (base + 7) 1 <|
         .letOp (base + 8) (.scalar .i64) (.add .i64) [base + 3, base + 7] (.jmp 1 [base + 8, base + 6]))
        (.ret (base + 4))
    let jps1 := JPEntry.mk 1 ps1 capEnv capJps body1 :: capJps.filter (·.id != 1)
    ∀ (j len : Nat) (acc : UInt64),
      j + len = n.toNat →
      Q (word ((List.range' j len).foldl squareStep acc)) h →
      OmniEval prog ((capEnv.bind (base + 3) (word (UInt64.ofNat j))).bind (base + 4) (word acc))
        jps1 h body1 Q := by
  intro base ps1 body1 jps1 j len
  induction len generalizing j with
  | zero =>
    intro acc hsum hQ
    let envJ := (capEnv.bind (base + 3) (word (UInt64.ofNat j))).bind (base + 4) (word acc)
    have hjEq : j = n.toNat := by omega
    have hjLt : j < UInt64.size := by have := n.toNat_lt_size; omega
    have hjL : envJ.lookup? (base + 3) = some (word (UInt64.ofNat j)) := by
      dsimp [envJ]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_self_var]
    have hbL : envJ.lookup? b = some (word n) := by
      dsimp [envJ, base]
      rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega)]
      exact hcap
    have haccL : envJ.lookup? (base + 4) = some (word acc) := lookup_bind_self_var ..
    have htest : evalGuard (.wordUlt .i64 (base + 3) b) envJ h = some false := by
      simp only [evalGuard, hjL, hbL, word, clamp64]
      change some (decide ((UInt64.ofNat j).toNat < n.toNat)) = some false
      rw [toNat_u64_ofNat hjLt]; simp [hjEq]
    exact .guardFalse htest (.ret haccL rfl (by simpa using hQ))
  | succ rem ih =>
    intro acc hsum hQ
    let envJ := (capEnv.bind (base + 3) (word (UInt64.ofNat j))).bind (base + 4) (word acc)
    have hjLt : j < UInt64.size := by have := n.toNat_lt_size; omega
    have hjL : envJ.lookup? (base + 3) = some (word (UInt64.ofNat j)) := by
      dsimp [envJ]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_self_var]
    have hbL : envJ.lookup? b = some (word n) := by
      dsimp [envJ, base]
      rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega)]
      exact hcap
    have haccL : envJ.lookup? (base + 4) = some (word acc) := lookup_bind_self_var ..
    have htest : evalGuard (.wordUlt .i64 (base + 3) b) envJ h = some true := by
      simp only [evalGuard, hjL, hbL, word, clamp64]
      change some (decide ((UInt64.ofNat j).toNat < n.toNat)) = some true
      rw [toNat_u64_ofNat hjLt]; simp; omega
    refine .guardTrue htest ?_
    refine .letOp (mapM2 hjL hjL) (mul64_h _ _ h) ?_
    let env5 := envJ.bind (base + 5) (word (sqTerm j))
    have h4 : env5.lookup? (base + 4) = some (word acc) := by
      dsimp [env5]; rw [lookup_bind_ne_var _ _ (by omega)]; exact haccL
    refine .letOp (mapM2 h4 (lookup_bind_self_var ..)) (add64_h _ _ h) (.letLit ?_)
    rw [lit64_gen]
    let env7 := (env5.bind (base + 6) (word (squareStep acc j))).bind (base + 7) (word 1)
    have h3 : env7.lookup? (base + 3) = some (word (UInt64.ofNat j)) := by
      dsimp [env7, env5]
      rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega),
          lookup_bind_ne_var _ _ (by omega)]; exact hjL
    refine .letOp (mapM2 h3 (lookup_bind_self_var ..)) (add64_h _ _ h) ?_
    let env8 := env7.bind (base + 8) (word (UInt64.ofNat (j + 1)))
    have h8eq : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := (UInt64.ofNat_add j 1).symm
    rw [h8eq]
    have h6 : env8.lookup? (base + 6) = some (word (squareStep acc j)) := by
      dsimp [env8, env7]
      rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega)]
      exact lookup_bind_self_var ..
    have hjmpA := mapM2 (lookup_bind_self_var env7 (base + 8) (word (UInt64.ofNat (j + 1)))) h6
    have hfind : jps1.find? (·.id == 1) = some (.mk 1 ps1 capEnv capJps body1) := rfl
    rw [List.range'_succ, List.foldl_cons] at hQ
    exact .jmp hjmpA hfind rfl (ih (j + 1) (squareStep acc j) (by omega) hQ)

/-- Polymorphic `OmniEval` soundness of the single-loop 2-accumulator interleaved superscalar
`kWaySquareBodyParam2`. -/
theorem kWaySquareBodyParam2_omni (prog : ProgEnv) (b : VarId) (n z : UInt64)
    (env0 : VarEnv) (jps0 : JPEnv) (h : Heap) (Q : Val → Heap → Prop)
    (hb : env0.lookup? b = some (word n))
    (hQ : Q (word ((List.range n.toNat).foldl squareStep z)) h) :
    OmniEval prog env0 jps0 h (kWaySquareBodyParam2 b z) Q := by
  let base := b + 1
  unfold kWaySquareBodyParam2
  dsimp only
  apply OmniEval.letLit
  rw [lit64_gen]
  let e1 := env0.bind base (word 1)
  have h0_1 : e1.lookup? b = some (word n) := by
    dsimp [e1, base]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hb
  refine .letOp (mapM2 h0_1 (lookup_bind_self_var ..)) (lshr64_one n h) ?_
  let e2 := e1.bind (base + 1) (word (n >>> 1))
  have hsh_2 : e2.lookup? base = some (word 1) := by
    dsimp [e2]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
  refine .letOp (mapM2 (lookup_bind_self_var ..) hsh_2) (shl64_one (n >>> 1) h) ?_
  let hi2 := (n >>> 1) <<< 1
  let cap := e2.bind (base + 2) (word hi2)
  have hcapB : cap.lookup? b = some (word n) := by
    dsimp [cap, e2, e1, base]
    rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega),
        lookup_bind_ne_var _ _ (by omega)]
    exact hb
  have hcapHi2 : cap.lookup? (base + 2) = some (word hi2) := lookup_bind_self_var ..
  apply OmniEval.jp
  let ps1 : List Param := [⟨base + 3, "j", .scalar .i64, false⟩, ⟨base + 4, "acc", .scalar .i64, false⟩]
  let body1 : Code :=
    .guard (.wordUlt .i64 (base + 3) b)
      (.letOp (base + 5) (.scalar .i64) (.mul .i64) [base + 3, base + 3] <|
       .letOp (base + 6) (.scalar .i64) (.add .i64) [base + 4, base + 5] <|
       litWord (base + 7) 1 <|
       .letOp (base + 8) (.scalar .i64) (.add .i64) [base + 3, base + 7] (.jmp 1 [base + 8, base + 6]))
      (.ret (base + 4))
  let jps1 := JPEntry.mk 1 ps1 cap jps0 body1 :: jps0.filter (·.id != 1)
  apply OmniEval.jp
  let ps0 : List Param :=
    [⟨base + 10, "i", .scalar .i64, false⟩, ⟨base + 11, "a0", .scalar .i64, false⟩,
     ⟨base + 12, "a1", .scalar .i64, false⟩]
  let body0 : Code :=
    .guard (.wordUlt .i64 (base + 10) (base + 2))
      (litWord (base + 13) 1 <|
       litWord (base + 14) 2 <|
       .letOp (base + 15) (.scalar .i64) (.add .i64) [base + 10, base + 13] <|
       .letOp (base + 16) (.scalar .i64) (.add .i64) [base + 10, base + 14] <|
       .letOp (base + 17) (.scalar .i64) (.mul .i64) [base + 10, base + 10] <|
       .letOp (base + 18) (.scalar .i64) (.mul .i64) [base + 15, base + 15] <|
       .letOp (base + 19) (.scalar .i64) (.add .i64) [base + 11, base + 17] <|
       .letOp (base + 20) (.scalar .i64) (.add .i64) [base + 12, base + 18] <|
       .jmp 0 [base + 16, base + 19, base + 20])
      (.letOp (base + 21) (.scalar .i64) (.add .i64) [base + 11, base + 12] (.jmp 1 [base + 10, base + 21]))
  let jps0' := JPEntry.mk 0 ps0 cap jps1 body0 :: jps1.filter (·.id != 0)
  have hmain : ∀ (t rem : Nat) (a0v a1v : UInt64),
      t + rem = n.toNat / 2 →
      a0v + a1v = (List.range' 0 (2 * t)).foldl squareStep z →
      OmniEval prog (((cap.bind (base + 10) (word (UInt64.ofNat (2 * t)))).bind
        (base + 11) (word a0v)).bind (base + 12) (word a1v)) jps0' h body0 Q := by
    intro t rem
    induction rem generalizing t with
    | zero =>
      intro a0v a1v hsum hinv
      let envT := ((cap.bind (base + 10) (word (UInt64.ofNat (2 * t)))).bind
        (base + 11) (word a0v)).bind (base + 12) (word a1v)
      have htEq : t = n.toNat / 2 := by omega
      have h2tEq : 2 * t = hi2.toNat := by
        rw [align2_toNat n, htEq, Nat.mul_comm]
      have h2tLt : 2 * t < UInt64.size := by have := n.toNat_lt_size; omega
      have hiL : envT.lookup? (base + 10) = some (word (UInt64.ofNat (2 * t))) := by
        dsimp [envT]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega), lookup_bind_self_var]
      have hhiL : envT.lookup? (base + 2) = some (word hi2) := by
        dsimp [envT]
        rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega)]
        exact hcapHi2
      have ha0L : envT.lookup? (base + 11) = some (word a0v) := by
        dsimp [envT]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_self_var]
      have ha1L : envT.lookup? (base + 12) = some (word a1v) := lookup_bind_self_var ..
      have htest : evalGuard (.wordUlt .i64 (base + 10) (base + 2)) envT h = some false := by
        simp only [evalGuard, hiL, hhiL, word, clamp64]
        change some (decide ((UInt64.ofNat (2 * t)).toNat < hi2.toNat)) = some false
        rw [toNat_u64_ofNat h2tLt, h2tEq]; simp
      refine .guardFalse htest ?_
      refine .letOp (mapM2 ha0L ha1L) (add64_h a0v a1v h) ?_
      let envTot := envT.bind (base + 21) (word (a0v + a1v))
      have hiT : envTot.lookup? (base + 10) = some (word (UInt64.ofNat (2 * t))) := by
        dsimp [envTot]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hiL
      have hfind1 : jps0'.find? (·.id == 1) = some (.mk 1 ps1 cap jps0 body1) := rfl
      refine .jmp (mapM2 hiT (lookup_bind_self_var ..)) hfind1 rfl ?_
      have h2tLe : 2 * t ≤ n.toNat := by omega
      have hQrem : Q (word ((List.range' (2 * t) (n.toNat - 2 * t)).foldl squareStep (a0v + a1v))) h := by
        rw [hinv, ← List.foldl_append, range_split_prefix h2tLe]
        exact hQ
      exact remLoop_omni prog b n cap jps0 h Q hcapB (2 * t) (n.toNat - 2 * t) (a0v + a1v) (by omega) hQrem
    | succ rem' ih =>
      intro a0v a1v hsum hinv
      let envT := ((cap.bind (base + 10) (word (UInt64.ofNat (2 * t)))).bind
        (base + 11) (word a0v)).bind (base + 12) (word a1v)
      have h2tLtHi : 2 * t < hi2.toNat := by rw [align2_toNat n]; omega
      have h2tLt : 2 * t < UInt64.size := by have := n.toNat_lt_size; omega
      have hiL : envT.lookup? (base + 10) = some (word (UInt64.ofNat (2 * t))) := by
        dsimp [envT]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega), lookup_bind_self_var]
      have hhiL : envT.lookup? (base + 2) = some (word hi2) := by
        dsimp [envT]
        rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega)]
        exact hcapHi2
      have ha0L : envT.lookup? (base + 11) = some (word a0v) := by
        dsimp [envT]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_self_var]
      have ha1L : envT.lookup? (base + 12) = some (word a1v) := lookup_bind_self_var ..
      have htest : evalGuard (.wordUlt .i64 (base + 10) (base + 2)) envT h = some true := by
        simp only [evalGuard, hiL, hhiL, word, clamp64]
        change some (decide ((UInt64.ofNat (2 * t)).toNat < hi2.toNat)) = some true
        rw [toNat_u64_ofNat h2tLt]; simp [h2tLtHi]
      refine .guardTrue htest (.letLit (.letLit ?_))
      rw [lit64_gen, lit64_gen]
      let e14 := (envT.bind (base + 13) (word 1)).bind (base + 14) (word 2)
      have hi_14 : e14.lookup? (base + 10) = some (word (UInt64.ofNat (2 * t))) := by
        dsimp [e14]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega)]; exact hiL
      have hc1_14 : e14.lookup? (base + 13) = some (word 1) := by
        dsimp [e14]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi_14 hc1_14) (add64_h _ _ h) ?_
      rw [show UInt64.ofNat (2 * t) + 1 = UInt64.ofNat (2 * t + 1) from (UInt64.ofNat_add _ _).symm]
      let e15 := e14.bind (base + 15) (word (UInt64.ofNat (2 * t + 1)))
      have hi_15 : e15.lookup? (base + 10) = some (word (UInt64.ofNat (2 * t))) := by
        dsimp [e15]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hi_14
      have hc2_15 : e15.lookup? (base + 14) = some (word 2) := by
        dsimp [e15]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi_15 hc2_15) (add64_h _ _ h) ?_
      rw [show UInt64.ofNat (2 * t) + 2 = UInt64.ofNat (2 * (t + 1)) by
        change UInt64.ofNat (2 * t) + UInt64.ofNat 2 = UInt64.ofNat (2 * (t + 1))
        rw [← UInt64.ofNat_add]; congr 1]
      let e16 := e15.bind (base + 16) (word (UInt64.ofNat (2 * (t + 1))))
      have hi_16 : e16.lookup? (base + 10) = some (word (UInt64.ofNat (2 * t))) := by
        dsimp [e16]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hi_15
      refine .letOp (mapM2 hi_16 hi_16) (mul64_h _ _ h) ?_
      let e17 := e16.bind (base + 17) (word (sqTerm (2 * t)))
      have hi1_17 : e17.lookup? (base + 15) = some (word (UInt64.ofNat (2 * t + 1))) := by
        dsimp [e17, e16]; rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega)]
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi1_17 hi1_17) (mul64_h _ _ h) ?_
      let e18 := e17.bind (base + 18) (word (sqTerm (2 * t + 1)))
      have ha0_18 : e18.lookup? (base + 11) = some (word a0v) := by
        dsimp [e18, e17, e16, e15, e14]
        iterate 6 rw [lookup_bind_ne_var _ _ (by omega)]
        exact ha0L
      have hsq0_18 : e18.lookup? (base + 17) = some (word (sqTerm (2 * t))) := by
        dsimp [e18]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      refine .letOp (mapM2 ha0_18 hsq0_18) (add64_h _ _ h) ?_
      let e19 := e18.bind (base + 19) (word (a0v + sqTerm (2 * t)))
      have ha1_19 : e19.lookup? (base + 12) = some (word a1v) := by
        dsimp [e19, e18, e17, e16, e15, e14]
        iterate 7 rw [lookup_bind_ne_var _ _ (by omega)]
        exact ha1L
      have hsq1_19 : e19.lookup? (base + 18) = some (word (sqTerm (2 * t + 1))) := by
        dsimp [e19]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      refine .letOp (mapM2 ha1_19 hsq1_19) (add64_h _ _ h) ?_
      let e20 := e19.bind (base + 20) (word (a1v + sqTerm (2 * t + 1)))
      have h16 : e20.lookup? (base + 16) = some (word (UInt64.ofNat (2 * (t + 1)))) := by
        dsimp [e20, e19, e18, e17]
        iterate 4 rw [lookup_bind_ne_var _ _ (by omega)]
        exact lookup_bind_self_var ..
      have h19 : e20.lookup? (base + 19) = some (word (a0v + sqTerm (2 * t))) := by
        dsimp [e20]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      have hjmp0A := mapM3 h16 h19 (lookup_bind_self_var ..)
      have hinvNext :
          (a0v + sqTerm (2 * t)) + (a1v + sqTerm (2 * t + 1)) =
            (List.range' 0 (2 * (t + 1))).foldl squareStep z := by
        rw [show 2 * (t + 1) = 2 * t + 2 by omega, range'_split 0 (2 * t) 2, Nat.zero_add,
            List.range'_succ, List.range'_succ, List.range'_zero, List.foldl_append,
            List.foldl_cons, List.foldl_cons, List.foldl_nil, ← hinv]
        exact u64_pair_reassoc a0v a1v (sqTerm (2 * t)) (sqTerm (2 * t + 1))
      exact .jmp hjmp0A rfl rfl (ih (t + 1) _ _ (by omega) hinvNext)
  refine .letLit (.letLit ?_)
  rw [lit64_gen, lit64_gen]
  let eInit := (cap.bind (base + 22) (word 0)).bind (base + 23) (word z)
  have h22 : eInit.lookup? (base + 22) = some (word 0) := by
    dsimp [eInit]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
  exact .jmp (mapM3 h22 (lookup_bind_self_var ..) h22) rfl rfl (hmain 0 (n.toNat / 2) z 0 (by omega) (by simp))

/-- Polymorphic `OmniEval` soundness of the single-loop 4-accumulator interleaved superscalar
`kWaySquareBodyParam4`. -/
theorem kWaySquareBodyParam4_omni (prog : ProgEnv) (b : VarId) (n z : UInt64)
    (env0 : VarEnv) (jps0 : JPEnv) (h : Heap) (Q : Val → Heap → Prop)
    (hb : env0.lookup? b = some (word n))
    (hQ : Q (word ((List.range n.toNat).foldl squareStep z)) h) :
    OmniEval prog env0 jps0 h (kWaySquareBodyParam4 b z) Q := by
  let base := b + 1
  unfold kWaySquareBodyParam4
  dsimp only
  apply OmniEval.letLit
  rw [lit64_gen]
  let e1 := env0.bind base (word 2)
  have h0_1 : e1.lookup? b = some (word n) := by
    dsimp [e1, base]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hb
  refine .letOp (mapM2 h0_1 (lookup_bind_self_var ..)) (lshr64_two n h) ?_
  let e2 := e1.bind (base + 1) (word (n >>> 2))
  have hsh_2 : e2.lookup? base = some (word 2) := by
    dsimp [e2]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
  refine .letOp (mapM2 (lookup_bind_self_var ..) hsh_2) (shl64_two (n >>> 2) h) ?_
  let hi4 := (n >>> 2) <<< 2
  let cap := e2.bind (base + 2) (word hi4)
  have hcapB : cap.lookup? b = some (word n) := by
    dsimp [cap, e2, e1, base]
    rw [lookup_bind_ne_var _ _ (by omega), lookup_bind_ne_var _ _ (by omega),
        lookup_bind_ne_var _ _ (by omega)]
    exact hb
  have hcapHi4 : cap.lookup? (base + 2) = some (word hi4) := lookup_bind_self_var ..
  apply OmniEval.jp
  let ps1 : List Param := [⟨base + 3, "j", .scalar .i64, false⟩, ⟨base + 4, "acc", .scalar .i64, false⟩]
  let body1 : Code :=
    .guard (.wordUlt .i64 (base + 3) b)
      (.letOp (base + 5) (.scalar .i64) (.mul .i64) [base + 3, base + 3] <|
       .letOp (base + 6) (.scalar .i64) (.add .i64) [base + 4, base + 5] <|
       litWord (base + 7) 1 <|
       .letOp (base + 8) (.scalar .i64) (.add .i64) [base + 3, base + 7] (.jmp 1 [base + 8, base + 6]))
      (.ret (base + 4))
  let jps1 := JPEntry.mk 1 ps1 cap jps0 body1 :: jps0.filter (·.id != 1)
  apply OmniEval.jp
  let ps0 : List Param :=
    [⟨base + 10, "i", .scalar .i64, false⟩, ⟨base + 11, "a0", .scalar .i64, false⟩,
     ⟨base + 12, "a1", .scalar .i64, false⟩, ⟨base + 13, "a2", .scalar .i64, false⟩,
     ⟨base + 14, "a3", .scalar .i64, false⟩]
  let body0 : Code :=
    .guard (.wordUlt .i64 (base + 10) (base + 2))
      (litWord (base + 15) 1 <|
       litWord (base + 16) 2 <|
       litWord (base + 17) 3 <|
       litWord (base + 18) 4 <|
       .letOp (base + 19) (.scalar .i64) (.add .i64) [base + 10, base + 15] <|
       .letOp (base + 20) (.scalar .i64) (.add .i64) [base + 10, base + 16] <|
       .letOp (base + 21) (.scalar .i64) (.add .i64) [base + 10, base + 17] <|
       .letOp (base + 22) (.scalar .i64) (.add .i64) [base + 10, base + 18] <|
       .letOp (base + 23) (.scalar .i64) (.mul .i64) [base + 10, base + 10] <|
       .letOp (base + 24) (.scalar .i64) (.mul .i64) [base + 19, base + 19] <|
       .letOp (base + 25) (.scalar .i64) (.mul .i64) [base + 20, base + 20] <|
       .letOp (base + 26) (.scalar .i64) (.mul .i64) [base + 21, base + 21] <|
       .letOp (base + 27) (.scalar .i64) (.add .i64) [base + 11, base + 23] <|
       .letOp (base + 28) (.scalar .i64) (.add .i64) [base + 12, base + 24] <|
       .letOp (base + 29) (.scalar .i64) (.add .i64) [base + 13, base + 25] <|
       .letOp (base + 30) (.scalar .i64) (.add .i64) [base + 14, base + 26] <|
       .jmp 0 [base + 22, base + 27, base + 28, base + 29, base + 30])
      (.letOp (base + 31) (.scalar .i64) (.add .i64) [base + 11, base + 12] <|
       .letOp (base + 32) (.scalar .i64) (.add .i64) [base + 13, base + 14] <|
       .letOp (base + 33) (.scalar .i64) (.add .i64) [base + 31, base + 32] (.jmp 1 [base + 10, base + 33]))
  let jps0' := JPEntry.mk 0 ps0 cap jps1 body0 :: jps1.filter (·.id != 0)
  have hmain : ∀ (t rem : Nat) (a0v a1v a2v a3v : UInt64),
      t + rem = n.toNat / 4 →
      (a0v + a1v) + (a2v + a3v) = (List.range' 0 (4 * t)).foldl squareStep z →
      OmniEval prog (((((cap.bind (base + 10) (word (UInt64.ofNat (4 * t)))).bind
        (base + 11) (word a0v)).bind (base + 12) (word a1v)).bind
        (base + 13) (word a2v)).bind (base + 14) (word a3v)) jps0' h body0 Q := by
    intro t rem
    induction rem generalizing t with
    | zero =>
      intro a0v a1v a2v a3v hsum hinv
      let envT := ((((cap.bind (base + 10) (word (UInt64.ofNat (4 * t)))).bind
        (base + 11) (word a0v)).bind (base + 12) (word a1v)).bind
        (base + 13) (word a2v)).bind (base + 14) (word a3v)
      have htEq : t = n.toNat / 4 := by omega
      have h4tEq : 4 * t = hi4.toNat := by
        rw [align4_toNat n, htEq, Nat.mul_comm]
      have h4tLt : 4 * t < UInt64.size := by have := n.toNat_lt_size; omega
      have hiL : envT.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have hhiL : envT.lookup? (base + 2) = some (word hi4) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact hcapHi4
      have ha0L : envT.lookup? (base + 11) = some (word a0v) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have ha1L : envT.lookup? (base + 12) = some (word a1v) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have ha2L : envT.lookup? (base + 13) = some (word a2v) := by
        dsimp [envT]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      have ha3L : envT.lookup? (base + 14) = some (word a3v) := lookup_bind_self_var ..
      have htest : evalGuard (.wordUlt .i64 (base + 10) (base + 2)) envT h = some false := by
        simp only [evalGuard, hiL, hhiL, word, clamp64]
        change some (decide ((UInt64.ofNat (4 * t)).toNat < hi4.toNat)) = some false
        rw [toNat_u64_ofNat h4tLt, h4tEq]; simp
      refine .guardFalse htest ?_
      refine .letOp (mapM2 ha0L ha1L) (add64_h a0v a1v h) ?_
      let e31 := envT.bind (base + 31) (word (a0v + a1v))
      have ha2_31 : e31.lookup? (base + 13) = some (word a2v) := by
        dsimp [e31]; rw [lookup_bind_ne_var _ _ (by omega)]; exact ha2L
      have ha3_31 : e31.lookup? (base + 14) = some (word a3v) := by
        dsimp [e31]; rw [lookup_bind_ne_var _ _ (by omega)]; exact ha3L
      refine .letOp (mapM2 ha2_31 ha3_31) (add64_h a2v a3v h) ?_
      let e32 := e31.bind (base + 32) (word (a2v + a3v))
      have hs01_32 : e32.lookup? (base + 31) = some (word (a0v + a1v)) := by
        dsimp [e32]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      refine .letOp (mapM2 hs01_32 (lookup_bind_self_var ..))
        (add64_h (a0v + a1v) (a2v + a3v) h) ?_
      let e33 := e32.bind (base + 33) (word ((a0v + a1v) + (a2v + a3v)))
      have hi33 : e33.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [e33, e32, e31, envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have hfind1 : jps0'.find? (·.id == 1) = some (.mk 1 ps1 cap jps0 body1) := rfl
      refine .jmp (mapM2 hi33 (lookup_bind_self_var ..)) hfind1 rfl ?_
      have h4tLe : 4 * t ≤ n.toNat := by omega
      have hQrem : Q (word ((List.range' (4 * t) (n.toNat - 4 * t)).foldl squareStep ((a0v + a1v) + (a2v + a3v)))) h := by
        rw [hinv, ← List.foldl_append, range_split_prefix h4tLe]
        exact hQ
      exact remLoop_omni prog b n cap jps0 h Q hcapB (4 * t) (n.toNat - 4 * t) ((a0v + a1v) + (a2v + a3v)) (by omega) hQrem
    | succ rem' ih =>
      intro a0v a1v a2v a3v hsum hinv
      let envT := ((((cap.bind (base + 10) (word (UInt64.ofNat (4 * t)))).bind
        (base + 11) (word a0v)).bind (base + 12) (word a1v)).bind
        (base + 13) (word a2v)).bind (base + 14) (word a3v)
      have h4tLtHi : 4 * t < hi4.toNat := by rw [align4_toNat n]; omega
      have h4tLt : 4 * t < UInt64.size := by have := n.toNat_lt_size; omega
      have hiL : envT.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have hhiL : envT.lookup? (base + 2) = some (word hi4) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact hcapHi4
      have ha0L : envT.lookup? (base + 11) = some (word a0v) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have ha1L : envT.lookup? (base + 12) = some (word a1v) := by
        dsimp [envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have ha2L : envT.lookup? (base + 13) = some (word a2v) := by
        dsimp [envT]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      have ha3L : envT.lookup? (base + 14) = some (word a3v) := lookup_bind_self_var ..
      have htest : evalGuard (.wordUlt .i64 (base + 10) (base + 2)) envT h = some true := by
        simp only [evalGuard, hiL, hhiL, word, clamp64]
        change some (decide ((UInt64.ofNat (4 * t)).toNat < hi4.toNat)) = some true
        rw [toNat_u64_ofNat h4tLt]; simp [h4tLtHi]
      refine .guardTrue htest (.letLit (.letLit (.letLit (.letLit ?_))))
      rw [lit64_gen, lit64_gen, lit64_gen, lit64_gen]
      let e18 := (((envT.bind (base + 15) (word 1)).bind (base + 16) (word 2)).bind
        (base + 17) (word 3)).bind (base + 18) (word 4)
      have hi_18 : e18.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [e18, envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have hc1_18 : e18.lookup? (base + 15) = some (word 1) := by
        dsimp [e18]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi_18 hc1_18) (add64_h _ _ h) ?_
      rw [show UInt64.ofNat (4 * t) + 1 = UInt64.ofNat (4 * t + 1) from (UInt64.ofNat_add _ _).symm]
      let e19 := e18.bind (base + 19) (word (UInt64.ofNat (4 * t + 1)))
      have hi_19 : e19.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [e19]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hi_18
      have hc2_19 : e19.lookup? (base + 16) = some (word 2) := by
        dsimp [e19, e18]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi_19 hc2_19) (add64_h _ _ h) ?_
      rw [show UInt64.ofNat (4 * t) + 2 = UInt64.ofNat (4 * t + 2) by
        change UInt64.ofNat (4 * t) + UInt64.ofNat 2 = UInt64.ofNat (4 * t + 2)
        rw [← UInt64.ofNat_add]]
      let e20 := e19.bind (base + 20) (word (UInt64.ofNat (4 * t + 2)))
      have hi_20 : e20.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [e20]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hi_19
      have hc3_20 : e20.lookup? (base + 17) = some (word 3) := by
        dsimp [e20, e19, e18]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi_20 hc3_20) (add64_h _ _ h) ?_
      rw [show UInt64.ofNat (4 * t) + 3 = UInt64.ofNat (4 * t + 3) by
        change UInt64.ofNat (4 * t) + UInt64.ofNat 3 = UInt64.ofNat (4 * t + 3)
        rw [← UInt64.ofNat_add]]
      let e21 := e20.bind (base + 21) (word (UInt64.ofNat (4 * t + 3)))
      have hi_21 : e21.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [e21]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hi_20
      have hc4_21 : e21.lookup? (base + 18) = some (word 4) := by
        dsimp [e21, e20, e19, e18]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi_21 hc4_21) (add64_h _ _ h) ?_
      rw [show UInt64.ofNat (4 * t) + 4 = UInt64.ofNat (4 * (t + 1)) by
        change UInt64.ofNat (4 * t) + UInt64.ofNat 4 = UInt64.ofNat (4 * (t + 1))
        rw [← UInt64.ofNat_add]; congr 1]
      let e22 := e21.bind (base + 22) (word (UInt64.ofNat (4 * (t + 1))))
      have hi_22 : e22.lookup? (base + 10) = some (word (UInt64.ofNat (4 * t))) := by
        dsimp [e22]; rw [lookup_bind_ne_var _ _ (by omega)]; exact hi_21
      refine .letOp (mapM2 hi_22 hi_22) (mul64_h _ _ h) ?_
      let e23 := e22.bind (base + 23) (word (sqTerm (4 * t)))
      have hi1_23 : e23.lookup? (base + 19) = some (word (UInt64.ofNat (4 * t + 1))) := by
        dsimp [e23, e22, e21, e20]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi1_23 hi1_23) (mul64_h _ _ h) ?_
      let e24 := e23.bind (base + 24) (word (sqTerm (4 * t + 1)))
      have hi2_24 : e24.lookup? (base + 20) = some (word (UInt64.ofNat (4 * t + 2))) := by
        dsimp [e24, e23, e22, e21]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi2_24 hi2_24) (mul64_h _ _ h) ?_
      let e25 := e24.bind (base + 25) (word (sqTerm (4 * t + 2)))
      have hi3_25 : e25.lookup? (base + 21) = some (word (UInt64.ofNat (4 * t + 3))) := by
        dsimp [e25, e24, e23, e22]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 hi3_25 hi3_25) (mul64_h _ _ h) ?_
      let e26 := e25.bind (base + 26) (word (sqTerm (4 * t + 3)))
      have ha0_26 : e26.lookup? (base + 11) = some (word a0v) := by
        dsimp [e26, e25, e24, e23, e22, e21, e20, e19, e18, envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have hsq0_26 : e26.lookup? (base + 23) = some (word (sqTerm (4 * t))) := by
        dsimp [e26, e25, e24]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 ha0_26 hsq0_26) (add64_h _ _ h) ?_
      let e27 := e26.bind (base + 27) (word (a0v + sqTerm (4 * t)))
      have ha1_27 : e27.lookup? (base + 12) = some (word a1v) := by
        dsimp [e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have hsq1_27 : e27.lookup? (base + 24) = some (word (sqTerm (4 * t + 1))) := by
        dsimp [e27, e26, e25]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 ha1_27 hsq1_27) (add64_h _ _ h) ?_
      let e28 := e27.bind (base + 28) (word (a1v + sqTerm (4 * t + 1)))
      have ha2_28 : e28.lookup? (base + 13) = some (word a2v) := by
        dsimp [e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, envT]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have hsq2_28 : e28.lookup? (base + 25) = some (word (sqTerm (4 * t + 2))) := by
        dsimp [e28, e27, e26]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 ha2_28 hsq2_28) (add64_h _ _ h) ?_
      let e29 := e28.bind (base + 29) (word (a2v + sqTerm (4 * t + 2)))
      have ha3_29 : e29.lookup? (base + 14) = some (word a3v) := by
        dsimp [e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact ha3L
      have hsq3_29 : e29.lookup? (base + 26) = some (word (sqTerm (4 * t + 3))) := by
        dsimp [e29, e28, e27]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      refine .letOp (mapM2 ha3_29 hsq3_29) (add64_h _ _ h) ?_
      let e30 := e29.bind (base + 30) (word (a3v + sqTerm (4 * t + 3)))
      have h22 : e30.lookup? (base + 22) = some (word (UInt64.ofNat (4 * (t + 1)))) := by
        dsimp [e30, e29, e28, e27, e26, e25, e24, e23]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have h27 : e30.lookup? (base + 27) = some (word (a0v + sqTerm (4 * t))) := by
        dsimp [e30, e29, e28]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have h28 : e30.lookup? (base + 28) = some (word (a1v + sqTerm (4 * t + 1))) := by
        dsimp [e30, e29]
        repeat (rw [lookup_bind_ne_var _ _ (by omega)])
        exact lookup_bind_self_var ..
      have h29 : e30.lookup? (base + 29) = some (word (a2v + sqTerm (4 * t + 2))) := by
        dsimp [e30]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
      have hjmp0A := mapM5 h22 h27 h28 h29 (lookup_bind_self_var ..)
      have hinvNext :
          ((a0v + sqTerm (4 * t)) + (a1v + sqTerm (4 * t + 1))) +
            ((a2v + sqTerm (4 * t + 2)) + (a3v + sqTerm (4 * t + 3))) =
            (List.range' 0 (4 * (t + 1))).foldl squareStep z := by
        rw [show 4 * (t + 1) = 4 * t + 4 by omega, range'_split 0 (4 * t) 4, Nat.zero_add,
            List.range'_succ, List.range'_succ, List.range'_succ, List.range'_succ, List.range'_zero,
            List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
            List.foldl_nil, ← hinv]
        exact u64_quad_reassoc a0v a1v a2v a3v
          (sqTerm (4 * t)) (sqTerm (4 * t + 1)) (sqTerm (4 * t + 2)) (sqTerm (4 * t + 3))
      exact .jmp hjmp0A rfl rfl (ih (t + 1) _ _ _ _ (by omega) hinvNext)
  refine .letLit (.letLit ?_)
  rw [lit64_gen, lit64_gen]
  let eInit := (cap.bind (base + 34) (word 0)).bind (base + 35) (word z)
  have h34 : eInit.lookup? (base + 34) = some (word 0) := by
    dsimp [eInit]; rw [lookup_bind_ne_var _ _ (by omega)]; exact lookup_bind_self_var ..
  exact .jmp (mapM5 h34 (lookup_bind_self_var ..) h34 h34 h34) rfl rfl
    (hmain 0 (n.toNat / 4) z 0 0 0 (by omega) (by simp))

/-- Runtime-parameterized 4-accumulator interleaved superscalar loop soundness. -/
theorem kWaySquareBodyParam4Sound (b : VarId) (n z : UInt64) :
    OmniEval {} [(b, word n)] [] {} (kWaySquareBodyParam4 b z)
      (returns ((List.range n.toNat).foldl squareStep z)) :=
  kWaySquareBodyParam4_omni {} b n z [(b, word n)] [] {} _
    (lookup_bind_self_var [] b (word n)) ⟨rfl, rfl⟩

/-- Closed `kWaySquareBody` soundness across all `1 ≤ K` (4-way interleaved accumulators for `4 ≤ K`,
2-way interleaved accumulators for `2 ≤ K < 4`, sequential fallback for `K = 1`). -/
theorem kWaySquareBodySound (K : Nat) (_hK : 1 ≤ K) (n z : UInt64) :
    Runs (kWaySquareBody K n z) (fusedMapReduce n z .square .u64Add) := by
  have heq : (List.range n.toNat).foldl squareStep z = fusedMapReduce n z .square .u64Add := by
    rw [← MapReduceFusionLaw, List.foldl_map]; rfl
  unfold kWaySquareBody
  split
  · apply OmniEval.letLit
    rw [lit64_gen]
    exact kWaySquareBodyParam4_omni {} 0 n z [(0, word n)] [] {} _
      (lookup_bind_self_var [] 0 (word n)) ⟨by rw [heq], rfl⟩
  · split
    · apply OmniEval.letLit
      rw [lit64_gen]
      exact kWaySquareBodyParam2_omni {} 0 n z [(0, word n)] [] {} _
        (lookup_bind_self_var [] 0 (word n)) ⟨by rw [heq], rfl⟩
    · exact sequentialSound n z

/-- Polymorphic `OmniEval` soundness of $O(\log n)$ `monoidBinPow` affine loop collapsing. -/
theorem affineCollapsedBody_omni (prog : ProgEnv) (hi a b init : UInt64)
    (env0 : VarEnv) (jps0 : JPEnv) (h : Heap) (Q : Val → Heap → Prop)
    (hQ : Q (word (Nat.repeat (evalAffine ⟨a, b⟩) hi.toNat init)) h) :
    OmniEval prog env0 jps0 h (affineCollapsedBody hi a b init) Q := by
  unfold affineCollapsedBody
  dsimp only
  let p := monoidBinPow AffineU64.comp ⟨1, 0⟩ ⟨a, b⟩ hi.toNat
  refine .letLit (.letLit ?_)
  rw [lit64_gen, lit64_gen]
  let e1 := (env0.bind 0 (word init)).bind 1 (word p.a)
  have h0 : e1.lookup? 0 = some (word init) := by
    dsimp [e1]; rw [lookup_bind_ne_var _ _ (by decide)]; exact lookup_bind_self_var ..
  refine .letOp (mapM2 (lookup_bind_self_var ..) h0) (mul64_h p.a init h) (.letLit ?_)
  rw [lit64_gen]
  let e3 := (e1.bind 2 (word (p.a * init))).bind 3 (word p.b)
  have h2 : e3.lookup? 2 = some (word (p.a * init)) := by
    dsimp [e3]; rw [lookup_bind_ne_var _ _ (by decide)]; exact lookup_bind_self_var ..
  refine .letOp (mapM2 h2 (lookup_bind_self_var ..)) (add64_h (p.a * init) p.b h) ?_
  have heval : p.a * init + p.b = Nat.repeat (evalAffine ⟨a, b⟩) hi.toNat init := by
    change evalAffine p init = _
    exact (affineLoop_eq_binPow ⟨a, b⟩ hi.toNat init).symm
  exact .ret (lookup_bind_self_var ..) rfl (by rwa [heval])

theorem affineCollapsedBodySound (hi a b init : UInt64) :
    Runs (affineCollapsedBody hi a b init) (Nat.repeat (evalAffine ⟨a, b⟩) hi.toNat init) :=
  affineCollapsedBody_omni {} hi a b init [] [] {} _ ⟨rfl, rfl⟩

theorem lowerChecked_kWay_preserves (df : Code) (facts : AlgebraicFacts) (h : HardwareProfile)
    (n z : UInt64) {k : Nat} (hleg : checkScheduleLegal (.fusedMapReduce n z .square .u64Add) facts (.kWay k) = true) :
    Preserves (.fusedMapReduce n z .square .u64Add)
      (lowerChecked df (.fusedMapReduce n z .square .u64Add) facts h (.kWay k)) := by
  have hk1 : 1 ≤ k := by
    simp only [checkScheduleLegal, Bool.and_eq_true, decide_eq_true_eq] at hleg
    exact hleg.1.1
  simp [lowerChecked, hleg, lowerSeqBody]
  exact ⟨_, rfl, kWaySquareBodySound k hk1 n z, trivial⟩

private def partialSum (d : ChunkDesc) : UInt64 :=
  ((rangeChunk (d.lo,d.hi)).map (ScalarFn1.square.eval ∘ UInt64.ofNat)).foldl ReduceOp.u64Add.eval 0

theorem workerSound (d : ChunkDesc) (hd : validChunk d = true) : Runs d.body (partialSum d) := by
  simp only [validChunk, Bool.and_eq_true, decide_eq_true_eq] at hd
  have lo : (UInt64.ofNat d.lo).toNat = d.lo := UInt64.toNat_ofNat_of_lt (by omega)
  have hi : (UInt64.ofNat d.hi).toNat = d.hi := UInt64.toNat_ofNat_of_lt hd.2
  have hb := squareBodySound (UInt64.ofNat d.lo) (UInt64.ofNat d.hi) 0 (by omega)
  rw [lo, hi] at hb
  rw [partialSum, List.foldl_map]
  exact hb

theorem multicoreSound (n z : UInt64) (w : Nat) (hw : 1 ≤ w)
    (ok : (descriptors n.toNat w).all validChunk = true) :
    Preserves (.fusedMapReduce n z .square .u64Add)
      (.multicore (squareBody 0 n z) z (descriptors n.toNat w)) := by
  have he := chunkedSound n z .square .u64Add 0 addLaw w hw
  refine ⟨_, he, ?_, partialSum, fun d hd => workerSound d (List.all_eq_true.mp ok d hd), ?_⟩
  · change Result.scalar _ = Result.scalar (fusedMapReduce n z .square .u64Add) at he
    rw [Result.scalar.inj he]
    exact sequentialSound n z
  · simp only [descriptors, chunked, List.map_map]
    rfl

theorem lowered_of_illegal (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (hillegal : checkScheduleLegal p facts s = false) :
    lowerChecked df p facts h s = .sequential (reify df (some p)) := by
  simp [lowerChecked, hillegal]

theorem lowerChecked_illegal_is_reify (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (hillegal : checkScheduleLegal p facts s = false) :
    loweredBody (lowerChecked df p facts h s) = reify df (some p) := by
  rw [lowered_of_illegal df p facts h s hillegal, loweredBody]

theorem lowerCheckedSound (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) :
    lowerChecked df p facts h s = .sequential (reify df (some p)) ∨
    Preserves p (lowerChecked df p facts h s) := by
  unfold lowerChecked
  dsimp only
  split
  · exact .inl rfl
  next legal =>
    split
    · rename_i n z f op
      cases f <;> cases op <;> try exact .inl rfl
      cases s <;> try exact .inl rfl
      · exact .inr (lowerChecked_seq_preserves df facts h n z)
      · rename_i k
        have hleg : checkScheduleLegal (.fusedMapReduce n z .square .u64Add) facts (.kWay k) = true := by
          simpa using legal
        exact .inr ⟨_, rfl, kWaySquareBodySound k (by
          simp only [checkScheduleLegal, Bool.and_eq_true, decide_eq_true_eq] at hleg
          exact hleg.1.1) n z, trivial⟩
      · rename_i w
        simp only [checkScheduleLegal, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at legal
        simp only [lowerSeqBody]
        split
        · next ok => exact .inr (multicoreSound n z w legal.1.1 (Bool.and_eq_true_iff.mp ok).2)
        · exact .inl rfl
    · exact .inl rfl

theorem scalar_profile_no_vector (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (requested : Nat) (hscalar : h.simdLanes ≤ 1) :
    emitsVector (lowerSimd df p facts h requested) = false := by
  have no : lanesAgree h requested (squareSize p) = false := by
    simp [lanesAgree]
    omega
  simp [lowerSimd, specialize, no, emitsVector]

theorem mutant_lane_rejected_at_size (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (hdisagree : lanesAgree h requested (squareSize p) = false) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  simp [specialize, hdisagree]

theorem specializeSoundAtSize (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) ∨
    (checkScheduleLegal p facts s = true ∧ lanesAgree h requested (squareSize p) = true ∧
      Preserves p (specialize df p facts h s requested route)) := by
  unfold specialize
  dsimp only
  split
  next ok =>
    simp only [Bool.and_eq_true] at ok
    have hw := ok.1.2
    simp only [lanesAgree, Bool.and_eq_true, beq_iff_eq] at hw
    have eq := hw.1.2
    subst requested
    split
    · rename_i n z
      refine .inr ⟨ok.1.1.1, ok.1.2, fusedMapReduce n z .square .u64Add, rfl, ?_, ?_⟩
      · exact sequentialSound n z
      · change VectorLoop.eval _ = _
        rw [VectorLoop.eval, vectorSound n z route ok.2, List.foldl_map]
        rfl
    · exact .inl rfl
  · exact .inl rfl

open LeanNative.Backend.SimdChoose

theorem lanesAgreeAtSize_iff (h : HardwareProfile) (requested : Nat) (n : Nat) :
    lanesAgree h requested n = true ↔
      requested = chosenWidth h n ∧
      payoffThreshold ≤ expectedPayoff (n / 4) requested ∧
      requested = 4 ∧ requested ≤ h.simdLanes := by
  simp [lanesAgree, and_assoc]

theorem payoffPrefix_eq (n : Nat) : payoffPrefix n = min (n / 4 + 1) 2 := by
  unfold payoffPrefix
  cases n / 4 with
  | zero => rw [chooseLanes]; rfl
  | succ k =>
    rw [chooseLanes, ite_eq_right (by omega), ite_eq_right (by decide), chooseLanes]
    split
    · omega
    · rw [ite_eq_left (by decide)]
      omega

theorem chosenWidth_iff (h : HardwareProfile) (n : Nat) :
    chosenWidth h n = 4 ↔
      4 ≤ h.simdLanes ∧ payoffThreshold ≤ expectedPayoff (n / 4) 4 := by
  simp [chosenWidth, payoffPrefix_eq, payoffThreshold, expectedPayoff]
  omega

/-- A profitable shape also passes the profile-only query. -/
theorem lanesAgree_profile (h : HardwareProfile) (requested n : Nat)
    (ok : lanesAgree h requested n = true) : lanesAgree h requested = true := by
  obtain ⟨_, _, rfl, wide⟩ := (lanesAgreeAtSize_iff h requested n).mp ok
  exact (lanesAgreeAtSize_iff h 4 8).mpr
    ⟨((chosenWidth_iff h 8).mpr ⟨wide, by decide⟩).symm, by decide, rfl, wide⟩

theorem lanesAgree_iff (h : HardwareProfile) (requested : Nat) :
    lanesAgree h requested = true ↔
      requested = chosenWidth h ∧
      expectedPayoff (min h.simdLanes 4) requested =
        expectedPayoff (min h.simdLanes 4) (min h.simdLanes 4) ∧
      requested = 4 ∧ requested ≤ h.simdLanes := by
  rw [lanesAgreeAtSize_iff]
  constructor
  · rintro ⟨eq, _, rfl, wide⟩
    exact ⟨eq, by rw [Nat.min_eq_right wide], rfl, wide⟩
  · rintro ⟨eq, _, rfl, wide⟩
    exact ⟨eq, by decide, rfl, wide⟩

theorem mutant_lane_rejected (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (hdisagree : lanesAgree h requested = false) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  apply mutant_lane_rejected_at_size
  cases ok : lanesAgree h requested (squareSize p) with
  | false => rfl
  | true =>
    have yes := lanesAgree_profile h requested _ ok
    rw [hdisagree] at yes
    contradiction

theorem specializeSound (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) ∨
    (checkScheduleLegal p facts s = true ∧ lanesAgree h requested = true ∧
      Preserves p (specialize df p facts h s requested route)) := by
  exact (specializeSoundAtSize df p facts h s requested route).imp_right fun ok =>
    ⟨ok.1, lanesAgree_profile h requested _ ok.2.1, ok.2.2⟩

theorem chosenPayoff (h : HardwareProfile) (n : Nat) (ok : chosenWidth h n = 4) :
    payoffPrefix n ≤ n / 4 ∧ payoffThreshold ≤ expectedPayoff (payoffPrefix n) 4 ∧
    ∀ k < payoffPrefix n, expectedPayoff k 4 < payoffThreshold := by
  rw [chosenWidth_iff] at ok
  simp only [payoffPrefix_eq, payoffThreshold, expectedPayoff] at *
  refine ⟨by omega, by omega, fun k hk => by omega⟩

theorem wrongWidth_rejected (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (bad : requested ≠ chosenWidth h (squareSize p)) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  apply mutant_lane_rejected_at_size
  simp [lanesAgree, bad]

/-- Even a legal four-lane proposal with a valid route cannot override payoff. -/
theorem unprofitable_rejected (df : Code) (facts : AlgebraicFacts) (h : HardwareProfile)
    (n z : UInt64) (bad : expectedPayoff (n.toNat / 4) 4 < payoffThreshold) :
    let p := DataflowPlan.fusedMapReduce n z .square .u64Add
    lowerSimd df p facts h 4 = .sequential (reify df (some p)) := by
  intro p
  apply mutant_lane_rejected_at_size
  simp [lanesAgree, p, squareSize, Nat.not_le.mpr bad]

theorem chooseLanes_at_cap (thr lanes : Nat) :
    chooseLanes lanes thr lanes lanes = lanes := by
  unfold chooseLanes
  simp

theorem reify_fallback_body (df : Code) (p : DataflowPlan) :
    loweredBody (.sequential (reify df (some p))) = df := rfl

theorem specialize_illegal (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (bad : checkScheduleLegal p facts s = false) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  simp [specialize, bad]

/-- The vector case is reachable when full blocks cover the payoff threshold. -/
theorem lowerSimd_preserves (df : Code) (facts : AlgebraicFacts)
    (h : HardwareProfile) (wide : 4 ≤ h.simdLanes) (n z : UInt64)
    (paid : payoffThreshold ≤ expectedPayoff (n.toNat / 4) 4) :
    let p := DataflowPlan.fusedMapReduce n z .square .u64Add
    emitsVector (lowerSimd df p facts h 4) = true ∧ Preserves p (lowerSimd df p facts h 4) := by
  intro p
  have lanes : lanesAgree h 4 (squareSize p) = true := by
    exact (lanesAgreeAtSize_iff h 4 (squareSize p)).mpr
      ⟨((chosenWidth_iff h _).mpr ⟨wide, paid⟩).symm, paid, rfl, wide⟩
  have emit : emitsVector (lowerSimd df p facts h 4) = true := by
    simp only [lowerSimd, specialize, p, checkScheduleLegal, lanes]
    rfl
  refine ⟨emit, ?_⟩
  rcases specializeSoundAtSize df p facts h .seq 4 identityRoute with fallback | ok
  · unfold lowerSimd at emit
    rw [fallback] at emit
    contradiction
  · exact ok.2.2

end LeanNative.Dataflow
