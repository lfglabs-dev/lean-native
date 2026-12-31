import LeanNative.Transform.KWayLoopReassoc
import LeanNative.Proofs.Dataflow.LowerProofs
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.Wave12KWayCountdown
import LeanNative.Proofs.Passes.Wave12KWayArrayFold
import LeanNative.Proofs.Par.ParCheck

/-!
# Soundness of `KWayLoopReassoc` (`LeanNative.Proofs.Passes.KWayLoopReassocProofs`)

Proves `kwayLoopReassoc_passSound`: `KWayLoopReassoc.runModule` is `PassSound ext Adm (fun _ => True)`
for every external oracle `ext` and admission `Adm`:
1. `squareBodyParam bound init ⟶ kWaySquareBodyParam4 bound init` (`squareBodyParam_refine`);
2. `squareBody 0 hi init ⟶ kWaySquareBody 4 hi init` (`squareBodyClosed_refine`);
3. `affineLoopBody hi a b init ⟶ affineCollapsedBody hi a b init` (`affineLoopClosed_refine`).
-/

namespace LeanNative.Proofs.Passes.KWayLoopReassocProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Dataflow
open LeanNative.Transform
open LeanNative.Transform.KWayLoopReassoc
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Wave12KWayCountdown
open LeanNative.Proofs.Passes.Wave12KWayArrayFold
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem eval_lit64 (x : UInt64) : evalLit (.word .i64 x.toBitVec) = word x := by
  simp [evalLit, word]

private theorem lookup_ne {env : VarEnv} {x y : Nat} {v : Val} (h : x ≠ y) :
    (env.bind y v).lookup? x = env.lookup? x := by
  rw [lookup_bind]; simp [h]

private theorem lookup_self (env : VarEnv) (x : VarId) (v : Val) :
    (env.bind x v).lookup? x = some v := by
  rw [lookup_bind]; simp

private theorem toNat_u64_ofNat {k : Nat} (hk : k < UInt64.size) :
    (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt hk

private theorem mapM2 {env : VarEnv} {x1 x2 : VarId} {v1 v2 : Val}
    (h1 : env.lookup? x1 = some v1) (h2 : env.lookup? x2 = some v2) :
    [x1, x2].mapM env.lookup? = some [v1, v2] := by
  simp [List.mapM_cons, List.mapM_nil, h1, h2]

private theorem eval_add64 (x y : UInt64) (h : Heap) :
    evalPrimOp (.add .i64) [word x, word y] h = some (word (x + y)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec + y.toBitVec))) = _
  rw [clamp64]; rfl

private theorem eval_mul64 (x y : UInt64) (h : Heap) :
    evalPrimOp (.mul .i64) [word x, word y] h = some (word (x * y)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec * y.toBitVec))) = _
  rw [clamp64]; rfl

/-! ## 1. Forward extraction & refinement for `squareBodyParam bound init` -/

private def paramLoopParams (bound : VarId) : List Param :=
  [⟨bound + 1, "i", .scalar .i64, false⟩, ⟨bound + 1 + 1, "acc", .scalar .i64, false⟩]

private def paramLoopBody (bound : VarId) : Code :=
  let base := bound + 1
  .guard (.wordUlt .i64 base bound)
    (.letOp (base + 2) (.scalar .i64) (.mul .i64) [base, base] <|
     .letOp (base + 3) (.scalar .i64) (.add .i64) [base + 1, base + 2] <|
     litWord (base + 4) 1 <|
     .letOp (base + 5) (.scalar .i64) (.add .i64) [base, base + 4] (.jmp 0 [base + 5, base + 3]))
    (.ret (base + 1))

private theorem extract_bound_word {env : VarEnv} {i bound : VarId} {h : Heap} {b : Bool}
    {vi : UInt64} (hi : env.lookup? i = some (word vi))
    (hg : evalGuard (.wordUlt .i64 i bound) env h = some b) :
    ∃ n : UInt64, env.lookup? bound = some (word n) := by
  simp only [evalGuard, hi, Option.bind_eq_bind, Option.bind_some] at hg
  cases hbv : env.lookup? bound with
  | none => simp [hbv] at hg
  | some vb =>
    rw [hbv] at hg
    cases vb with
    | word s bits =>
      cases s <;> try simp [word] at hg
      exact ⟨UInt64.ofBitVec bits, rfl⟩
    | ptr _ | imm _ | unit => simp [word] at hg

private theorem paramLoop_fwd {prog : ProgEnv} {bound : VarId} {n : UInt64}
    {capEnv : VarEnv} {capJps : JPEnv} (hcap : capEnv.lookup? bound = some (word n)) :
    let jps1 := JPEntry.mk 0 (paramLoopParams bound) capEnv capJps (paramLoopBody bound) ::
      capJps.filter (·.id != 0)
    ∀ (len i : Nat) (acc : UInt64) {h : Heap} {Q : Val → Heap → Prop},
      i + len = n.toNat →
      OmniEval prog ((capEnv.bind (bound + 1) (word (UInt64.ofNat i))).bind (bound + 1 + 1) (word acc))
        jps1 h (paramLoopBody bound) Q →
      Q (word ((List.range' i len).foldl squareStep acc)) h := by
  intro jps1 len
  induction len with
  | zero =>
    intro i acc h Q hsum hEv
    let envI := (capEnv.bind (bound + 1) (word (UInt64.ofNat i))).bind (bound + 1 + 1) (word acc)
    change OmniEval prog envI jps1 h (paramLoopBody bound) Q at hEv
    have hiEq : i = n.toNat := by omega
    have hnSz : n.toNat < UInt64.size := n.toNat_lt_size
    have hiLt : i < UInt64.size := by omega
    have hiL : envI.lookup? (bound + 1) = some (word (UInt64.ofNat i)) := by
      dsimp [envI]; rw [lookup_ne (by omega)]; exact lookup_self ..
    have hbL : envI.lookup? bound = some (word n) := by
      dsimp [envI]; rw [lookup_ne (by omega), lookup_ne (by omega)]; exact hcap
    have haccL : envI.lookup? (bound + 1 + 1) = some (word acc) := lookup_self ..
    have htest : evalGuard (.wordUlt .i64 (bound + 1) bound) envI h = some false := by
      simp only [evalGuard, hiL, hbL, word, clamp64]
      change some (decide ((UInt64.ofNat i).toNat < n.toNat)) = some false
      rw [toNat_u64_ofNat hiLt]; simp [hiEq]
    cases hEv with
    | guardTrue hg _ => rw [htest] at hg; cases hg
    | guardFalse _ hRet =>
      cases hRet with
      | ret hl _ hQ => rw [haccL] at hl; cases hl; simpa using hQ
  | succ rem ih =>
    intro i acc h Q hsum hEv
    let envI := (capEnv.bind (bound + 1) (word (UInt64.ofNat i))).bind (bound + 1 + 1) (word acc)
    change OmniEval prog envI jps1 h (paramLoopBody bound) Q at hEv
    have hnSz : n.toNat < UInt64.size := n.toNat_lt_size
    have hiLt : i < UInt64.size := by omega
    have hiL : envI.lookup? (bound + 1) = some (word (UInt64.ofNat i)) := by
      dsimp [envI]; rw [lookup_ne (by omega)]; exact lookup_self ..
    have hbL : envI.lookup? bound = some (word n) := by
      dsimp [envI]; rw [lookup_ne (by omega), lookup_ne (by omega)]; exact hcap
    have haccL : envI.lookup? (bound + 1 + 1) = some (word acc) := lookup_self ..
    have htest : evalGuard (.wordUlt .i64 (bound + 1) bound) envI h = some true := by
      simp only [evalGuard, hiL, hbL, word, clamp64]
      change some (decide ((UInt64.ofNat i).toNat < n.toNat)) = some true
      rw [toNat_u64_ofNat hiLt]; simp; omega
    cases hEv with
    | guardFalse hg _ => rw [htest] at hg; cases hg
    | guardTrue _ h1 =>
      cases h1 with
      | letOp hm1 he1 h2 =>
        rw [mapM2 hiL hiL] at hm1; cases hm1
        rw [eval_mul64 _ _ h] at he1; cases he1
        let e2 := envI.bind (bound + 1 + 2) (word (UInt64.ofNat i * UInt64.ofNat i))
        change OmniEval prog e2 jps1 h _ Q at h2
        cases h2 with
        | letOp hm2 he2 h3 =>
          have hacc2 : e2.lookup? (bound + 1 + 1) = some (word acc) := by
            dsimp [e2]; rw [lookup_ne (by omega)]; exact haccL
          rw [mapM2 hacc2 (lookup_self ..)] at hm2; cases hm2
          rw [eval_add64 _ _ h] at he2; cases he2
          let e3 := e2.bind (bound + 1 + 3) (word (squareStep acc i))
          change OmniEval prog e3 jps1 h _ Q at h3
          cases h3 with
          | letLit h4 =>
            rw [eval_lit64] at h4
            let e4 := e3.bind (bound + 1 + 4) (word 1)
            change OmniEval prog e4 jps1 h _ Q at h4
            cases h4 with
            | letOp hm4 he4 h5 =>
              have hi4 : e4.lookup? (bound + 1) = some (word (UInt64.ofNat i)) := by
                dsimp [e4, e3, e2, envI]
                repeat (rw [lookup_ne (by omega)])
                exact lookup_self ..
              rw [mapM2 hi4 (lookup_self ..)] at hm4; cases hm4
              rw [eval_add64 _ _ h] at he4; cases he4
              have hi1 : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add i 1).symm
              rw [hi1] at h5
              let e5 := e4.bind (bound + 1 + 5) (word (UInt64.ofNat (i + 1)))
              change OmniEval prog e5 jps1 h _ Q at h5
              cases h5 with
              | jmp hjm hjf hjb hNext =>
                have hfind : jps1.find? (·.id == 0) =
                    some (.mk 0 (paramLoopParams bound) capEnv capJps (paramLoopBody bound)) := rfl
                rw [hfind] at hjf; cases hjf
                have h3L : e5.lookup? (bound + 1 + 3) = some (word (squareStep acc i)) := by
                  dsimp [e5, e4, e3]
                  repeat (rw [lookup_ne (by omega)])
                  exact lookup_self ..
                rw [mapM2 (lookup_self ..) h3L] at hjm; cases hjm
                simp only [bindParamList, paramLoopParams, Option.some.injEq] at hjb; subst hjb
                rw [List.range'_succ, List.foldl_cons]
                exact ih (i + 1) (squareStep acc i) (by omega) hNext

theorem squareBodyParam_refine {progR progO : ProgEnv} (bound : VarId) (init : UInt64)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR env jps h (squareBodyParam bound init) Q) :
    OmniEval progO env jps h (kWaySquareBodyParam4 bound init) Q := by
  unfold squareBodyParam at hEv
  cases hEv with
  | jp h1 =>
    let jps1 := JPEntry.mk 0 (paramLoopParams bound) env jps (paramLoopBody bound) :: jps.filter (·.id != 0)
    change OmniEval progR env jps1 h _ Q at h1
    cases h1 with
    | letLit h2 =>
      cases h2 with
      | letLit h3 =>
        rw [eval_lit64, eval_lit64] at h3
        let eInit := (env.bind (bound + 1 + 6) (word 0)).bind (bound + 1 + 7) (word init)
        change OmniEval progR eInit jps1 h _ Q at h3
        cases h3 with
        | jmp hjm hjf hjb hBody =>
          have hfind : jps1.find? (·.id == 0) =
              some (.mk 0 (paramLoopParams bound) env jps (paramLoopBody bound)) := rfl
          rw [hfind] at hjf; cases hjf
          have hlo : eInit.lookup? (bound + 1 + 6) = some (word 0) := by
            dsimp [eInit]; rw [lookup_ne (by omega)]; exact lookup_self ..
          rw [mapM2 hlo (lookup_self ..)] at hjm; cases hjm
          simp only [bindParamList, paramLoopParams, Option.some.injEq] at hjb; subst hjb
          have hi0 : ((env.bind (bound + 1) (word 0)).bind (bound + 1 + 1) (word init)).lookup? (bound + 1) =
              some (word 0) := by
            rw [lookup_ne (by omega)]; exact lookup_self ..
          have hboundN : ∃ n : UInt64, env.lookup? bound = some (word n) := by
            cases hBody with
            | guardTrue hg _ | guardFalse hg _ =>
              obtain ⟨n, hn⟩ := extract_bound_word hi0 hg
              rw [lookup_ne (by omega), lookup_ne (by omega)] at hn
              exact ⟨n, hn⟩
          obtain ⟨n, hn⟩ := hboundN
          have hQ := paramLoop_fwd hn n.toNat 0 init (Nat.zero_add _) hBody
          rw [← List.range_eq_range'] at hQ
          exact kWaySquareBodyParam4_omni progO bound n init env jps h Q hn hQ

/-! ## 2. Forward extraction & refinement for closed `squareBody 0 hi init` -/

private theorem closedSquareLoop_fwd {prog : ProgEnv} {hi : UInt64} {capEnv : VarEnv} {capJps : JPEnv} :
    let jps1 := JPEntry.mk 0 loopParams capEnv capJps (squareLoop hi) :: capJps.filter (·.id != 0)
    ∀ (len i : Nat) (acc : UInt64) {h : Heap} {Q : Val → Heap → Prop},
      i + len = hi.toNat →
      OmniEval prog ((capEnv.bind 0 (word (UInt64.ofNat i))).bind 1 (word acc))
        jps1 h (squareLoop hi) Q →
      Q (word ((List.range' i len).foldl squareStep acc)) h := by
  intro jps1 len
  induction len with
  | zero =>
    intro i acc h Q hsum hEv
    have hiEq : i = hi.toNat := by omega
    have hhiSz : hi.toNat < UInt64.size := hi.toNat_lt_size
    have hiLt : i < UInt64.size := by omega
    cases hEv with
    | letLit hG =>
      rw [eval_lit64] at hG
      let env2 := ((capEnv.bind 0 (word (UInt64.ofNat i))).bind 1 (word acc)).bind 2 (word hi)
      change OmniEval prog env2 jps1 h _ Q at hG
      have h0 : env2.lookup? 0 = some (word (UInt64.ofNat i)) := by
        dsimp [env2]; rw [lookup_ne (by decide), lookup_ne (by decide)]; exact lookup_self ..
      have h1 : env2.lookup? 1 = some (word acc) := by
        dsimp [env2]; rw [lookup_ne (by decide)]; exact lookup_self ..
      have h2 : env2.lookup? 2 = some (word hi) := lookup_self ..
      have htest : evalGuard (.wordUlt .i64 0 2) env2 h = some false := by
        simp only [evalGuard, h0, h2, word, clamp64]
        change some (decide ((UInt64.ofNat i).toNat < hi.toNat)) = some false
        rw [toNat_u64_ofNat hiLt]; simp [hiEq]
      cases hG with
      | guardTrue hg _ => rw [htest] at hg; cases hg
      | guardFalse _ hRet =>
        cases hRet with
        | ret hl _ hQ => rw [h1] at hl; cases hl; exact hQ
  | succ rem ih =>
    intro i acc h Q hsum hEv
    have hhiSz : hi.toNat < UInt64.size := hi.toNat_lt_size
    have hiLt : i < UInt64.size := by omega
    cases hEv with
    | letLit hG =>
      rw [eval_lit64] at hG
      let env2 := ((capEnv.bind 0 (word (UInt64.ofNat i))).bind 1 (word acc)).bind 2 (word hi)
      change OmniEval prog env2 jps1 h _ Q at hG
      have h0 : env2.lookup? 0 = some (word (UInt64.ofNat i)) := by
        dsimp [env2]; rw [lookup_ne (by decide), lookup_ne (by decide)]; exact lookup_self ..
      have h1 : env2.lookup? 1 = some (word acc) := by
        dsimp [env2]; rw [lookup_ne (by decide)]; exact lookup_self ..
      have h2 : env2.lookup? 2 = some (word hi) := lookup_self ..
      have htest : evalGuard (.wordUlt .i64 0 2) env2 h = some true := by
        simp only [evalGuard, h0, h2, word, clamp64]
        change some (decide ((UInt64.ofNat i).toNat < hi.toNat)) = some true
        rw [toNat_u64_ofNat hiLt]; simp; omega
      cases hG with
      | guardFalse hg _ => rw [htest] at hg; cases hg
      | guardTrue _ h3 =>
        cases h3 with
        | letOp hm3 he3 h4 =>
          rw [mapM2 h0 h0] at hm3; cases hm3
          rw [eval_mul64 _ _ h] at he3; cases he3
          let e3 := env2.bind 3 (word (UInt64.ofNat i * UInt64.ofNat i))
          change OmniEval prog e3 jps1 h _ Q at h4
          cases h4 with
          | letOp hm4 he4 h5 =>
            have h1' : e3.lookup? 1 = some (word acc) := by
              dsimp [e3]; rw [lookup_ne (by decide)]; exact h1
            rw [mapM2 h1' (lookup_self ..)] at hm4; cases hm4
            rw [eval_add64 _ _ h] at he4; cases he4
            let e4 := e3.bind 4 (word (squareStep acc i))
            change OmniEval prog e4 jps1 h _ Q at h5
            cases h5 with
            | letLit h6 =>
              rw [eval_lit64] at h6
              let e5 := e4.bind 5 (word 1)
              change OmniEval prog e5 jps1 h _ Q at h6
              cases h6 with
              | letOp hm6 he6 h7 =>
                have h0' : e5.lookup? 0 = some (word (UInt64.ofNat i)) := by
                  dsimp [e5, e4, e3]
                  repeat (rw [lookup_ne (by decide)])
                  exact h0
                rw [mapM2 h0' (lookup_self ..)] at hm6; cases hm6
                rw [eval_add64 _ _ h] at he6; cases he6
                have hi1 : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add i 1).symm
                rw [hi1] at h7
                let e6 := e5.bind 6 (word (UInt64.ofNat (i + 1)))
                change OmniEval prog e6 jps1 h _ Q at h7
                cases h7 with
                | jmp hjm hjf hjb hNext =>
                  have hfind : jps1.find? (·.id == 0) = some (.mk 0 loopParams capEnv capJps (squareLoop hi)) := rfl
                  rw [hfind] at hjf; cases hjf
                  have h4L : e6.lookup? 4 = some (word (squareStep acc i)) := by
                    dsimp [e6, e5, e4]
                    repeat (rw [lookup_ne (by decide)])
                    exact lookup_self ..
                  rw [mapM2 (lookup_self ..) h4L] at hjm; cases hjm
                  simp only [bindParamList, loopParams, Option.some.injEq] at hjb; subst hjb
                  rw [List.range'_succ, List.foldl_cons]
                  exact ih (i + 1) (squareStep acc i) (by omega) hNext

theorem squareBodyClosed_refine {progR progO : ProgEnv} (hi init : UInt64)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR env jps h (squareBody 0 hi init) Q) :
    OmniEval progO env jps h (kWaySquareBody 4 hi init) Q := by
  unfold squareBody at hEv
  cases hEv with
  | jp h1 =>
    let jps1 := JPEntry.mk 0 loopParams env jps (squareLoop hi) :: jps.filter (·.id != 0)
    change OmniEval progR env jps1 h _ Q at h1
    cases h1 with
    | letLit h2 =>
      cases h2 with
      | letLit h3 =>
        rw [eval_lit64, eval_lit64] at h3
        let eInit := (env.bind 7 (word 0)).bind 8 (word init)
        change OmniEval progR eInit jps1 h _ Q at h3
        cases h3 with
        | jmp hjm hjf hjb hBody =>
          have hfind : jps1.find? (·.id == 0) = some (.mk 0 loopParams env jps (squareLoop hi)) := rfl
          rw [hfind] at hjf; cases hjf
          have h7L : eInit.lookup? 7 = some (word 0) := by
            dsimp [eInit]; rw [lookup_ne (by decide)]; exact lookup_self ..
          rw [mapM2 h7L (lookup_self ..)] at hjm; cases hjm
          simp only [bindParamList, loopParams, Option.some.injEq] at hjb; subst hjb
          have hQ := closedSquareLoop_fwd hi.toNat 0 init (Nat.zero_add _) hBody
          rw [← List.range_eq_range'] at hQ
          unfold kWaySquareBody
          simp only [Nat.le_refl, ↓reduceIte]
          apply OmniEval.letLit
          simp only [evalLit, clamp64]
          exact kWaySquareBodyParam4_omni progO 0 hi init (env.bind 0 (word hi)) jps h Q
            (lookup_self env 0 (word hi)) hQ

/-! ## 3. Forward extraction & refinement for $O(\log n)$ `affineLoopBody hi a b init` -/

private def affineParams : List Param :=
  [⟨0, "i", .scalar .i64, false⟩, ⟨1, "v", .scalar .i64, false⟩]

private theorem repeat_evalAffine_succ (f : AffineU64) :
    ∀ (k : Nat) (v : UInt64),
      Nat.repeat (evalAffine f) (k + 1) v = Nat.repeat (evalAffine f) k (evalAffine f v)
  | 0, _ => rfl
  | k + 1, v => by
    show evalAffine f (Nat.repeat (evalAffine f) (k + 1) v) =
      evalAffine f (Nat.repeat (evalAffine f) k (evalAffine f v))
    rw [repeat_evalAffine_succ f k v]

private theorem affineLoop_fwd {prog : ProgEnv} {hi a b : UInt64} {capEnv : VarEnv} {capJps : JPEnv} :
    let jps1 := JPEntry.mk 0 affineParams capEnv capJps (affineLoopStep hi a b) :: capJps.filter (·.id != 0)
    ∀ (len i : Nat) (v : UInt64) {h : Heap} {Q : Val → Heap → Prop},
      i + len = hi.toNat →
      OmniEval prog ((capEnv.bind 0 (word (UInt64.ofNat i))).bind 1 (word v))
        jps1 h (affineLoopStep hi a b) Q →
      Q (word (Nat.repeat (evalAffine ⟨a, b⟩) len v)) h := by
  intro jps1 len
  induction len with
  | zero =>
    intro i v h Q hsum hEv
    have hiEq : i = hi.toNat := by omega
    have hhiSz : hi.toNat < UInt64.size := hi.toNat_lt_size
    have hiLt : i < UInt64.size := by omega
    cases hEv with
    | letLit hG =>
      rw [eval_lit64] at hG
      let env2 := ((capEnv.bind 0 (word (UInt64.ofNat i))).bind 1 (word v)).bind 2 (word hi)
      change OmniEval prog env2 jps1 h _ Q at hG
      have h0 : env2.lookup? 0 = some (word (UInt64.ofNat i)) := by
        dsimp [env2]; rw [lookup_ne (by decide), lookup_ne (by decide)]; exact lookup_self ..
      have h1 : env2.lookup? 1 = some (word v) := by
        dsimp [env2]; rw [lookup_ne (by decide)]; exact lookup_self ..
      have h2 : env2.lookup? 2 = some (word hi) := lookup_self ..
      have htest : evalGuard (.wordUlt .i64 0 2) env2 h = some false := by
        simp only [evalGuard, h0, h2, word, clamp64]
        change some (decide ((UInt64.ofNat i).toNat < hi.toNat)) = some false
        rw [toNat_u64_ofNat hiLt]; simp [hiEq]
      cases hG with
      | guardTrue hg _ => rw [htest] at hg; cases hg
      | guardFalse _ hRet =>
        cases hRet with
        | ret hl _ hQ => rw [h1] at hl; cases hl; exact hQ
  | succ rem ih =>
    intro i v h Q hsum hEv
    have hhiSz : hi.toNat < UInt64.size := hi.toNat_lt_size
    have hiLt : i < UInt64.size := by omega
    cases hEv with
    | letLit hG =>
      rw [eval_lit64] at hG
      let env2 := ((capEnv.bind 0 (word (UInt64.ofNat i))).bind 1 (word v)).bind 2 (word hi)
      change OmniEval prog env2 jps1 h _ Q at hG
      have h0 : env2.lookup? 0 = some (word (UInt64.ofNat i)) := by
        dsimp [env2]; rw [lookup_ne (by decide), lookup_ne (by decide)]; exact lookup_self ..
      have h1 : env2.lookup? 1 = some (word v) := by
        dsimp [env2]; rw [lookup_ne (by decide)]; exact lookup_self ..
      have h2 : env2.lookup? 2 = some (word hi) := lookup_self ..
      have htest : evalGuard (.wordUlt .i64 0 2) env2 h = some true := by
        simp only [evalGuard, h0, h2, word, clamp64]
        change some (decide ((UInt64.ofNat i).toNat < hi.toNat)) = some true
        rw [toNat_u64_ofNat hiLt]; simp; omega
      cases hG with
      | guardFalse hg _ => rw [htest] at hg; cases hg
      | guardTrue _ h3 =>
        cases h3 with
        | letLit h4 =>
          rw [eval_lit64] at h4
          let e3 := env2.bind 3 (word a)
          change OmniEval prog e3 jps1 h _ Q at h4
          cases h4 with
          | letOp hm4 he4 h5 =>
            have h1' : e3.lookup? 1 = some (word v) := by
              dsimp [e3]; rw [lookup_ne (by decide)]; exact h1
            rw [mapM2 (lookup_self ..) h1'] at hm4; cases hm4
            rw [eval_mul64 _ _ h] at he4; cases he4
            let e4 := e3.bind 4 (word (a * v))
            change OmniEval prog e4 jps1 h _ Q at h5
            cases h5 with
            | letLit h6 =>
              rw [eval_lit64] at h6
              let e5 := e4.bind 5 (word b)
              change OmniEval prog e5 jps1 h _ Q at h6
              cases h6 with
              | letOp hm6 he6 h7 =>
                have h4' : e5.lookup? 4 = some (word (a * v)) := by
                  dsimp [e5, e4]; rw [lookup_ne (by decide)]; exact lookup_self ..
                rw [mapM2 h4' (lookup_self ..)] at hm6; cases hm6
                rw [eval_add64 _ _ h] at he6; cases he6
                let e6 := e5.bind 6 (word (evalAffine ⟨a, b⟩ v))
                change OmniEval prog e6 jps1 h _ Q at h7
                cases h7 with
                | letLit h8 =>
                  rw [eval_lit64] at h8
                  let e7 := e6.bind 7 (word 1)
                  change OmniEval prog e7 jps1 h _ Q at h8
                  cases h8 with
                  | letOp hm8 he8 h9 =>
                    have h0' : e7.lookup? 0 = some (word (UInt64.ofNat i)) := by
                      dsimp [e7, e6, e5, e4, e3]
                      repeat (rw [lookup_ne (by decide)])
                      exact h0
                    rw [mapM2 h0' (lookup_self ..)] at hm8; cases hm8
                    rw [eval_add64 _ _ h] at he8; cases he8
                    have hi1 : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add i 1).symm
                    rw [hi1] at h9
                    let e8 := e7.bind 8 (word (UInt64.ofNat (i + 1)))
                    change OmniEval prog e8 jps1 h _ Q at h9
                    cases h9 with
                    | jmp hjm hjf hjb hNext =>
                      have hfind : jps1.find? (·.id == 0) =
                          some (.mk 0 affineParams capEnv capJps (affineLoopStep hi a b)) := rfl
                      rw [hfind] at hjf; cases hjf
                      have h6L : e8.lookup? 6 = some (word (evalAffine ⟨a, b⟩ v)) := by
                        dsimp [e8, e7, e6]
                        repeat (rw [lookup_ne (by decide)])
                        exact lookup_self ..
                      rw [mapM2 (lookup_self ..) h6L] at hjm; cases hjm
                      simp only [bindParamList, affineParams, Option.some.injEq] at hjb; subst hjb
                      rw [repeat_evalAffine_succ ⟨a, b⟩ rem v]
                      exact ih (i + 1) (evalAffine ⟨a, b⟩ v) (by omega) hNext

theorem affineLoopClosed_refine {progR progO : ProgEnv} (hi a b init : UInt64)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR env jps h (affineLoopBody hi a b init) Q) :
    OmniEval progO env jps h (affineCollapsedBody hi a b init) Q := by
  unfold affineLoopBody at hEv
  cases hEv with
  | jp h1 =>
    let jps1 := JPEntry.mk 0 affineParams env jps (affineLoopStep hi a b) :: jps.filter (·.id != 0)
    change OmniEval progR env jps1 h _ Q at h1
    cases h1 with
    | letLit h2 =>
      cases h2 with
      | letLit h3 =>
        rw [eval_lit64, eval_lit64] at h3
        let eInit := (env.bind 9 (word 0)).bind 10 (word init)
        change OmniEval progR eInit jps1 h _ Q at h3
        cases h3 with
        | jmp hjm hjf hjb hBody =>
          have hfind : jps1.find? (·.id == 0) =
              some (.mk 0 affineParams env jps (affineLoopStep hi a b)) := rfl
          rw [hfind] at hjf; cases hjf
          have h9L : eInit.lookup? 9 = some (word 0) := by
            dsimp [eInit]; rw [lookup_ne (by decide)]; exact lookup_self ..
          rw [mapM2 h9L (lookup_self ..)] at hjm; cases hjm
          simp only [bindParamList, affineParams, Option.some.injEq] at hjb; subst hjb
          have hQ := affineLoop_fwd hi.toNat 0 init (Nat.zero_add _) hBody
          exact affineCollapsedBody_omni progO hi a b init env jps h Q hQ

/-! ## 4. Recognizer Soundness & Whole-Module `PassSound` -/

theorem matchSquareBodyParam_eq {c : Code} {bound : VarId} {init : UInt64}
    (hm : matchSquareBodyParam? c = some (bound, init)) :
    c = squareBodyParam bound init := by
  unfold matchSquareBodyParam? at hm
  split at hm <;> try cases hm
  dsimp only at hm
  split at hm
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases hm
    exact Code.exactEq_sound _ _ hc.2
  · cases hm

theorem matchSquareBodyClosed_eq {c : Code} {hi init : UInt64}
    (hm : matchSquareBodyClosed? c = some (hi, init)) :
    c = squareBody 0 hi init := by
  unfold matchSquareBodyClosed? at hm
  split at hm <;> try cases hm
  dsimp only at hm
  split at hm
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases hm
    exact Code.exactEq_sound _ _ hc.2
  · cases hm

theorem matchAffineLoopClosed_eq {c : Code} {hi a b init : UInt64}
    (hm : matchAffineLoopClosed? c = some (hi, a, b, init)) :
    c = affineLoopBody hi a b init := by
  unfold matchAffineLoopClosed? at hm
  split at hm <;> try cases hm
  dsimp only at hm
  split at hm
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases hm
    exact Code.exactEq_sound _ _ hc.2
  · cases hm

private theorem runDecl_name (d : Decl) : (KWayLoopReassoc.runDecl d).name = d.name := by
  unfold KWayLoopReassoc.runDecl specializeDeclFull
  by_cases hc : isArrayFoldCandDecl d = true
  · simp only [hc, ↓reduceIte]
    cases matchArrayFoldDecl? d <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem runDecl_params (d : Decl) : (KWayLoopReassoc.runDecl d).params = d.params := by
  unfold KWayLoopReassoc.runDecl specializeDeclFull
  by_cases hc : isArrayFoldCandDecl d = true
  · simp only [hc, ↓reduceIte]
    cases matchArrayFoldDecl? d <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem findDecl_runModule {decls : List Decl} {fn : String} {d : Decl}
    (h : decls.find? (·.name == fn) = some d) :
    (decls.map KWayLoopReassoc.runDecl).find? (·.name == fn) = some (KWayLoopReassoc.runDecl d) := by
  induction decls with
  | nil => simp at h
  | cons hd tl ih =>
    have hname : (KWayLoopReassoc.runDecl hd).name = hd.name := runDecl_name hd
    simp only [List.find?_cons] at h
    simp only [List.map_cons, List.find?_cons, hname]
    cases hbeq : (hd.name == fn)
    · rw [hbeq] at h; exact ih h
    · rw [hbeq] at h; injection h with hEq; subst hEq; rfl

private theorem findDecl_runModule_none {decls : List Decl} {fn : String}
    (h : decls.find? (·.name == fn) = none) :
    (decls.map KWayLoopReassoc.runDecl).find? (·.name == fn) = none := by
  induction decls with
  | nil => rfl
  | cons hd tl ih =>
    have hname : (KWayLoopReassoc.runDecl hd).name = hd.name := runDecl_name hd
    simp only [List.find?_cons] at h
    simp only [List.map_cons, List.find?_cons, hname]
    cases hbeq : (hd.name == fn)
    · rw [hbeq] at h; exact ih h
    · rw [hbeq] at h; cases h

private theorem legacyTop_callbacks {progO : ProgEnv} {c : Code}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hEv : OmniEval progO env jps h c Q) :
    (∀ bound init, matchSquareBodyParam? c = some (bound, init) →
      OmniEval progO env jps h (kWaySquareBodyParam4 bound init) Q) ∧
    (∀ hi init, matchSquareBodyClosed? c = some (hi, init) →
      OmniEval progO env jps h (kWaySquareBody 4 hi init) Q) ∧
    (∀ hi a b init, matchAffineLoopClosed? c = some (hi, a, b, init) →
      OmniEval progO env jps h (affineCollapsedBody hi a b init) Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro bound init hm
    have hEq := matchSquareBodyParam_eq hm
    rw [hEq] at hEv
    exact squareBodyParam_refine (progR := progO) (progO := progO) bound init hEv
  · intro hi init hm
    have hEq := matchSquareBodyClosed_eq hm
    rw [hEq] at hEv
    exact squareBodyClosed_refine (progR := progO) (progO := progO) hi init hEv
  · intro hi a b init hm
    have hEq := matchAffineLoopClosed_eq hm
    rw [hEq] at hEv
    exact affineLoopClosed_refine (progR := progO) (progO := progO) hi a b init hEv

private theorem specializeCode_self {progO : ProgEnv} {c : Code}
    {env : VarEnv} {jps : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hEv : OmniEval progO env jps h c Q) :
    OmniEval progO env jps h (specializeCode c) Q := by
  unfold specializeCode
  exact walkCode_refine (fun hC => legacyTop_callbacks hC) hEv true (c.maxVar + 1) (c.maxJp + 1)

private theorem runDecl_dual_refine {progR progO : ProgEnv} (d : Decl)
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    {env : VarEnv} {h : Heap} {Q : Val → Heap → Prop}
    (hDual : OmniEvalDual progR progO env [] h d.body Q) :
    OmniEval progO env [] h (KWayLoopReassoc.runDecl d).body Q := by
  unfold KWayLoopReassoc.runDecl specializeDeclFull
  by_cases hc : isArrayFoldCandDecl d = true
  · simp only [hc, ↓reduceIte]
    cases hm : matchArrayFoldDecl? d with
    | some cert =>
      dsimp only
      exact arrayFold_refine hfindD hm rfl hDual
    | none =>
      dsimp only
      exact walkCode_refine (fun hC => legacyTop_callbacks hC)
        (omniEvalDual_to_progO hDual) true (d.maxVar + 1) (d.body.maxJp + 1)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact walkCode_refine (fun hC => legacyTop_callbacks hC)
      (omniEvalDual_to_progO hDual) true (d.maxVar + 1) (d.body.maxJp + 1)

/-- **Whole-Module `PassSound` for `KWayLoopReassoc.runModule`**:
    Refines every module under every external oracle `ext` and admission `Adm`. -/
theorem kwayLoopReassoc_passSound (ext : ExtOracle) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) KWayLoopReassoc.runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  intro fn d hfind
  refine ⟨KWayLoopReassoc.runDecl d, findDecl_runModule hfind, runDecl_params d, ?_⟩
  intro _ env h Q _ _ hEv
  have hfnEq : d.name = fn :=
    beq_iff_eq.mp (List.find?_some (p := fun x : Decl => x.name == fn) hfind)
  have hfindD : (progOf ext m).decls.find? (·.name == d.name) = some d := by
    dsimp [progOf]; rw [hfnEq]; exact hfind
  have hDual : OmniEvalDual (progOf ext m) (progOf ext (KWayLoopReassoc.runModule m))
      env [] h d.body Q := by
    refine omniEval_to_dual (progR := progOf ext m)
      (progO := progOf ext (KWayLoopReassoc.runModule m)) ?_ ?_ rfl hEv
    · intro fn1 d1 hf1
      have hfn1Eq : d1.name = fn1 :=
        beq_iff_eq.mp (List.find?_some (p := fun x : Decl => x.name == fn1) hf1)
      have hfindD1 : (progOf ext m).decls.find? (·.name == d1.name) = some d1 := by
        dsimp [progOf]; rw [hfn1Eq]; exact hf1
      exact ⟨KWayLoopReassoc.runDecl d1, findDecl_runModule hf1, runDecl_params d1,
        fun env1 h1 Q1 hD1 => runDecl_dual_refine d1 hfindD1 hD1⟩
    · intro fn1 hno1
      exact findDecl_runModule_none hno1
  exact runDecl_dual_refine d hfindD hDual

end LeanNative.Proofs.Passes.KWayLoopReassocProofs
