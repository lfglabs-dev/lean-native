/-!
# Phase-Opcode Bucket Coalescing & Drain Waves (`LeanNative.GPU.Meta.WarpBucketService`)

Self-contained model of phase-opcode coalescing (`whnf`, `isDefEq`, `discr32`,
`hostRpc`), warp drain waves, RPC ticket/reply matching, and multiset-preservation
theorems.
-/

namespace LeanNative.GPU.Meta.WarpBucketService

inductive YieldPhase where
  | whnf | isDefEq | discr32 | hostRpc
  deriving Repr, DecidableEq, Inhabited, BEq

inductive WarpExecStatus where
  | running
  | yielded (phase : YieldPhase)
  | haltOk
  | haltErr
  deriving Repr, DecidableEq, Inhabited, BEq

structure WarpLane where
  warpId  : UInt32
  status  : WarpExecStatus
  payload : UInt64 := 0
  resWord : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure PhaseBuckets where
  whnfQueue    : List UInt32 := []
  defEqQueue   : List UInt32 := []
  discr32Queue : List UInt32 := []
  rpcQueue     : List UInt32 := []
  deriving Repr, DecidableEq, Inhabited, BEq

structure WaveMetrics where
  whnfBatches    : Nat := 0
  defEqBatches   : Nat := 0
  discr32Batches : Nat := 0
  rpcFlushes     : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure RpcReply where
  warpId : UInt32
  word   : UInt64
  deriving Repr, DecidableEq, Inhabited, BEq

def PhaseBuckets.flatten (b : PhaseBuckets) : List UInt32 :=
  b.whnfQueue ++ b.defEqQueue ++ b.discr32Queue ++ b.rpcQueue

def PhaseBuckets.totalCount (b : PhaseBuckets) : Nat :=
  b.whnfQueue.length + b.defEqQueue.length + b.discr32Queue.length + b.rpcQueue.length

def yieldedWarpIds (lanes : List WarpLane) : List UInt32 :=
  match lanes with
  | [] => []
  | l :: rest =>
    match l.status with
    | .yielded _ => l.warpId :: yieldedWarpIds rest
    | .running | .haltOk | .haltErr => yieldedWarpIds rest

def countPhase (target : YieldPhase) (lanes : List WarpLane) : Nat :=
  match lanes with
  | [] => 0
  | l :: rest =>
    let here :=
      match l.status with
      | .yielded ph => if ph = target then 1 else 0
      | .running | .haltOk | .haltErr => 0
    here + countPhase target rest

def coalesceBuckets (lanes : List WarpLane) : PhaseBuckets :=
  match lanes with
  | [] => {}
  | l :: rest =>
    let b := coalesceBuckets rest
    match l.status with
    | .yielded .whnf => { b with whnfQueue := l.warpId :: b.whnfQueue }
    | .yielded .isDefEq => { b with defEqQueue := l.warpId :: b.defEqQueue }
    | .yielded .discr32 => { b with discr32Queue := l.warpId :: b.discr32Queue }
    | .yielded .hostRpc => { b with rpcQueue := l.warpId :: b.rpcQueue }
    | .running | .haltOk | .haltErr => b

def drainPhase (target : YieldPhase) (evalPhase : YieldPhase → UInt64 → UInt64)
    (lanes : List WarpLane) : List WarpLane :=
  match lanes with
  | [] => []
  | l :: rest =>
    let l' :=
      match l.status with
      | .yielded ph =>
        if ph = target then { l with status := .running, resWord := evalPhase ph l.payload }
        else l
      | .running | .haltOk | .haltErr => l
    l' :: drainPhase target evalPhase rest

def serviceWave (lanes : List WarpLane) (evalPhase : YieldPhase → UInt64 → UInt64)
    (m : WaveMetrics) : List WarpLane × PhaseBuckets × WaveMetrics :=
  let buckets := coalesceBuckets lanes
  let l1 := drainPhase .whnf evalPhase lanes
  let l2 := drainPhase .isDefEq evalPhase l1
  let l3 := drainPhase .discr32 evalPhase l2
  let l4 := drainPhase .hostRpc evalPhase l3
  let m' : WaveMetrics := {
    whnfBatches := m.whnfBatches + (if buckets.whnfQueue.isEmpty then 0 else 1)
    defEqBatches := m.defEqBatches + (if buckets.defEqQueue.isEmpty then 0 else 1)
    discr32Batches := m.discr32Batches + (if buckets.discr32Queue.isEmpty then 0 else 1)
    rpcFlushes := m.rpcFlushes + (if buckets.rpcQueue.isEmpty then 0 else 1) }
  (l4, buckets, m')

def takeMatchingReply (wid : UInt32) (replies : List RpcReply) : Option (RpcReply × List RpcReply) :=
  match replies with
  | [] => none
  | r :: rest =>
    if r.warpId == wid then
      some (r, rest)
    else
      match takeMatchingReply wid rest with
      | none => none
      | some (found, rest') => some (found, r :: rest')

def matchRpcAux (tickets : List UInt32) (replies : List RpcReply) : Except String (List RpcReply) :=
  match tickets with
  | [] => .ok []
  | wid :: rest =>
    match takeMatchingReply wid replies with
    | none => .error s!"missing RPC response for warp {wid}"
    | some (rep, rem) =>
      match matchRpcAux rest rem with
      | .error e => .error e
      | .ok tail => .ok (rep :: tail)

def matchRpcResponses (tickets : List UInt32) (replies : List RpcReply) : Except String (List RpcReply) :=
  if replies.length != tickets.length then
    .error s!"RPC response count mismatch: got {replies.length}, expected {tickets.length}"
  else
    matchRpcAux tickets replies

private theorem perm_middle3 (a b c d : List UInt32) (x : UInt32) :
    (a ++ (x :: b) ++ c ++ d).Perm (x :: (a ++ b ++ c ++ d)) := by
  have h1 : a ++ (x :: b) ++ c ++ d = a ++ x :: (b ++ c ++ d) := by simp [List.append_assoc]
  have h2 : a ++ b ++ c ++ d = a ++ (b ++ c ++ d) := by simp [List.append_assoc]
  rw [h1, h2]
  exact List.perm_middle

private theorem perm_middle4 (a b c d : List UInt32) (x : UInt32) :
    (a ++ b ++ (x :: c) ++ d).Perm (x :: (a ++ b ++ c ++ d)) := by
  have h1 : a ++ b ++ (x :: c) ++ d = (a ++ b) ++ x :: (c ++ d) := by simp [List.append_assoc]
  have h2 : a ++ b ++ c ++ d = (a ++ b) ++ (c ++ d) := by simp [List.append_assoc]
  rw [h1, h2]
  exact List.perm_middle

theorem coalesceBuckets_perm_yielded_ids (lanes : List WarpLane) :
    List.Perm (coalesceBuckets lanes).flatten (yieldedWarpIds lanes) ∧
    (coalesceBuckets lanes).totalCount = (yieldedWarpIds lanes).length := by
  induction lanes with
  | nil => simp [coalesceBuckets, PhaseBuckets.flatten, PhaseBuckets.totalCount, yieldedWarpIds]
  | cons l rest ih =>
    rcases ih with ⟨hperm, hlen⟩
    have hcons : List.Perm (l.warpId :: (coalesceBuckets rest).flatten) (l.warpId :: yieldedWarpIds rest) :=
      hperm.cons l.warpId
    cases hs : l.status with
    | running => simpa [coalesceBuckets, yieldedWarpIds, hs] using ⟨hperm, hlen⟩
    | haltOk => simpa [coalesceBuckets, yieldedWarpIds, hs] using ⟨hperm, hlen⟩
    | haltErr => simpa [coalesceBuckets, yieldedWarpIds, hs] using ⟨hperm, hlen⟩
    | yielded ph =>
      cases ph with
      | whnf =>
        refine ⟨by simpa [coalesceBuckets, PhaseBuckets.flatten, yieldedWarpIds, hs] using hcons, ?_⟩
        simp [coalesceBuckets, PhaseBuckets.totalCount, yieldedWarpIds, hs] at *; omega
      | isDefEq =>
        refine ⟨?_, ?_⟩
        · simp only [coalesceBuckets, PhaseBuckets.flatten, yieldedWarpIds, hs] at hcons ⊢
          exact List.Perm.trans (perm_middle3 _ _ _ _ l.warpId) hcons
        · simp [coalesceBuckets, PhaseBuckets.totalCount, yieldedWarpIds, hs] at *; omega
      | discr32 =>
        refine ⟨?_, ?_⟩
        · simp only [coalesceBuckets, PhaseBuckets.flatten, yieldedWarpIds, hs] at hcons ⊢
          exact List.Perm.trans (perm_middle4 _ _ _ _ l.warpId) hcons
        · simp [coalesceBuckets, PhaseBuckets.totalCount, yieldedWarpIds, hs] at *; omega
      | hostRpc =>
        refine ⟨?_, ?_⟩
        · simp only [coalesceBuckets, PhaseBuckets.flatten, yieldedWarpIds, hs] at hcons ⊢
          exact List.Perm.trans List.perm_middle hcons
        · simp [coalesceBuckets, PhaseBuckets.totalCount, yieldedWarpIds, hs] at *; omega

theorem drainPhase_clears_target_and_preserves_ids
    (target : YieldPhase) (evalPhase : YieldPhase → UInt64 → UInt64) (lanes : List WarpLane) :
    (drainPhase target evalPhase lanes).length = lanes.length ∧
    (drainPhase target evalPhase lanes).map (fun l => l.warpId) = lanes.map (fun l => l.warpId) ∧
    countPhase target (drainPhase target evalPhase lanes) = 0 ∧
    (∀ other, other ≠ target → countPhase other (drainPhase target evalPhase lanes) = countPhase other lanes) := by
  induction lanes with
  | nil => simp [drainPhase, countPhase]
  | cons l rest ih =>
    rcases ih with ⟨hlen, hids, hzero, hother⟩
    cases hs : l.status with
    | running =>
      refine ⟨by simp [drainPhase, hs, hlen], by simp [drainPhase, hs, hids],
        by simp [drainPhase, countPhase, hs, hzero], fun o ho => by simp [drainPhase, countPhase, hs, hother o ho]⟩
    | haltOk =>
      refine ⟨by simp [drainPhase, hs, hlen], by simp [drainPhase, hs, hids],
        by simp [drainPhase, countPhase, hs, hzero], fun o ho => by simp [drainPhase, countPhase, hs, hother o ho]⟩
    | haltErr =>
      refine ⟨by simp [drainPhase, hs, hlen], by simp [drainPhase, hs, hids],
        by simp [drainPhase, countPhase, hs, hzero], fun o ho => by simp [drainPhase, countPhase, hs, hother o ho]⟩
    | yielded ph =>
      by_cases heq : ph = target
      · subst heq
        simp only [drainPhase, countPhase, hs, ite_true, List.length_cons, List.map_cons]
        refine ⟨by omega, by simp [hids], by simp [hzero], ?_⟩
        intro other hne
        have hneq : ph ≠ other := Ne.symm hne
        simp [hneq, hother other hne]
      · simp only [drainPhase, countPhase, hs, heq, ite_false, List.length_cons, List.map_cons]
        refine ⟨by omega, by simp [hids], by simp [hzero], ?_⟩
        intro other hne
        simp [hother other hne]

private theorem yieldedWarpIds_eq_zero_of_all_phases (lanes : List WarpLane)
    (h1 : countPhase .whnf lanes = 0) (h2 : countPhase .isDefEq lanes = 0)
    (h3 : countPhase .discr32 lanes = 0) (h4 : countPhase .hostRpc lanes = 0) :
    yieldedWarpIds lanes = [] := by
  induction lanes with
  | nil => rfl
  | cons l rest ih =>
    cases hs : l.status with
    | running =>
      simp only [yieldedWarpIds, hs]
      exact ih (by simpa [countPhase, hs] using h1) (by simpa [countPhase, hs] using h2)
        (by simpa [countPhase, hs] using h3) (by simpa [countPhase, hs] using h4)
    | haltOk =>
      simp only [yieldedWarpIds, hs]
      exact ih (by simpa [countPhase, hs] using h1) (by simpa [countPhase, hs] using h2)
        (by simpa [countPhase, hs] using h3) (by simpa [countPhase, hs] using h4)
    | haltErr =>
      simp only [yieldedWarpIds, hs]
      exact ih (by simpa [countPhase, hs] using h1) (by simpa [countPhase, hs] using h2)
        (by simpa [countPhase, hs] using h3) (by simpa [countPhase, hs] using h4)
    | yielded ph =>
      cases ph with
      | whnf => simp [countPhase, hs] at h1
      | isDefEq => simp [countPhase, hs] at h2
      | discr32 => simp [countPhase, hs] at h3
      | hostRpc => simp [countPhase, hs] at h4

theorem serviceWave_drains_all_yielded_and_preserves_metrics
    (lanes : List WarpLane) (evalPhase : YieldPhase → UInt64 → UInt64) (m : WaveMetrics) :
    (serviceWave lanes evalPhase m).1.length = lanes.length ∧
    (serviceWave lanes evalPhase m).1.map (fun l => l.warpId) = lanes.map (fun l => l.warpId) ∧
    yieldedWarpIds (serviceWave lanes evalPhase m).1 = [] ∧
    (serviceWave lanes evalPhase m).2.2.whnfBatches =
      m.whnfBatches + (if (coalesceBuckets lanes).whnfQueue.isEmpty then 0 else 1) ∧
    (serviceWave lanes evalPhase m).2.2.defEqBatches =
      m.defEqBatches + (if (coalesceBuckets lanes).defEqQueue.isEmpty then 0 else 1) ∧
    (serviceWave lanes evalPhase m).2.2.discr32Batches =
      m.discr32Batches + (if (coalesceBuckets lanes).discr32Queue.isEmpty then 0 else 1) ∧
    (serviceWave lanes evalPhase m).2.2.rpcFlushes =
      m.rpcFlushes + (if (coalesceBuckets lanes).rpcQueue.isEmpty then 0 else 1) := by
  have d1 := drainPhase_clears_target_and_preserves_ids .whnf evalPhase lanes
  have d2 := drainPhase_clears_target_and_preserves_ids .isDefEq evalPhase (drainPhase .whnf evalPhase lanes)
  have d3 := drainPhase_clears_target_and_preserves_ids .discr32 evalPhase (drainPhase .isDefEq evalPhase (drainPhase .whnf evalPhase lanes))
  have d4 := drainPhase_clears_target_and_preserves_ids .hostRpc evalPhase (drainPhase .discr32 evalPhase (drainPhase .isDefEq evalPhase (drainPhase .whnf evalPhase lanes)))
  have hw : countPhase .whnf (serviceWave lanes evalPhase m).1 = 0 := by
    simp only [serviceWave]
    rw [d4.2.2.2 .whnf (by decide), d3.2.2.2 .whnf (by decide), d2.2.2.2 .whnf (by decide), d1.2.2.1]
  have hd : countPhase .isDefEq (serviceWave lanes evalPhase m).1 = 0 := by
    simp only [serviceWave]
    rw [d4.2.2.2 .isDefEq (by decide), d3.2.2.2 .isDefEq (by decide), d2.2.2.1]
  have hi : countPhase .discr32 (serviceWave lanes evalPhase m).1 = 0 := by
    simp only [serviceWave]
    rw [d4.2.2.2 .discr32 (by decide), d3.2.2.1]
  have hr : countPhase .hostRpc (serviceWave lanes evalPhase m).1 = 0 := by
    simp only [serviceWave]; exact d4.2.2.1
  refine ⟨?_, ?_, yieldedWarpIds_eq_zero_of_all_phases _ hw hd hi hr, rfl, rfl, rfl, rfl⟩
  · simp only [serviceWave]; omega
  · simp only [serviceWave]; rw [d4.2.1, d3.2.1, d2.2.1, d1.2.1]

private theorem takeMatchingReply_warpId (wid : UInt32) (replies : List RpcReply)
    (rep : RpcReply) (rem : List RpcReply) (ht : takeMatchingReply wid replies = some (rep, rem)) :
    rep.warpId = wid := by
  induction replies generalizing rem with
  | nil => simp [takeMatchingReply] at ht
  | cons r rs ih =>
    by_cases heq : r.warpId == wid
    · simp only [takeMatchingReply, heq, ite_true, Option.some.injEq, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, _⟩
      exact beq_iff_eq.mp heq
    · simp only [takeMatchingReply, heq, Bool.false_eq_true, ite_false] at ht
      cases hrec : takeMatchingReply wid rs with
      | none => simp [hrec] at ht
      | some p =>
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, _⟩
        exact ih p.2 hrec

theorem matchRpcResponses_preserves_ticket_ids
    (tickets : List UInt32) (replies matched : List RpcReply)
    (hok : matchRpcResponses tickets replies = .ok matched) :
    matched.map (fun r => r.warpId) = tickets := by
  cases hlen : (replies.length != tickets.length) with
  | true => simp [matchRpcResponses, hlen] at hok
  | false =>
    simp only [matchRpcResponses, hlen, Bool.false_eq_true, ite_false] at hok
    clear hlen
    induction tickets generalizing replies matched with
    | nil => simp [matchRpcAux] at hok; subst hok; rfl
    | cons wid rest ih =>
      simp only [matchRpcAux] at hok
      cases htake : takeMatchingReply wid replies with
      | none => simp [htake] at hok
      | some pair =>
        rcases pair with ⟨rep, rem⟩
        simp only [htake] at hok
        cases htail : matchRpcAux rest rem with
        | error e => simp [htail] at hok
        | ok tail =>
          simp only [htail, Except.ok.injEq] at hok
          subst hok
          simp [takeMatchingReply_warpId wid replies rep rem htake, ih rem tail htail]

end LeanNative.GPU.Meta.WarpBucketService
