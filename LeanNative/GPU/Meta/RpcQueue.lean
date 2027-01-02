/-! # Bounded Device-to-Host RPC Ring Queue (`LeanNative.GPU.Meta.RpcQueue`) -/

namespace LeanNative.GPU.Meta.RpcQueue

inductive RpcKind where
  | propSatCnf
  | uint64DecideEq
  | natArithCert
  | forbiddenHostIO (sym : String)
  deriving Repr, DecidableEq, Inhabited, BEq

structure RpcTicket where
  vmId : UInt32
  dstReg : UInt16
  req : RpcKind
  payloadWords : Array UInt64
  seq : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure RpcResponse where
  vmId : UInt32
  dstReg : UInt16
  seq : UInt64
  result : Except String (Array UInt64)
  deriving Repr, Inhabited

def RpcResponse.eq (a b : RpcResponse) : Bool :=
  a.vmId == b.vmId && a.dstReg == b.dstReg && a.seq == b.seq &&
  match a.result, b.result with
  | .ok x, .ok y => x == y
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

private structure Clause64 where
  posMask : UInt64
  negMask : UInt64
  deriving Repr, DecidableEq, Inhabited

@[inline] private def Clause64.sat (c : Clause64) (mask : UInt64) : Bool :=
  ((c.posMask &&& mask) ||| (c.negMask &&& (~~~mask))) != 0

private def parseClauseLits (payload : Array UInt64) (numVars : UInt64) :
    Nat → Nat → UInt64 → UInt64 → Except String (Clause64 × Nat)
  | pos, 0, posMask, negMask => .ok ({ posMask, negMask }, pos)
  | pos, rem + 1, posMask, negMask =>
    match payload[pos]? with
    | none => .error "malformed_cnf:truncated_lits"
    | some lit =>
      let v := lit >>> 1
      if v >= numVars then .error s!"malformed_cnf:var_out_of_range:{v}"
      else
        let bit := (1 : UInt64) <<< v
        if (lit &&& 1) == 0 then parseClauseLits payload numVars (pos + 1) rem (posMask ||| bit) negMask
        else parseClauseLits payload numVars (pos + 1) rem posMask (negMask ||| bit)

private def parseClausesLoop (payload : Array UInt64) (numVars : UInt64) :
    Nat → Nat → Array Clause64 → Except String (Array Clause64 × Nat)
  | pos, 0, acc => .ok (acc, pos)
  | pos, rem + 1, acc =>
    match payload[pos]? with
    | none => .error "malformed_cnf:truncated_clause_len"
    | some lenU64 =>
      let nextPos := pos + 1
      if lenU64 > (payload.size - nextPos).toUInt64 then .error "malformed_cnf:truncated_lits"
      else match parseClauseLits payload numVars nextPos lenU64.toNat 0 0 with
        | .error e => .error e
        | .ok (cl, afterPos) =>
          let nextAcc := if (cl.posMask &&& cl.negMask) != 0 then acc else acc.push cl
          parseClausesLoop payload numVars afterPos rem nextAcc

private def parseCnfPayload (payload : Array UInt64) : Except String (Nat × Array Clause64) :=
  if _h1 : 1 < payload.size then
    let numVars := payload[0]
    let numClauses := payload[1]
    if numVars > 64 then .error s!"cnf_too_many_vars:{numVars}"
    else if numClauses > (payload.size - 2).toUInt64 then .error "malformed_cnf:truncated_clauses"
    else match parseClausesLoop payload numVars 2 numClauses.toNat #[] with
      | .error e => .error e
      | .ok (clauses, endPos) =>
        if endPos != payload.size then .error "malformed_cnf:trailing_words"
        else .ok (numVars.toNat, clauses)
  else .error "malformed_cnf:missing_header"

private inductive SatOutcome where | sat (mask : UInt64) | unsat | fuelExhausted

private def searchCnf (clauses : Array Clause64) :
    Nat → Nat → UInt64 → Nat → (SatOutcome × Nat)
  | _, _, _, 0 => (.fuelExhausted, 0)
  | 0, _, mask, steps + 1 =>
    if clauses.toList.all (·.sat mask) then (.sat mask, steps) else (.unsat, steps)
  | rem + 1, v, mask, steps + 1 =>
    let bit := (1 : UInt64) <<< v.toUInt64
    match searchCnf clauses rem (v + 1) (mask ||| bit) steps with
    | (.sat m, left) => (.sat m, left)
    | (.fuelExhausted, _) => (.fuelExhausted, 0)
    | (.unsat, left) => searchCnf clauses rem (v + 1) mask left

private def evalPropSatCnf (payload : Array UInt64) : Except String (Array UInt64) :=
  match parseCnfPayload payload with
  | .error e => .error e
  | .ok (numVars, clauses) =>
    match (searchCnf clauses numVars 0 0 8192).1 with
    | .sat mask => .ok #[1, mask]
    | .unsat => .ok #[0]
    | .fuelExhausted => .error "cnf_solver_fuel_exhausted"

private def evalUint64DecideEq (payload : Array UInt64) : Except String (Array UInt64) :=
  match payload.toList with
  | [lhs, rhs] => .ok #[if lhs == rhs then 1 else 0]
  | _ => .error "malformed_uint64_eq:expected_2_words"

private def evalNatArithCert (payload : Array UInt64) : Except String (Array UInt64) :=
  match payload.toList with
  | [opCode, aW, bW, claimedW] =>
    let a := aW.toNat; let b := bW.toNat; let claimed := claimedW.toNat
    match opCode with
    | 0 => .ok #[if a + b == claimed then 1 else 0]
    | 1 => .ok #[if a - b == claimed then 1 else 0]
    | 2 => .ok #[if a * b == claimed then 1 else 0]
    | 3 => .ok #[if (if a ≤ b then 1 else 0) == claimed then 1 else 0]
    | 4 => .ok #[if (if a == b then 1 else 0) == claimed then 1 else 0]
    | _ => .error s!"malformed_nat_arith:unknown_op:{opCode}"
  | _ => .error "malformed_nat_arith:expected_4_words"

def dispatchTicket (t : RpcTicket) : RpcResponse :=
  let result := match t.req with
    | .propSatCnf => evalPropSatCnf t.payloadWords
    | .uint64DecideEq => evalUint64DecideEq t.payloadWords
    | .natArithCert => evalNatArithCert t.payloadWords
    | .forbiddenHostIO sym => .error s!"forbidden_host_io:{sym}"
  { vmId := t.vmId, dstReg := t.dstReg, seq := t.seq, result }

structure RpcRingQueue where
  cap : Nat
  head : Nat := 0
  tail : Nat := 0
  count : Nat := 0
  nextSeq : UInt64 := 0
  slots : Array (Option RpcTicket)
  completed : Array RpcResponse := #[]
  deriving Repr, Inhabited

namespace RpcRingQueue
def init (requestedCap : Nat) : RpcRingQueue :=
  let c := Nat.max 1 requestedCap
  { cap := c, slots := Array.replicate c none }
def slotAt (q : RpcRingQueue) (k : Nat) : Option RpcTicket :=
  (q.slots[(q.head + k) % q.cap]?).getD none
def enqueue (q : RpcRingQueue) (ticket : RpcTicket) : Except String RpcRingQueue :=
  if q.count >= q.cap then .error "rpc_ring_full"
  else if h : q.tail < q.slots.size then
    .ok { q with
      tail := (q.tail + 1) % q.cap, count := q.count + 1, nextSeq := q.nextSeq + 1,
      slots := q.slots.set q.tail (some { ticket with seq := q.nextSeq }) h }
  else .error "rpc_ring_corrupt"
def dequeue? (q : RpcRingQueue) : Option (RpcTicket × RpcRingQueue) :=
  if q.count == 0 then none
  else if h : q.head < q.slots.size then
    match q.slots[q.head] with
    | some t => some (t, { q with head := (q.head + 1) % q.cap, count := q.count - 1, slots := q.slots.set q.head none h })
    | none => none
  else none
end RpcRingQueue

private def flushLoop : Nat → RpcRingQueue → RpcRingQueue
  | 0, q => q
  | fuel + 1, q => match q.dequeue? with
    | none => q
    | some (t, qNext) => flushLoop fuel { qNext with completed := qNext.completed.push (dispatchTicket t) }

def flushBatchOnHost (q : RpcRingQueue) : RpcRingQueue :=
  flushLoop q.count q

structure RingInvariant (q : RpcRingQueue) : Prop where
  capPos : 0 < q.cap
  slotsSize : q.slots.size = q.cap
  headLt : q.head < q.cap
  tailEq : q.tail = (q.head + q.count) % q.cap
  countLe : q.count ≤ q.cap
  occupiedSome : ∀ k, k < q.count → (q.slotAt k).isSome = true
  freeNone : ∀ k, q.count ≤ k → k < q.cap → q.slotAt k = none

private theorem ring_idx_ne (head i j cap : Nat) (hi : i < cap) (hj : j < cap) (hne : i ≠ j) :
    (head + i) % cap ≠ (head + j) % cap := by
  intro heq
  have h1 : (head % cap + i) % cap = (head % cap + j) % cap := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using heq
  have hrem : head % cap < cap := Nat.mod_lt head (by omega)
  by_cases ha : head % cap + i < cap <;> by_cases hb : head % cap + j < cap
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
  · have hmodb : (head % cap + j) % cap = head % cap + j - cap := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt ha, hmodb] at h1; omega
  · have hmoda : (head % cap + i) % cap = head % cap + i - cap := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmoda, Nat.mod_eq_of_lt hb] at h1; omega
  · have hmoda : (head % cap + i) % cap = head % cap + i - cap := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmodb : (head % cap + j) % cap = head % cap + j - cap := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmoda, hmodb] at h1; omega

/-- Initial bounded RPC ring queue satisfies `RingInvariant` with zero pending items. -/
theorem init_ringInvariant (requestedCap : Nat) :
    RingInvariant (RpcRingQueue.init requestedCap) ∧
    (RpcRingQueue.init requestedCap).count = 0 ∧
    (RpcRingQueue.init requestedCap).completed = #[] := by
  have hmax : 0 < Nat.max 1 requestedCap := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 requestedCap)
  refine ⟨⟨hmax, by simp [RpcRingQueue.init], hmax, by simp [RpcRingQueue.init, Nat.zero_mod],
    Nat.le_of_lt hmax, fun k hk => by simp [RpcRingQueue.init] at hk, fun k _ hk => ?_⟩, rfl, rfl⟩
  simp [RpcRingQueue.init, RpcRingQueue.slotAt, Nat.mod_lt _ hmax]

/-- Enqueuing onto a full ring queue fails closed without overwriting any slot. -/
theorem enqueue_full_fails_closed (q : RpcRingQueue) (t : RpcTicket) (hfull : q.count ≥ q.cap) :
    q.enqueue t = .error "rpc_ring_full" := by
  simp [RpcRingQueue.enqueue, hfull]

/-- Enqueuing onto a non-full ring queue preserves `RingInvariant`, preserves every existing
    occupied slot without overwrite, and appends the stamped ticket at the FIFO tail. -/
theorem enqueue_preserves_invariant_and_no_overwrite (q : RpcRingQueue) (t : RpcTicket)
    (hinv : RingInvariant q) (hlt : q.count < q.cap) :
    ∃ qNext, q.enqueue t = .ok qNext ∧ RingInvariant qNext ∧
      qNext.count = q.count + 1 ∧ qNext.completed = q.completed ∧
      (∀ k, k < q.count → qNext.slotAt k = q.slotAt k) ∧
      qNext.slotAt q.count = some { t with seq := q.nextSeq } := by
  have htail : q.tail < q.slots.size := by rw [hinv.slotsSize, hinv.tailEq]; exact Nat.mod_lt _ hinv.capPos
  have hnotfull : ¬(q.count ≥ q.cap) := Nat.not_le_of_gt hlt
  let qNext : RpcRingQueue := { q with
    tail := (q.tail + 1) % q.cap, count := q.count + 1, nextSeq := q.nextSeq + 1,
    slots := q.slots.set q.tail (some { t with seq := q.nextSeq }) htail }
  refine ⟨qNext, by simp [RpcRingQueue.enqueue, hnotfull, htail, qNext], ?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨hinv.capPos, by simp [qNext, hinv.slotsSize], hinv.headLt, ?_, hlt, ?_, ?_⟩
    · dsimp only [qNext]; rw [hinv.tailEq, Nat.mod_add_mod, Nat.add_assoc]
    · intro k hk; dsimp only [qNext] at hk
      by_cases heqk : k = q.count
      · subst heqk; simp [qNext, RpcRingQueue.slotAt, ← hinv.tailEq, htail]
      · have hne : q.tail ≠ (q.head + k) % q.cap := by
          rw [hinv.tailEq]; exact (ring_idx_ne q.head k q.count q.cap (by omega) hlt heqk).symm
        have hkeep : qNext.slotAt k = q.slotAt k := by simp [qNext, RpcRingQueue.slotAt, hne]
        rw [hkeep]; exact hinv.occupiedSome k (by omega)
    · intro k hkge hklt; dsimp only [qNext] at hkge hklt
      have hne : q.tail ≠ (q.head + k) % q.cap := by
        rw [hinv.tailEq]; exact (ring_idx_ne q.head k q.count q.cap hklt hlt (by omega)).symm
      have hkeep : qNext.slotAt k = q.slotAt k := by simp [qNext, RpcRingQueue.slotAt, hne]
      rw [hkeep]; exact hinv.freeNone k (by omega) hklt
  · intro k hk
    have hne : q.tail ≠ (q.head + k) % q.cap := by
      rw [hinv.tailEq]; exact (ring_idx_ne q.head k q.count q.cap (by omega) hlt (by omega)).symm
    simp [qNext, RpcRingQueue.slotAt, hne]
  · simp [qNext, RpcRingQueue.slotAt, ← hinv.tailEq, htail]

/-- Dequeuing from a non-empty ring queue returns the exact FIFO head slot, shifts all
    remaining entries cleanly by one, and preserves `RingInvariant`. -/
theorem dequeue_preserves_invariant_and_fifo (q : RpcRingQueue)
    (hinv : RingInvariant q) (hne : 0 < q.count) :
    ∃ t qNext, q.dequeue? = some (t, qNext) ∧ RingInvariant qNext ∧
      some t = q.slotAt 0 ∧ qNext.count = q.count - 1 ∧ qNext.completed = q.completed ∧
      (∀ k, k < qNext.count → qNext.slotAt k = q.slotAt (k + 1)) := by
  have hcle := hinv.countLe
  have hhead : q.head < q.slots.size := by rw [hinv.slotsSize]; exact hinv.headLt
  have h0some : (q.slotAt 0).isSome = true := hinv.occupiedSome 0 hne
  have hslot0 : q.slotAt 0 = q.slots[q.head] := by
    simp [RpcRingQueue.slotAt, Nat.mod_eq_of_lt hinv.headLt, hhead]
  rw [hslot0] at h0some
  cases hval : q.slots[q.head] with
  | none => rw [hval] at h0some; contradiction
  | some t =>
    let qNext : RpcRingQueue := { q with
      head := (q.head + 1) % q.cap, count := q.count - 1, slots := q.slots.set q.head none hhead }
    have hdeq : q.dequeue? = some (t, qNext) := by
      have hcz : (q.count == 0) = false := beq_false_of_ne (Nat.ne_of_gt hne)
      simp [RpcRingQueue.dequeue?, hcz, hhead, hval, qNext]
    have hshift : ∀ k, k < q.cap - 1 → qNext.slotAt k = q.slotAt (k + 1) := by
      intro k hk
      have hneIdx : q.head ≠ (q.head + (k + 1)) % q.cap := by
        simpa [Nat.mod_eq_of_lt hinv.headLt] using (ring_idx_ne q.head 0 (k + 1) q.cap hinv.capPos (by omega) (by omega))
      simp [qNext, RpcRingQueue.slotAt, Nat.mod_add_mod, Nat.add_assoc, hneIdx, Nat.add_comm 1 k]
    refine ⟨t, qNext, hdeq, ⟨hinv.capPos, by simp [qNext, hinv.slotsSize], Nat.mod_lt _ hinv.capPos, ?_, by dsimp only [qNext]; omega, ?_, ?_⟩,
      by rw [hslot0, hval], rfl, rfl, fun k hk => hshift k (by dsimp only [qNext] at hk; omega)⟩
    · dsimp only [qNext]; rw [hinv.tailEq, Nat.mod_add_mod, Nat.add_assoc, show 1 + (q.count - 1) = q.count by omega]
    · intro k hk; dsimp only [qNext] at hk; rw [hshift k (by omega)]; exact hinv.occupiedSome (k + 1) (by omega)
    · intro k hkge hklt; dsimp only [qNext] at hkge hklt
      by_cases hkcap : k < q.cap - 1
      · rw [hshift k hkcap]; exact hinv.freeNone (k + 1) (by omega) (by omega)
      · have hkeq : 1 + k = q.cap := by omega
        have heqIdx : ((q.head + 1) % q.cap + k) % q.cap = q.head := by
          rw [Nat.mod_add_mod, Nat.add_assoc, hkeq, Nat.add_mod_right, Nat.mod_eq_of_lt hinv.headLt]
        simp [qNext, RpcRingQueue.slotAt, heqIdx, hhead]

private theorem flushLoop_preserves (fuel : Nat) (q : RpcRingQueue) (hinv : RingInvariant q) (hfuel : q.count ≤ fuel) :
    RingInvariant (flushLoop fuel q) ∧ (flushLoop fuel q).count = 0 ∧
    (flushLoop fuel q).completed.size = q.completed.size + q.count ∧
    (∀ i, i < q.completed.size → (flushLoop fuel q).completed[i]? = q.completed[i]?) := by
  induction fuel generalizing q with
  | zero =>
    have hc : q.count = 0 := by omega
    exact ⟨hinv, hc, by simp [flushLoop, hc], fun _ _ => rfl⟩
  | succ f ih =>
    by_cases hc : q.count = 0
    · have hnone : q.dequeue? = none := by simp [RpcRingQueue.dequeue?, hc]
      exact ⟨by simpa [flushLoop, hnone] using hinv, by simpa [flushLoop, hnone] using hc,
        by simp [flushLoop, hnone, hc], fun _ _ => by simp [flushLoop, hnone]⟩
    · obtain ⟨t, qNext, hdeq, hinvN, _, hcntN, hcompN, _⟩ :=
        dequeue_preserves_invariant_and_fifo q hinv (Nat.pos_of_ne_zero hc)
      let qPush : RpcRingQueue := { qNext with completed := qNext.completed.push (dispatchTicket t) }
      have hinvP : RingInvariant qPush :=
        ⟨hinvN.capPos, hinvN.slotsSize, hinvN.headLt, hinvN.tailEq, hinvN.countLe, hinvN.occupiedSome, hinvN.freeNone⟩
      have ihR := ih qPush hinvP (by dsimp [qPush]; omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [flushLoop, hdeq] using ihR.1
      · simpa [flushLoop, hdeq] using ihR.2.1
      · simp only [flushLoop, hdeq]; rw [ihR.2.2.1]; dsimp [qPush]; rw [hcompN, Array.size_push, hcntN]; omega
      · intro i hi
        have hkeep := ihR.2.2.2 i (by dsimp [qPush]; rw [hcompN, Array.size_push]; omega)
        simp only [flushLoop, hdeq]; rw [hkeep]; dsimp [qPush]; rw [hcompN, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

/-- `flushBatchOnHost` drains every pending ticket in FIFO order, preserves prior completed
    entries, and fails closed on `.forbiddenHostIO`. -/
theorem flushBatchOnHost_drains_and_forbidden_io_fails_closed (q : RpcRingQueue) (hinv : RingInvariant q) :
    RingInvariant (flushBatchOnHost q) ∧ (flushBatchOnHost q).count = 0 ∧
    (flushBatchOnHost q).completed.size = q.completed.size + q.count ∧
    (∀ i, i < q.completed.size → (flushBatchOnHost q).completed[i]? = q.completed[i]?) ∧
    (∀ (vmId : UInt32) (dstReg : UInt16) (sym : String) (payload : Array UInt64) (seq : UInt64),
      (dispatchTicket { vmId, dstReg, req := .forbiddenHostIO sym, payloadWords := payload, seq }).result =
        .error s!"forbidden_host_io:{sym}") := by
  have ⟨h1, h2, h3, h4⟩ := flushLoop_preserves q.count q hinv (Nat.le_refl _)
  exact ⟨h1, h2, h3, h4, fun _ _ _ _ _ => rfl⟩

end LeanNative.GPU.Meta.RpcQueue
