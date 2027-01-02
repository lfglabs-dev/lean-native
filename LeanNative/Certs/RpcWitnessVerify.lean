/-!
# Pure RPC Witness Verifier (`LeanNative.Certs.RpcWitnessVerify`)

Self-contained, total verifier for word-encoded host RPC certificates matching the
`MetaGPU.HostRPC` wire format without importing `LeanNative.MetaGPU`.

## Payload Encodings

1. `propSatCnf`:
   - `payload = #[numVars, numClauses, clause_0_len, lit_0_0, ..., clause_1_len, lit_1_0, ...]`
   - Requires `numVars ≤ 64` and every literal `lit` to encode `v = lit.toNat / 2 < numVars`
     with polarity `isNeg = (lit.toNat % 2 == 1)` (positive `+v = v <<< 1`, negative
     `-v = (v <<< 1) ||| 1`).
   - Requires exact framing (no truncated clause headers/literals, no trailing words) and
     inspects every literal in every clause even after a clause is already satisfied.
   - Accepts `resp = #[1, mask]` iff every clause has at least one satisfied literal under
     `mask`. Any other response shape (including uncertified `#[0]` claims) returns `false`.

2. `uint64DecideEq`:
   - `payload = #[lhs, rhs]`; accepts `resp = #[if lhs == rhs then 1 else 0]`.

3. `natArithCert`:
   - `payload = #[opCode, a, b, claimed]` with exact non-wrapping `Nat` semantics:
     `0` = add (`a + b == claimed`), `1` = saturating sub (`a - b == claimed`),
     `2` = mul (`a * b == claimed`), `3` = le (`(if a ≤ b then 1 else 0) == claimed`),
     `4` = eq (`(if a == b then 1 else 0) == claimed`).
   - Accepts `resp = #[if holds then 1 else 0]`; rejects invalid lengths and `opCode > 4`.
-/

namespace LeanNative.Certs.RpcWitnessVerify

/-- Supported host-RPC certificate kinds. -/
inductive RpcCertKind where
  | propSatCnf
  | uint64DecideEq
  | natArithCert
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A single certificate ticket pairing request kind, payload words, and claimed response words. -/
structure RpcCertTicket where
  kind    : RpcCertKind
  payload : Array UInt64
  resp    : Array UInt64
  deriving Repr, DecidableEq, Inhabited, BEq

private def checkClauseLits (numVars mask : Nat) : Nat → List UInt64 → Bool → Option (Bool × List UInt64)
  | 0, rest, sat => some (sat, rest)
  | rem + 1, lit :: rest, sat =>
    let v := lit.toNat / 2
    if v ≥ numVars then none
    else
      let isNeg := lit.toNat % 2 == 1
      let bit := mask.testBit v
      let litSat := if isNeg then !bit else bit
      checkClauseLits numVars mask rem rest (sat || litSat)
  | _ + 1, [], _ => none

private def checkClauses (numVars mask : Nat) : Nat → List UInt64 → Bool → Option (Bool × List UInt64)
  | 0, rest, allSat => some (allSat, rest)
  | rem + 1, lenW :: rest, allSat =>
    match checkClauseLits numVars mask lenW.toNat rest false with
    | none => none
    | some (clSat, rest') => checkClauses numVars mask rem rest' (allSat && clSat)
  | _ + 1, [], _ => none

/-- Verify a word-encoded CNF payload (`numVars ≤ 64`) against a claimed SAT witness `#[1, mask]`. -/
def checkCnfSat (payload resp : Array UInt64) : Bool :=
  match payload.toList, resp.toList with
  | numVarsW :: numClausesW :: rest, [1, maskW] =>
    let numVars := numVarsW.toNat
    if numVars > 64 then false
    else
      match checkClauses numVars maskW.toNat numClausesW.toNat rest true with
      | some (allSat, []) => allSat
      | _ => false
  | _, _ => false

/-- Verify a `UInt64` equality witness (`payload = #[lhs, rhs]`, `resp = #[0|1]`). -/
def checkUint64DecideEq (payload resp : Array UInt64) : Bool :=
  match payload.toList, resp.toList with
  | [lhs, rhs], [bit] => bit == (if lhs == rhs then 1 else 0)
  | _, _ => false

/-- Verify an exact non-wrapping `Nat` arithmetic witness (`payload = #[op, a, b, claimed]`). -/
def checkNatArithCert (payload resp : Array UInt64) : Bool :=
  match payload.toList, resp.toList with
  | [opCode, aW, bW, claimedW], [bit] =>
    let a := aW.toNat
    let b := bW.toNat
    let claimed := claimedW.toNat
    let holds? : Option Bool :=
      match opCode.toNat with
      | 0 => some (a + b == claimed)
      | 1 => some (a - b == claimed)
      | 2 => some (a * b == claimed)
      | 3 => some ((if a ≤ b then 1 else 0) == claimed)
      | 4 => some ((if a == b then 1 else 0) == claimed)
      | _ => none
    match holds? with
    | some holds => bit == (if holds then 1 else 0)
    | none => false
  | _, _ => false

/-- Dispatch witness verification by `RpcCertKind`. -/
def verifyRpcCert (kind : RpcCertKind) (payload resp : Array UInt64) : Bool :=
  match kind with
  | .propSatCnf => checkCnfSat payload resp
  | .uint64DecideEq => checkUint64DecideEq payload resp
  | .natArithCert => checkNatArithCert payload resp

/-- Verify every ticket in a batch, returning `true` iff all tickets pass. -/
def verifyRpcCertBatch (tickets : Array RpcCertTicket) : Bool :=
  tickets.toList.all fun t => verifyRpcCert t.kind t.payload t.resp

/-- Sample 2-SAT CNF: `(x0 ∨ ¬x1) ∧ (x1 ∨ x2)`. -/
def sampleSat2Cnf : Array UInt64 :=
  #[3, 2, 2, 0, 3, 2, 2, 4]

/-- Sample 3-SAT CNF: `(x0 ∨ x1 ∨ ¬x2) ∧ (¬x0 ∨ x1 ∨ x2) ∧ (x0 ∨ ¬x1 ∨ x2)`. -/
def sampleSat3Cnf : Array UInt64 :=
  #[3, 3, 3, 0, 2, 5, 3, 1, 2, 4, 3, 0, 3, 4]

/-- Valid 2-SAT and 3-SAT clause payloads with satisfying assignment witnesses are accepted. -/
theorem verifyRpcCert_cnf_sat_accepted :
    verifyRpcCert .propSatCnf sampleSat2Cnf #[1, 5] = true ∧
    verifyRpcCert .propSatCnf sampleSat3Cnf #[1, 6] = true ∧
    verifyRpcCertBatch #[⟨.propSatCnf, sampleSat2Cnf, #[1, 5]⟩,
                         ⟨.propSatCnf, sampleSat3Cnf, #[1, 6]⟩] = true := by
  decide

/-- Falsified assignment, out-of-range variable (even after a satisfied literal),
truncated clause payload, trailing garbage, `numVars > 64`, and non-SAT tags are rejected. -/
theorem verifyRpcCert_cnf_mutants_rejected :
    verifyRpcCert .propSatCnf sampleSat3Cnf #[1, 1] = false ∧
    verifyRpcCert .propSatCnf #[2, 1, 2, 0, 4] #[1, 1] = false ∧
    verifyRpcCert .propSatCnf #[3, 2, 2, 0, 2, 2, 4] #[1, 7] = false ∧
    verifyRpcCert .propSatCnf #[2, 1, 1, 0, 99] #[1, 1] = false ∧
    verifyRpcCert .propSatCnf #[65, 0] #[1, 0] = false ∧
    verifyRpcCert .propSatCnf sampleSat2Cnf #[0] = false ∧
    verifyRpcCert .propSatCnf sampleSat2Cnf #[0, 5] = false := by
  decide

/-- Valid `uint64DecideEq` and exact `natArithCert` witnesses pass, while wrong-value,
wrapping-overflow, invalid-opcode, and length-tampered witnesses are rejected. -/
theorem verifyRpcCert_uint64_and_nat_arith_tamper_rejected :
    verifyRpcCert .uint64DecideEq #[42, 42] #[1] = true ∧
    verifyRpcCert .uint64DecideEq #[42, 43] #[0] = true ∧
    verifyRpcCert .uint64DecideEq #[42, 42] #[0] = false ∧
    verifyRpcCert .uint64DecideEq #[42] #[1] = false ∧
    verifyRpcCert .uint64DecideEq #[42, 42, 0] #[1] = false ∧
    verifyRpcCert .uint64DecideEq #[42, 42] #[1, 0] = false ∧
    verifyRpcCert .natArithCert #[0, 100, 23, 123] #[1] = true ∧
    verifyRpcCert .natArithCert #[1, 5, 10, 0] #[1] = true ∧
    verifyRpcCert .natArithCert #[0, 0xFFFFFFFFFFFFFFFF, 1, 0] #[0] = true ∧
    verifyRpcCert .natArithCert #[3, 7, 7, 1] #[1] = true ∧
    verifyRpcCert .natArithCert #[4, 9, 9, 1] #[1] = true ∧
    verifyRpcCert .natArithCert #[0, 0xFFFFFFFFFFFFFFFF, 1, 0] #[1] = false ∧
    verifyRpcCert .natArithCert #[2, 0x100000000, 0x100000000, 0] #[1] = false ∧
    verifyRpcCert .natArithCert #[5, 1, 2, 3] #[1] = false ∧
    verifyRpcCert .natArithCert #[0, 1, 2] #[1] = false ∧
    verifyRpcCert .natArithCert #[3, 7, 7, 1] #[0] = false := by
  decide

end LeanNative.Certs.RpcWitnessVerify
