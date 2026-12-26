import Entry.Name

/-!
# An entry only where LLVM's code needs at least as many instructions

An entry computes the user's function in any case; this file is about whether it is worth calling, and no theorem depends on it. `perElement`
counts the instructions of the main loop in the code of an entry. `atLeast` is what LLVM's code for Lean's program needs for the
same form of loop with the cheapest body, counted under QEMU (`test/buildexe/count.py`). Another body only adds to that, so an entry
that needs no more than `atLeast` needs no more than LLVM's code. The others are refused, also some that would need less.
-/

namespace Entry.Count

open Arm64 ArmLower

/-- The bytes that an instruction loads and those that it stores. -/
def moves : Instr → Nat × Nat
  | .ldr _ sz .. => (sz.bytes, 0)
  | .str sz .. => (0, sz.bytes)
  | .ldp w .. => (2 * w.bits / 8, 0)
  | .stp w .. => (0, 2 * w.bits / 8)
  | .ldrSimd sz .. => (sz.bytes, 0)
  | .strSimd sz .. => (0, sz.bytes)
  | .ldpSimd sz .. => (2 * sz.bytes, 0)
  | .stpSimd sz .. => (0, 2 * sz.bytes)
  | _ => (0, 0)

/-- Every loop: its instructions, and the bytes that a round reads, or writes if it reads none. A loop ends with a conditional branch back. -/
def loops (is : Array Instr) : List (Nat × Nat) :=
  (List.range is.size).filterMap fun i => do
    let .bCond _ offset := is[i]! | none
    guard (offset.toInt < 0)
    let body := (is.extract (i - (-offset.toInt / 4).toNat) (i + 1)).toList
    let sum (f : Instr → Nat) := (body.map f).sum
    let loaded := sum fun i => (moves i).1
    return (body.length, if loaded = 0 then sum fun i => (moves i).2 else loaded)

/-- The loop that handles the most slots of 8 bytes in a round, as instructions and slots: with many elements it does nearly all the work. -/
def mainLoop (is : List Instr) : Option (Nat × Nat) := do
  let (n, bytes) ← (loops is.toArray).foldl (fun best l => if (best.map (·.2)).getD 0 < l.2 then some l else best) none
  return (n, bytes / 8)

/-- For a CPU without SVE, and for one with vectors of 128 bits if the plan has a version for SVE. -/
def perElement (p : Plan) : Option (List (Option (Nat × Nat))) := do
  let b ← compile p
  let (base, sve) ← p.bodies b.base b.sve
  return (base :: sve.toList).map mainLoop

/-! ## LLVM's code -/

/-- Words of `n` bits: all, or those where terms with the numbers `lits` tend to change. -/
def samples (n : Nat) (lits : List Nat) : List Nat :=
  if n ≤ 8 then List.range (2 ^ n) else
    ((List.range (n + 1)).map (2 ^ ·) ++ lits).flatMap (fun v => [v - 1, v, v + 1]) |>.filter (· < 2 ^ n)

/-- Is the term the same for all samples? Then LLVM may see that no element has to be read, and its loop may be gone. -/
def constant {n : Nat} {k : Kind} [BEq (k.T n)] (elem : Nat) (t : Term n k) : Bool :=
  match (samples elem t.lits).map fun v => t.den (BitVec.ofNat n v) with
  | [] => true
  | a :: rest => rest.all (· == a)

/-- At most two values. A minimum, a maximum, an `and` or an `or` of such words can be a test for one of them, which LLVM may leave early or
do without a comparison. Samples never show more values than there are, so no such term is missed. -/
def few {n : Nat} (values : List (BitVec n)) : Bool := values.eraseDups.length ≤ 2

/-- Instructions for an element in LLVM's code at least, and the reason if its loop may be gone. -/
structure Other where
  name : String
  atLeast : Except String Nat

/-- What a name of a plan says about LLVM's code for elements of `elem` bits. -/
def others (elem : Nat) : Makers Other where
  name := (·.name)
  emit c g := some ⟨emitName c g,
    if c.simp = .bool true then .ok 22
    else if constant (k := .cond) elem c then .error "the condition does not depend on the element"
    else .ok 15⟩
  total {m} n g i := some ⟨s!"total_u{n}_u{m}_{i}_{g.text}",
    if constant (k := .word) elem g then .error "the sum does not depend on the elements" else .ok 15⟩
  joined {m} n op g i := some ⟨s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}",
    let first := BitVec.ofNat m i
    let values := (samples elem g.lits).map fun v => g.den (BitVec.ofNat m v)
    let results := first :: values.map (op.den first)
    if constant (k := .word) elem g || results.all (· == first) then .error "the result does not depend on the elements"
    else if op != .xor && (few values || few results) then .error "the result has one of two values"
    else .ok 15⟩

/-- Why the entry is refused, if LLVM's code may need fewer instructions. -/
def loses (elem : Nat) (p : Plan) : Option String := do
  let some o := (others elem).planOf? p.name | some "no count of instructions for LLVM's code"
  match o.atLeast with
  | .error why => some s!"LLVM's code may need fewer instructions: {why}"
  | .ok most =>
    let some counts := perElement p | some "no count of instructions"
    let worst ← counts.find? fun | some (n, slots) => most * slots < n | none => true
    match worst with
    | some (n, slots) => some s!"LLVM's code may need fewer instructions: {n} for {slots} elements here, and there from {most} for one"
    | none => some "no count of instructions"

end Entry.Count
