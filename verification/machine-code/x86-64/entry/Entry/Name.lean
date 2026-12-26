import Entry.EmitProof
import Entry.Files

/-!
# The name of a plan says what it computes

`x86-entry check` gets the names of the plans and nothing else. The name of a plan for `emit c g`, `total g i` or `joined op g i` holds the terms, one letter for each
constructor, in letters, digits and `_`; so `check` makes the plan again from its name.
-/

namespace Entry

def Op.letter : Op → Char
  | .add => 'a' | .sub => 's' | .mul => 'm' | .div => 'd' | .mod => 'r' | .and => 'n' | .or => 'o' | .xor => 'x' | .shl => 'l' | .shr => 'h'

def Cmp.letter : Cmp → Char
  | .eq => 'E' | .ne => 'N' | .lt => 'L' | .le => 'M'

def Term.text {n : Nat} : {k : Kind} → Term n k → String
  | _, .x => "v"
  | _, .lit v => s!"{v}_"
  | _, .bin op a b => op.letter.toString ++ a.text ++ b.text
  | _, .ite c a b => "i" ++ c.text ++ a.text ++ b.text
  | _, .bool b => if b then "T" else "F"
  | _, .cmp op a b => op.letter.toString ++ a.text ++ b.text
  | _, .and a b => "A" ++ a.text ++ b.text
  | _, .or a b => "O" ++ a.text ++ b.text
  | _, .not a => "C" ++ a.text

/-- Reads a term and gives the rest. -/
def Term.read (n : Nat) : (fuel : Nat) → (k : Kind) → List Char → Option (Term n k × List Char)
  | 0, _, _ | _, _, [] => none
  | fuel + 1, .word, ch :: s =>
    if ch = 'v' then some (.x, s)
    else if ch.isDigit then
      let ds := (ch :: s).takeWhile Char.isDigit
      match (ch :: s).drop ds.length with
      | '_' :: s => (String.ofList ds).toNat?.map (.lit ·, s)
      | _ => none
    else if ch = 'i' then do
      let (c, s) ← read n fuel .cond s
      let (a, s) ← read n fuel .word s
      let (b, s) ← read n fuel .word s
      return (.ite c a b, s)
    else do
      let op ← [Op.add, .sub, .mul, .div, .mod, .and, .or, .xor, .shl, .shr].find? (·.letter = ch)
      let (a, s) ← read n fuel .word s
      let (b, s) ← read n fuel .word s
      return (.bin op a b, s)
  | fuel + 1, .cond, ch :: s =>
    if ch = 'T' then some (.bool true, s)
    else if ch = 'F' then some (.bool false, s)
    else if ch = 'C' then do
      let (a, s) ← read n fuel .cond s
      return (.not a, s)
    else if ch = 'A' ∨ ch = 'O' then do
      let (a, s) ← read n fuel .cond s
      let (b, s) ← read n fuel .cond s
      return (if ch = 'A' then .and a b else .or a b, s)
    else do
      let op ← [Cmp.eq, .ne, .lt, .le].find? (·.letter = ch)
      let (a, s) ← read n fuel .word s
      let (b, s) ← read n fuel .word s
      return (.cmp op a b, s)

/-! ## The shape of the loops

`Emit.lean` and `Reduce.lean` leave it free, and prove every choice right. This picks one. -/

/-- The shapes to try, in this order: as many constants in registers as possible, then as many blocks in a round. A round of a long body has
fewer blocks. `ops`: how many operations the step has; `ds`: the words that it needs more than once. -/
def shapes (lits : List Nat) (ops : Nat) (ds : List (Term 64 .word)) : List Shape :=
  let all := lits.eraseDups
  let es := [3, 2, 1, 0].filter fun e => e = 0 ∨ 2 ^ e * (ops + 3) ≤ 100
  [shared ds, []].eraseDups.flatMap fun d => (List.range (min 11 all.length + 1)).reverse.flatMap fun k => es.map fun e => ⟨e, all.take k, d, d, false⟩

/-- The first plan of which both kernels compile. -/
def firstPlan (plan : Shape → Plan) (hs : List Shape) : Option Plan :=
  (hs.map plan).find? fun p => (p.fast.bind fun k => X86Lower.compile k.1).isSome && (X86Lower.compile p.base).isSome

def emitName (c : Term 32 .cond) (g : Term 32 .word) : String := s!"emit_u32_{c.text}{g.text}"

/-- The plan for `emit c g`, if it has a version for eight slots at a time. The step names the condition twice, to compress and to count. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan :=
  let (c', g') := (slotCond 32 (c.widen 64 true), odd (slotWord 32 (g.widen 64 true)))
  firstPlan (emitPlan (emitName c g) (c.widen 64 true) (g.widen 64 true))
    (shapes (g'.lits ++ c'.lits) (c'.ops + g'.ops) (g'.twice (c'.twice (c'.twice ([], [])))).2)

/-- The plan for the fold of `g'` with `op` on elements of `n` bits. First with the shift behind the loop, if that makes the step shorter
and `fit` allows it. The minimum and the maximum of two words name each of them twice. -/
def wordPlan? (name : String) (n : Nat) (fit : Shape → Shape) (op : Acc) (g' : Term 64 .word) (i : Nat) : Option Plan :=
  let t := foldTerm n g'
  let again (t : Term 64 .word) := (if op matches .join .min | .join .max then t.twice (t.twice ([], [])) else t.twice ([], [])).2
  let lates := match late op t with
    | some (h, _) => if h.ops < t.ops then (shapes h.lits h.ops (again h)).map fun (s : Shape) => { s with words := shared (again t), late := true } else []
    | none => []
  firstPlan (fun s => foldPlan name n op g' i (fit s)) (lates.filter (fun s => (fit s).late) ++ shapes t.lits t.ops (again t))

/-- The plan for `total g i` on elements of `n` bits. None: there is no version with vectors. -/
def foldPlan? {m : Nat} (n : Nat) (g : Term m .word) (i : Nat) : Option Plan :=
  wordPlan? s!"total_u{n}_u{m}_{i}_{g.text}" n (·.fit m) .add (g.widen 64 false) i

def Join.text : Join → String
  | .xor => "xor" | .and => "and" | .or => "or" | .min => "min" | .max => "max"

/-- The plan for `joined op g i` on elements of `n` bits. -/
def joinPlan? {m : Nat} (n : Nat) (op : Join) (g : Term m .word) (i : Nat) : Option Plan :=
  wordPlan? s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}" n id (.join op) (g.widen 64 true) (i % 2 ^ m)

/-- The plan with this name. -/
def planOf? (name : String) : Option Plan := do
  let p ← match name.splitOn "_" with
    | "emit" :: "u32" :: rest =>
      let s := ("_".intercalate rest).toList
      let (c, s) ← Term.read 32 s.length .cond s
      let (g, []) ← Term.read 32 s.length .word s | none
      emitPlan? c g
    | "total" :: n :: m :: i :: rest =>
      let n ← [8, 16, 32].find? (s!"u{·}" == n)
      let m ← [8, 16, 32, 64].find? (s!"u{·}" == m)
      let s := ("_".intercalate rest).toList
      let (g, []) ← Term.read m s.length .word s | none
      foldPlan? n g (← i.toNat?)
    | "join" :: op :: n :: m :: i :: rest =>
      let op ← [Join.xor, .and, .or, .min, .max].find? (·.text == op)
      let n ← [8, 16, 32].find? (s!"u{·}" == n)
      let m ← [8, 16, 32, 64].find? (s!"u{·}" == m)
      let s := ("_".intercalate rest).toList
      let (g, []) ← Term.read m s.length .word s | none
      joinPlan? n op g (← i.toNat?)
    | _ => none
  if p.name = name then some p else none

/-- From how many elements on the plan of a function with a word as its result is called. Measured (`test/buildexe/kinds.py`), and only a choice.
A function with an array as its result has the limit of `arrayWrapper`. -/
def least (p : Plan) : Nat := if p.needs.contains .avx512f then 24 else 8

end Entry
