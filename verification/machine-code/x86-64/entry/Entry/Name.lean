import Entry.Emit
import Entry.Files
import Entry.Fold
import Entry.Reduce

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

/-- The largest number of constants in registers for which the kernel compiles: the choice cannot be wrong, only slow. -/
def constants (c : Term 32 .cond) (g : Term 32 .word) : Option (List Nat) :=
  let (c, g) := (c.simp, g.simp)
  let all := (g.lits ++ c.lits).eraseDups
  ((List.range (min 8 all.length + 1)).reverse.map all.take).find? fun cs => ((emitFast "" c g cs).bind (X86Lower.compile ·)).isSome

def emitName (c : Term 32 .cond) (g : Term 32 .word) : String := s!"emit_u32_{c.text}{g.text}"

/-- The plan for `emit c g`, if it has a version for sixteen words at a time. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan := (constants c g).map (emitPlan (emitName c g) c g)

/-- The plan for `total g i` on elements of `n` bits, for the first choice of the vectors for which the kernel compiles. None: there is no
version with vectors. -/
def foldPlan? {m : Nat} (n : Nat) (g : Term m .word) (i : Nat) : Option Plan := do
  let g' := g.widen 64 false
  let plan := foldPlan s!"total_u{n}_u{m}_{i}_{g.text}" n g' i
  let choices := if shortBody n g' then X86Lower.choices else X86Lower.choices.filter (·.1 == 0) ++ X86Lower.choices
  let v ← choices.find? fun v => ((plan v).fast.bind fun k => X86Lower.compile k.1).isSome
  let some (k, _) := (plan v).fast | none
  if k.body matches .for_ .. then none else return plan v

def Join.text : Join → String
  | .xor => "xor" | .and => "and" | .or => "or" | .min => "min" | .max => "max"

/-- The plan for `joined op g i` on elements of `n` bits, with as many constants in registers as `constants`. -/
def joinPlan? {m : Nat} (n : Nat) (op : Join) (g : Term m .word) (i : Nat) : Option Plan := do
  let g' := g.widen 64 true
  let plan := joinPlan s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}" n op g' (i % 2 ^ m)
  let all := (foldTerm n g').lits.eraseDups
  let cs ← ((List.range (min 8 all.length + 1)).reverse.map all.take).find? fun cs =>
    ((plan cs).fast.bind fun k => X86Lower.compile k.1).isSome
  return plan cs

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

/-- From how many elements on the plan is called. Measured (`test/buildexe/kinds.py`), and only a choice: maps and sums, with a short and with a
long body, filters, and the other loops. -/
def least (p : Plan) : Nat :=
  let long := p.needs.contains .avx512f
  if p.name.startsWith "emit_u32_T" then if long then 16 else 8
  else if p.name.startsWith "emit" then 32
  else if p.name.startsWith "join" then 8
  else if long then 24 else 8

end Entry
