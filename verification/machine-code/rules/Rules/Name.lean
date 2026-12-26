import Rules.Term
import Rules.Join

/-!
# Terms as names

A term in letters, digits and `_`, one letter for each constructor, and the way back.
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

def emitName (c : Term 32 .cond) (g : Term 32 .word) : String := s!"emit_u32_{c.text}{g.text}"

def Join.text : Join → String
  | .xor => "xor" | .and => "and" | .or => "or" | .min => "min" | .max => "max"

/-- What a function computes: `emit c g`, or `total g i` or `joined op g i` on elements of `n` bits. The search returns it (`Gate.lean`), and
the bytes for it follow from it alone: a CPU has a function from `Spec` to its plans, with theorems about every plan that it gives. The theorems
need `n ≤ 32`, `n ≤ m` and `0 < m ≤ 64` (`summed_total`, `met_joined`), so there may be no plan for other sizes: `read` takes such a name too. -/
inductive Spec where
  | emit (c : Term 32 .cond) (g : Term 32 .word)
  | total (n : Nat) {m : Nat} (g : Term m .word) (i : Nat)
  | joined (n : Nat) (op : Join) {m : Nat} (g : Term m .word) (i : Nat)

/-- The name of the plan for it. -/
def Spec.text : Spec → String
  | .emit c g => emitName c g
  | .total n (m := m) g i => s!"total_u{n}_u{m}_{i}_{g.text}"
  | .joined n op (m := m) g i => s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}"

/-- The way back. -/
def Spec.read (name : String) : Option Spec := do
  let s ← match name.splitOn "_" with
    | "emit" :: "u32" :: rest =>
      let s := ("_".intercalate rest).toList
      let (c, s) ← Term.read 32 s.length .cond s
      let (g, []) ← Term.read 32 s.length .word s | none
      some (.emit c g)
    | "total" :: n :: m :: i :: rest =>
      let n ← [8, 16, 32].find? (s!"u{·}" == n)
      let m ← [8, 16, 32, 64].find? (s!"u{·}" == m)
      let s := ("_".intercalate rest).toList
      let (g, []) ← Term.read m s.length .word s | none
      some (.total n g (← i.toNat?))
    | "join" :: op :: n :: m :: i :: rest =>
      let op ← [Join.xor, .and, .or, .min, .max].find? (·.text == op)
      let n ← [8, 16, 32].find? (s!"u{·}" == n)
      let m ← [8, 16, 32, 64].find? (s!"u{·}" == m)
      let s := ("_".intercalate rest).toList
      let (g, []) ← Term.read m s.length .word s | none
      some (.joined n op g (← i.toNat?))
    | _ => none
  if s.text = name then some s else none

end Entry
