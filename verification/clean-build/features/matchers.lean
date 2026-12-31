inductive Op | add | sub | mul | neg | nop deriving Repr
def pick : Op → Nat → Nat
  | .add, n => n + 1
  | .mul, 0 => 9
  | _, n => n
def word : String → Nat
  | "zero" => 0 | "one" => 1 | "two" => 2 | _ => 99
def letter : Char → Bool | 'a' | 'e' | 'i' => true | _ => false
def overlap : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 1
  | [x], y :: _ => x + y
  | x :: _ :: _, y :: _ => x * y
def named (o : Option Nat) : Nat := match h : o with
  | some x => x + (if o.isSome then 1 else 0)
  | none => have : o = none := h; 0
def small : Nat → Nat | 0 => 5 | 1 => 6 | 2 => 7 | n + 3 => n
def units (u : Unit) (b : Bool) : Nat := match u, b with | (), true => 1 | (), false => 2
def arr : Array Nat → Nat | #[] => 0 | #[a] => a | #[a, b] => a + b | _ => 100
def fin (i : Fin 3) : Nat := match i with | 0 => 10 | 1 => 20 | 2 => 30
def u8 : UInt8 → Nat | 0 => 1 | 255 => 2 | _ => 3
def swap (l : List Nat) (acc : Nat) : Nat := match l with
  | a :: b :: rest => swap (a :: rest) (acc + b)
  | [a] => a + acc
  | [] => acc
def main : IO Unit := do
  IO.println s!"{pick .add 1} {pick .mul 0} {pick .neg 4} {repr Op.nop} {word "two"} {word "x"} {letter 'e'}"
  IO.println s!"{overlap [1] [2]} {overlap [3,4] [5]} {named (some 3)} {small 1} {small 9} {units () true} {arr #[1,2]} {fin 2} {u8 255} {swap [1,2,3] 0}"
