private def secret (n : Nat) : Nat := n * 7
private structure Hidden where
  a : Nat
  b : String := "b"
  deriving Repr, BEq, Hashable
namespace Deep.Er
private def secret (n : Nat) : Nat := n * 8
protected def go (n : Nat) : Nat := aux n 0
where aux : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => aux n (acc + secret n)
def viaRec (n : Nat) : Nat :=
  let rec loop : Nat → Nat | 0 => 1 | k + 1 => loop k + 2
  loop n
end Deep.Er
def «odd name'!» : Nat := 5
instance : Add Hidden := ⟨fun x y => { a := x.a + y.a }⟩
def main : IO Unit := do
  let h : Hidden := { a := 1 }
  IO.println s!"{secret 2} {Deep.Er.go 4} {Deep.Er.viaRec 3} {repr (h + h)} {h == h} {«odd name'!»} {(hash h) != 0}"
