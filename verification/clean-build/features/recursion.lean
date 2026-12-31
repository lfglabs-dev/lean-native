def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
def gcd' (a b : Nat) : Nat := if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
mutual
def even : Nat → Bool | 0 => true | n + 1 => odd n
def odd : Nat → Bool | 0 => false | n + 1 => even n
end
inductive Rose | node (v : Nat) (kids : List Rose)
mutual
def Rose.sum : Rose → Nat | .node v ks => v + sumAll ks
def Rose.sumAll : List Rose → Nat | [] => 0 | k :: ks => k.sum + sumAll ks
end
def find (p : Nat → Bool) (n : Nat) : Option Nat := do
  if p n then return n else find p (n + 1)
partial_fixpoint
def fib : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)
def viaStructural (xs : List Nat) : Nat := match xs with | [] => 0 | x :: xs => x + viaStructural xs
termination_by structural xs
def size : (n : Nat) → Fin (n + 1) → Nat | 0, _ => 0 | n + 1, i => if i.val = 0 then 1 else size n ⟨i.val - 1, by omega⟩ + 1
def main : IO Unit := do
  IO.println s!"{ack 2 3} {gcd' 48 36} {even 7} {(Rose.node 1 [.node 2 [], .node 3 []]).sum} {find (· > 10) 0} {fib 20} {viaStructural [1,2,3]} {size 5 2}"
