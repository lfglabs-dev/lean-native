inductive OrderError where
  | tooSmall (got : Nat)
  | tooBig (got : Nat)
  | odd

structure Order where
  id : Nat
  qty : Nat

def checkQty (o : Order) : Except OrderError Nat := do
  if o.qty < 10 then throw (.tooSmall o.qty)
  if o.qty > 900 then throw (.tooBig o.qty)
  return o.qty

def price (o : Order) : Except OrderError Nat := do
  let q ← checkQty o
  if (q + o.id) % 11 == 0 then throw .odd
  return q * 3 + o.id % 7

def handle (o : Order) : Nat × Nat :=
  match price o with
  | .ok v => (v, 0)
  | .error (.tooSmall g) => (g, 1)
  | .error (.tooBig g) => (g / 2, 1)
  | .error .odd => (1, 1)

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total := 0
  let mut errors := 0
  for k in [0:r] do
    for i in [0:n] do
      let (v, e) := handle { id := i, qty := (i * 7919 + k) % 1000 }
      total := total + v
      errors := errors + e
  IO.println s!"except {total} {errors}"
