def coefficients (d : Nat) : Array UInt64 := Id.run do
  let mut a := Array.emptyWithCapacity d
  for i in [0:d] do
    a := a.push (UInt64.ofNat (i * i + 3 * i + 7))
  return a

def horner (c : Array UInt64) (x : UInt64) : UInt64 :=
  c.foldl (fun acc k => acc * x + k) 0

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let c := coefficients 64
  let mut total : UInt64 := 0
  for k in [0:r] do
    for i in [0:n] do
      total := total + horner c (UInt64.ofNat (i + k))
  IO.println s!"poly {total}"
