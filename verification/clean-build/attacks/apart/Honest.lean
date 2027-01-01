/-! References and promises used as they are, also in the types and with every function that `cells` names. -/
structure Box where
  r : IO.Ref Nat
  p : IO.Promise Nat
def sum (σ : Type) (r : ST.Ref σ Nat) (n : Nat) : ST σ Nat := do
  for i in [0:n] do r.modify (· + i)
  r.modifyGet fun n => (n, n + 1)
def StM := StateRefT Nat IO
def up : StateRefT Nat IO Unit := modify (· + 2)
def twice (b : Box) : IO Nat := do
  b.r.set 4
  let old ← b.r.swap 5
  b.p.resolve (old + (← b.r.get))
  let none? := b.p.result?.get
  return b.p.result!.get + (b.p.resultD 0).get + none?.getD 0
def viaState (r : IO.Ref Nat) : IO Nat := do
  let m : MonadStateOf Nat BaseIO := ST.Ref.toMonadStateOf r
  m.set 8
  r.get
def main : IO Unit := do
  let b : Box := { r := ← IO.mkRef 1, p := ← IO.Promise.new }
  let ((), n) ← up.run 1
  IO.println s!"{runST fun σ => do let r ← ST.mkRef 0; sum σ r 5} {← twice b} {← b.r.ptrEq b.r} {← b.p.isResolved} {n} {← viaState b.r}"
