/-! Pairs, second set. -/
@[noinline] def sumRange (b : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:b.size] do s := s + (b.get! i).toUInt64
  return s
unsafe def sumWU (b : ByteArray) (n i : USize) (s : UInt64) : UInt64 :=
  if i < n then sumWU b n (i+1) (s + (b.uget i lcProof).toUInt64) else s
@[implemented_by sumWU] opaque sumWI (b : ByteArray) (n i : USize) (s : UInt64) : UInt64
@[noinline] def sumWord (b : ByteArray) : UInt64 := sumWI b b.usize 0 0
@[inline] def two (x : UInt64) : UInt64 × UInt64 := (x * 3, x + 7)
@[noinline] def dm (x : UInt64) : UInt64 × UInt64 := (x / 10, x % 10)
@[noinline] def pairLoop (n : Nat) (acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => let p := dm (acc + 12345); pairLoop k (p.1 ^^^ p.2 * 7919)
@[noinline] def pairLoopW (n : Nat) (acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => let x := acc + 12345; pairLoopW k ((x / 10) ^^^ (x % 10) * 7919)
@[noinline] def sumRec : List UInt64 → UInt64
  | [] => 0 | x :: xs => x + sumRec xs
@[noinline] def sumAcc (l : List UInt64) (a : UInt64) : UInt64 :=
  match l with | [] => a | x :: xs => sumAcc xs (a + x)
@[noinline] def ord (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k+1 =>
    let y := x * 6364136223846793005 + 1442695040888963407
    ord k y (if x < y then acc + 1 else if x == y then acc * 3 else if y < x then acc ^^^ 5 else acc * 7)
@[noinline] def ordW (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k+1 =>
    let y := x * 6364136223846793005 + 1442695040888963407
    ordW k y (if x < y then acc + 1 else if x == y then acc * 3 else acc ^^^ 5)
@[noinline] def timed (name : String) (f : Unit → UInt64) : IO Unit := do
  let mut best := 1000000000000
  let mut r : UInt64 := 0
  for _ in [0:11] do
    let t0 ← IO.monoNanosNow
    r := f ()
    if r == 12345678912345 then IO.println "x"
    let t1 ← IO.monoNanosNow
    best := min best (t1 - t0)
  IO.println s!"{name} {best} {r}"
def main (args : List String) : IO Unit := do
  let n := 20000000 + args.length
  let b := ByteArray.mk ((Array.range n).map fun i => (i * 7).toUInt8)
  let l := (List.range 50000).map (·.toUInt64)
  timed "sum_range  " fun _ => sumRange b
  timed "sum_word   " fun _ => sumWord b
  timed "pair_call  " fun _ => pairLoop n 1
  timed "pair_scalar" fun _ => pairLoopW n 1
  timed "list_rec   " fun _ => (List.range 100).foldl (fun a _ => a + sumRec l) 0
  timed "list_acc   " fun _ => (List.range 100).foldl (fun a _ => a + sumAcc l 0) 0
  timed "order_4way " fun _ => ord n 1 1
  timed "order_3way " fun _ => ordW n 1 1
