/-! Pairs: the source as people write it, and the same result in the form a pass would reach. -/
@[noinline] def sumNatRange (b : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:b.size] do s := s ^^^ (s <<< 5) + (b.get! i).toUInt64
  return s
unsafe def goWU (b : ByteArray) (n i : USize) (s : UInt64) : UInt64 :=
  if i < n then goWU b n (i+1) (s ^^^ (s <<< 5) + (b.uget i lcProof).toUInt64) else s
@[implemented_by goWU] opaque goWI (b : ByteArray) (n i : USize) (s : UInt64) : UInt64
@[noinline] def goW (b : ByteArray) (i : USize) (s : UInt64) : UInt64 := goWI b b.usize i s
@[noinline] def lcg (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => lcg k (x * 6364136223846793005 + 1442695040888963407) (acc ^^^ x)
@[noinline] def lcgW (n x acc : UInt64) : UInt64 :=
  if h : n = 0 then acc else lcgW (n-1) (x * 6364136223846793005 + 1442695040888963407) (acc ^^^ x)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
  rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega
@[noinline] def step2 (s : UInt64 × UInt64) (k : UInt64) : UInt64 × UInt64 := if k &&& 1 == 0 then (s.1 + k, s.2 ^^^ s.1) else (s.2, s.1 + 1)
@[noinline] def tupLoop (n : Nat) (s : UInt64 × UInt64) : UInt64 :=
  match n with | 0 => s.1 + s.2 | k+1 => tupLoop k (step2 s (k.toUInt64))
@[inline] def st1 (a b k : UInt64) := if k &&& 1 == 0 then a + k else b
@[inline] def st2 (a b k : UInt64) := if k &&& 1 == 0 then b ^^^ a else a + 1
@[noinline] def tupLoopW (n : Nat) (a b : UInt64) : UInt64 :=
  match n with | 0 => a + b | k+1 => tupLoopW k (st1 a b (k.toUInt64)) (st2 a b (k.toUInt64))
@[noinline] def modL (n : Nat) (d x acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => modL k d (x * 6364136223846793005 + 1) (acc + x % d)
@[noinline] def triL (n : Nat) (acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => triL k (acc + (k+1).toUInt64)
def cls (c : UInt8) : UInt64 :=
  if c == 32 || c == 9 || c == 10 then 1 else if c ≥ 48 && c ≤ 57 then 2 else if c ≥ 97 && c ≤ 122 then 3
  else if c ≥ 65 && c ≤ 90 then 4 else if c == 95 || c == 46 then 5 else if c == 40 || c == 41 then 6 else 7
@[noinline] def clsL (b : ByteArray) (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => clsL b k (x * 6364136223846793005 + 1) (acc * (3:UInt64) + cls (UInt64.toUInt8 (x >>> 56)))
@[noinline] def tab : ByteArray := ByteArray.mk ((Array.range 256).map fun i => (cls i.toUInt8).toUInt8)
@[noinline] def clsT (t : ByteArray) (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => clsT t k (x * 6364136223846793005 + 1) (acc * (3:UInt64) + UInt8.toUInt64 (t.get! (UInt64.toNat (x >>> 56))))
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
  let b := ByteArray.mk (Array.replicate n 7)
  let d := 1000003 + args.length.toUInt64
  timed "range_nat   " fun _ => sumNatRange b
  timed "range_word  " fun _ => goW b 0 0
  timed "count_nat   " fun _ => lcg n d 0
  timed "count_word  " fun _ => lcgW n.toUInt64 d 0
  timed "tuple_call  " fun _ => tupLoop n (d, 5)
  timed "tuple_scalar" fun _ => tupLoopW n d 5
  timed "mod_inv     " fun _ => modL n d 1 0
  timed "triangle    " fun _ => triL n 0
  timed "class_tests " fun _ => clsL b n d 0
  timed "class_table " fun _ => clsT tab n d 0
