@[noinline] def bytesSum (b : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for h : i in [0:b.size] do
    s := s + (b[i]'(Membership.get_elem_helper h rfl)).toUInt64
  return s

@[noinline] def bytesSumBang (b : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:b.size] do
    s := s + (b.get! i).toUInt64
  return s

@[noinline] def twoReads (b : ByteArray) (i : Nat) : UInt64 :=
  if i < b.size then (b.get! i).toUInt64 + (b.get! i).toUInt64 * 3 else 0

@[noinline] def sumArr (a : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in a do s := s + x
  return s

@[noinline] def vowel (c : UInt8) : Bool :=
  c == 97 || c == 101 || c == 105 || c == 111 || c == 117

@[noinline] def lt3 (a b : UInt64) : UInt64 :=
  if a < b then 1 else if a == b then 2 else if b < a then 3 else 4

@[noinline] def fact (n : Nat) (acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => fact k (acc * (k+1).toUInt64)

@[noinline] def pops (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => pops k (x >>> 1) (acc + (x &&& 1))

@[noinline] def pairUp (x : UInt64) : UInt64 × UInt64 := (x*3, x+7)
@[noinline] def usePair (x : UInt64) : UInt64 := let p := pairUp x; p.1 + p.2

@[noinline] def modLoop (n : Nat) (d x acc : UInt64) : UInt64 :=
  match n with | 0 => acc | k+1 => modLoop k d (x+1) (acc + x % d)

@[noinline] def lenRec : List UInt64 → UInt64
  | [] => 0 | x :: xs => x + lenRec xs

@[noinline] def setAll (a : Array UInt64) (i : Nat) : Array UInt64 :=
  if h : i < a.size then setAll (a.set i (a[i] + 1)) (i+1) else a
termination_by a.size - i
decreasing_by simp [Array.size_set]; omega

def main (args : List String) : IO Unit := do
  let n := args.length.toUInt64 + 20
  let b := ByteArray.mk #[1,2,3,250]
  IO.println s!"{bytesSum b} {bytesSumBang b} {twoReads b 3} {sumArr #[1,2,3]} {vowel n.toUInt8} {lt3 n 21} {fact n.toNat 1} {pops 64 n 0} {usePair n} {modLoop n.toNat 7 n 0} {lenRec [n,2,3]} {setAll #[n,2,3] 0}"
