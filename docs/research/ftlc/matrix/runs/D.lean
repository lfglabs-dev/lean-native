@[noinline] def sumRec : List UInt64 → UInt64
  | [] => 0 | x :: xs => x + sumRec xs
@[noinline] def sumAcc (l : List UInt64) (a : UInt64) : UInt64 :=
  match l with | [] => a | x :: xs => sumAcc xs (a + x)

@[noinline] def clLin (n : Nat) (acc : UInt64) : UInt64 := match n with | 0 => acc | k+1 => clLin k (acc + 3)
@[noinline] def clTri (n : Nat) (acc : UInt64) : UInt64 := match n with | 0 => acc | k+1 => clTri k (acc + k.toUInt64)
@[noinline] def clTwo (n : Nat) (x acc : UInt64) : UInt64 := match n with | 0 => acc + x | k+1 => clTwo k (x + 1) (acc + 3)
@[noinline] def clGeo (n : Nat) (acc : UInt64) : UInt64 := match n with | 0 => acc | k+1 => clGeo k (acc * 3 + 1)
@[noinline] def dupRc (a : Array Nat) (n : Nat) (s : Nat) : Nat := match n with | 0 => s | k+1 => dupRc a k (s + a[k % 4]!)
@[noinline] def bump (a : Array UInt64) (n : Nat) : Array UInt64 := match n with | 0 => a | k+1 => bump (a.modify (k % 1024) (· + 1)) k
@[noinline] def lenNR (n : Nat) : UInt64 := match n with | 0 => 1 | k+1 => 3 * lenNR k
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
  let l := (List.range (50000 + args.length)).map (·.toUInt64)
  timed "list_rec   " fun _ => (List.range (99 + args.length)).foldl (fun a i => a + sumRec l + i.toUInt64) 0
  timed "list_acc   " fun _ => (List.range (99 + args.length)).foldl (fun a i => a + sumAcc l 0 + i.toUInt64) 0
  timed "cl_linear  " fun _ => clLin n 1
  timed "cl_triangle" fun _ => clTri n 1
  timed "cl_two     " fun _ => clTwo n 1 1
  timed "cl_geom    " fun _ => clGeo n 1
  timed "array_nat  " fun _ => (dupRc #[n, 2, 3, 4] n 0).toUInt64
  timed "array_u64  " fun _ => (bump (Array.replicate 1024 1) n)[3]!
