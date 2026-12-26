/-! The functions of `count.py`: filters `k`, maps `m`, sums `s` and other loops `j`, with bodies that need little, and two chains. -/

@[noinline] def k0 (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x < 1)
@[noinline] def k1 (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x != 5)
@[noinline] def k2 (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x &&& 1 == 0)
@[noinline] def k3 (xs : Array UInt8) : Array UInt8 := xs.filter (fun x => x < 100)
@[noinline] def k5 (xs : Array UInt32) : Array UInt32 := (xs.filter (· &&& 1 == 0)).map (· + 1)
@[noinline] def m1 (xs : Array UInt32) : Array UInt32 := xs.map (fun x => x)
@[noinline] def m2 (xs : Array UInt32) : Array UInt32 := xs.map (fun _ => 7)
@[noinline] def m3 (xs : Array UInt32) : Array UInt8 := xs.map (fun x => x.toUInt8)
@[noinline] def m4 (xs : Array UInt32) : Array UInt32 := (xs.map (· * 3)).map (· ^^^ 7)
@[noinline] def m5 (xs : Array UInt32) : Array UInt32 := xs.map (fun x => if x < 1000 then x / 7 else x)
@[noinline] def s1 (xs : Array UInt32) : UInt32 := xs.foldl (fun a x => a + x) 0
@[noinline] def s2 (xs : Array UInt32) : UInt32 := xs.foldl (fun a x => if x < 100 then a else a + x) 0
@[noinline] def s3 (xs : Array UInt32) : UInt64 := xs.foldl (fun a x => a + x.toUInt64) 0
@[noinline] def s4 (xs : Array UInt32) : UInt32 := (xs.countP (· &&& 1 == 0)).toUInt32
@[noinline] def j1 (xs : Array UInt32) : UInt32 := xs.foldl (· ^^^ ·) 0
@[noinline] def j2 (xs : Array UInt32) : UInt32 := xs.foldl (· &&& ·) 4294967295
@[noinline] def j3 (xs : Array UInt32) : UInt32 := xs.foldl (· ||| ·) 0
@[noinline] def j4 (xs : Array UInt32) : UInt32 := xs.foldl min 4294967295
@[noinline] def j5 (xs : Array UInt32) : UInt32 := xs.foldl max 0

@[noinline] def make (n : Nat) : Array UInt32 := Id.run do
  let mut xs := Array.emptyWithCapacity n
  let mut s : UInt64 := 1
  for _ in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    xs := xs.push (s >>> 32).toUInt32
  return xs

@[noinline] def makeBytes (n : Nat) : Array UInt8 := Id.run do
  let mut xs := Array.emptyWithCapacity n
  for x in make n do
    xs := xs.push x.toUInt8
  return xs

def main (as : List String) : IO Unit := do
  let n := (as.getD 1 "0").toNat!
  IO.println (match as.getD 0 "" with
    | "k0" => let r := k0 (make n); s!"{r.size} {hash r}"
    | "k1" => let r := k1 (make n); s!"{r.size} {hash r}"
    | "k2" => let r := k2 (make n); s!"{r.size} {hash r}"
    | "k3" => let r := k3 (makeBytes n); s!"{r.size} {hash r}"
    | "k5" => let r := k5 (make n); s!"{r.size} {hash r}"
    | "m1" => let r := m1 (make n); s!"{r.size} {hash r}"
    | "m2" => let r := m2 (make n); s!"{r.size} {hash r}"
    | "m3" => let r := m3 (make n); s!"{r.size} {hash r}"
    | "m4" => let r := m4 (make n); s!"{r.size} {hash r}"
    | "m5" => let r := m5 (make n); s!"{r.size} {hash r}"
    | "s1" => toString (s1 (make n))
    | "s2" => toString (s2 (make n))
    | "s3" => toString (s3 (make n))
    | "s4" => toString (s4 (make n))
    | "j1" => toString (j1 (make n))
    | "j2" => toString (j2 (make n))
    | "j3" => toString (j3 (make n))
    | "j4" => toString (j4 (make n))
    | "j5" => toString (j5 (make n))
    | _ => "")
