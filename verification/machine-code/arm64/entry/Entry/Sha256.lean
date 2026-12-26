/-!
# SHA-256

FIPS 180-4, as a pure function on byte arrays. Only for receipts: no theorem depends on it. The kernel checks two of
the published examples; `test/run.sh` compares it with `sha256sum`.
-/

namespace Entry.Sha256

def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def start : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The message, a one bit, zeros, and the length in bits: a multiple of 64 bytes. -/
def pad (b : ByteArray) : ByteArray :=
  let zeros := (List.range ((119 - b.size % 64) % 64)).foldl (fun b _ => b.push 0) (b.push 0x80)
  (List.range 8).foldl (fun a i => a.push (UInt8.ofNat ((8 * b.size) >>> (8 * (7 - i))))) zeros

def word (b : ByteArray) (o : Nat) : UInt32 :=
  (b.get! o).toUInt32 <<< 24 ||| (b.get! (o + 1)).toUInt32 <<< 16 ||| (b.get! (o + 2)).toUInt32 <<< 8 |||
    (b.get! (o + 3)).toUInt32

def schedule (b : ByteArray) (o : Nat) : Array UInt32 :=
  (List.range 48).foldl (fun w i =>
    let x := w.getD (i + 1) 0
    let y := w.getD (i + 14) 0
    w.push (w.getD i 0 + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + w.getD (i + 9) 0 +
      (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10))))
    ((List.range 16).foldl (fun w i => w.push (word b (o + 4 * i))) #[])

def compress (b : ByteArray) (h : Array UInt32) (o : Nat) : Array UInt32 :=
  let w := schedule b o
  let r := (List.range 64).foldl (fun s i =>
    let a := s.getD 0 0; let e := s.getD 4 0
    let t1 := s.getD 7 0 + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& s.getD 5 0) ^^^ (~~~e &&& s.getD 6 0)) +
      constants.getD i 0 + w.getD i 0
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) +
      ((a &&& s.getD 1 0) ^^^ (a &&& s.getD 2 0) ^^^ (s.getD 1 0 &&& s.getD 2 0))
    #[t1 + t2, a, s.getD 1 0, s.getD 2 0, s.getD 3 0 + t1, e, s.getD 5 0, s.getD 6 0]) h
  Array.zipWith (· + ·) h r

def hash (b : ByteArray) : Array UInt32 :=
  let p := pad b
  (List.range (p.size / 64)).foldl (fun h i => compress p h (64 * i)) start

/-- 64 hexadecimal digits. -/
def hex (b : ByteArray) : String :=
  String.ofList ((hash b).toList.flatMap fun w => (List.range 8).map fun i =>
    Nat.digitChar ((w.toNat >>> (4 * (7 - i))) % 16))

example : hash .empty = #[0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855] := by
  decide +kernel

/-- "abc" -/
example : hash ⟨#[0x61, 0x62, 0x63]⟩ =
    #[0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad] := by
  decide +kernel

end Entry.Sha256
