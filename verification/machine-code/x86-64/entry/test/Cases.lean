import Entry.Sum
import Entry.User
import Entry.FilterProof
import X86Lower.Instances

/-! Test cases for `harness.c`: the bytes of an entry, arguments, the status and the result.
`lake env lean --run test/Cases.lean FILE SEED PLANS [wrong]` -/

open Entry X86Lower Programs LeanNative.Loop LeanNative.Backend.TargetIR

abbrev G := StateT StdGen IO

def below (n : Nat) : G Nat := do
  let (v, g) := randNat (← get) 0 (n - 1); set g; return v

def rand64 : G Nat := do return (← below (2 ^ 31)) + 2 ^ 31 * (← below (2 ^ 31)) + 2 ^ 62 * (← below 4)

/-- Small numbers, numbers near a power of two, any numbers. -/
def oddWord : G Nat := do
  match ← below 4 with
  | 0 => below 20
  | 1 => return (2 ^ (← below 65) + 2 ^ 64 - 2 + (← below 4)) % 2 ^ 64
  | _ => rand64

def randBytes (n : Nat) : G ByteArray := do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do b := b.push (UInt8.ofNat (← below 256))
  return b

/-- Words of which about `share` of 10 are multiples of 3. -/
def randArray (n share : Nat) : G (Array UInt32) := do
  let mut a := Array.emptyWithCapacity n
  for _ in [0:n] do
    let x ← below (2 ^ 32)
    let x := if (← below 10) < share then x / 3 * 3 else if x % 3 = 0 then x + 1 else x
    a := a.push (UInt32.ofNat x)
  return a

/-! ## The file -/

def putWord (b : ByteArray) (v : Nat) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (v / 256 ^ i))) b

def putBytes (b : ByteArray) (v : ByteArray) : ByteArray :=
  (List.range ((8 - v.size % 8) % 8)).foldl (fun b _ => b.push 0) (putWord b v.size ++ v)

structure File where
  file : ByteArray := .empty
  cases : Nat := 0
  run : Nat := 0
  fast : Nat := 0

def codeOf (p : Plan) : G ByteArray := do
  let some b := compile p | throw (.userError s!"{p.name} does not compile")
  return ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩

/-- Garbage in the open upper bits of a narrow word. -/
def putArg (b : ByteArray) : Arg → G ByteArray
  | .word w v => do return putWord (putWord b 0) ((v.toNat + 2 ^ w.bits * (← rand64)) % 2 ^ 64)
  | .bytes v => return putBytes (putWord b 1) v

/-- A call with real arrays and the feature word `word`. `want` is the result if it is known in another way than by `K.denote`. -/
def File.add (o : File) (p : Plan) (code : ByteArray) (word : Nat) (xs : List Arg) (want : Option ByteArray := none) : G File := do
  let mut b := putWord (putWord (putBytes o.file code) word) xs.length
  for x in xs do b ← putArg b x
  let has (fs : List X86.Feature) : Bool := covers (BitVec.ofNat 64 word) fs
  let run := p.guard.holds xs && has p.needs
  let fast := run && p.fast.any (has ·.2)
  -- the fast sum has no vectors for fewer than 18 words
  let short := p.base.name == sumK.name && xs.any fun | .bytes b => b.size < 8 * 18 | _ => false
  b := putWord (putWord b (if run then 1 else 0)) (if fast then (if short then 2 else 1) else if run && p.needs.contains .avx512f then 2 else 0)
  if run && want.isNone && !p.base.inBounds xs then throw (.userError s!"{p.name}: the guard is not enough")
  match p.base.out with
  | .word .. =>
    b := putWord (putWord b 0) (match if run then p.base.denote xs else .word .i64 0 with | .word _ v => v.toNat | .buf _ => 0)
  | _ =>
    let v := match want with
      | some v => v
      | none => match if run then p.base.denote xs else .buf (.mk (Array.replicate (p.base.outSize xs).toNat 0)) with
        | .buf v => v
        | .word .. => .empty
    b := putBytes (putWord (putWord b 1) 0) v
  return { file := b, cases := o.cases + 1, run := o.run + if run then 1 else 0, fast := o.fast + if fast then 1 else 0 }

/-- A call with a size that the guard refuses, and with pointers to nothing. -/
def File.refused (o : File) (code : ByteArray) (word size : Nat) : File :=
  let b := putWord (putWord (putWord (putWord (putBytes o.file code) word) 1) 2) size
  let b := putWord (putWord (putWord (putWord b 0) 0) 1) 1
  { o with file := putWord b (size + 8), cases := o.cases + 1 }

def pushWord (b : ByteArray) (y : UInt32) : ByteArray :=
  b.push y.toUInt8 |>.push (y >>> 8).toUInt8 |>.push (y >>> 16).toUInt8 |>.push (y >>> 24).toUInt8

def bytesOfArray (xs : Array UInt32) : ByteArray := xs.foldl pushWord (.emptyWithCapacity (4 * xs.size))

/-- What the user's function gives, in the layout of the buffer. -/
def answer (xs : Array UInt32) : ByteArray :=
  let ys := multiplesOf3 xs
  let b := ys.foldl pushWord (.emptyWithCapacity (4 * xs.size + 8))
  putWord ((List.range (xs.size - ys.size)).foldl (fun b _ => pushWord b 0) b) ys.size

def sizes : List Nat := [0, 1, 15, 16, 17, 1003, 1000003]

/-! ## Plans for tests only: they have no `Rule`, and their guards are any comparisons -/

def cmpOps : List LeanNative.Loop.CmpOp := [.eq, .ne, .ult, .ule, .slt, .sle]

def randGuard (params : Nat) : G Guard := do
  let mut g : Guard := []
  for _ in [0:(← below 4)] do
    g := ⟨← below params, cmpOps.getD (← below 6) .ult, BitVec.ofNat 64 (← oddWord)⟩ :: g
  return g

def bases : List (K × Option K) := [(sumK, some sumFast), (scaleK, none), (trialK, none), (gcdK, none), (filterK, none), (popK, none),
  (compact32K, none), (compact64K, none), (filterBase, some filterFast)]

/-- Feature words: that of this machine, of one without AVX-512, just what the fast filter needs, one bit less in two ways, and too
little for any filter. With `rand64`, garbage in the bits without a meaning. -/
def featureWords : List Nat := [0x3f, 0x7, 0x1b, 0x0b, 0x13, 0x2, 0x1, 0]

def garbage : G Nat := do return (← rand64) / 64 * 64

def randArgs (k : K) : G (List Arg) := k.params.mapM fun
  | .bytes => return .bytes (← randBytes (8 * (← below 12)))
  | .word w => return .word w (BitVec.ofNat _ (← if k.name == trialK.name then below 300 else oddWord))

def main (args : List String) : IO Unit := do
  let path :: seed :: plans :: kind := args | throw (.userError "FILE SEED PLANS [wrong]")
  let go : G File := do
    let mut o : File := {}
    let c ← codeOf filterPlan
    IO.println s!"{filterPlan.name}: {c.size} bytes"
    for n in sizes ++ [← below 5000, ← below 5000, ← below 100000] do
      for share in if n < 10000 then [0, 3, 10] else [3] do
        let xs ← randArray n share
        let b := bytesOfArray xs
        if n < 2000 then
          unless filterBase.denote [.bytes b] == .buf (answer xs) && filterFast.denote [.bytes b] == .buf (answer xs) do
            throw (.userError "K.denote is not the user's function")
        for w in if n < 10000 then featureWords else [0x3f, 0x7] do
          o ← o.add filterPlan c (w + (← garbage)) [.bytes b] (some (answer xs))
    -- sizes in bytes that are no multiple of 4
    for n in [1, 2, 3, 5, 63, 65, 66, 67, 1001] do for w in featureWords do o ← o.add filterPlan c w [.bytes (← randBytes n)]
    for n in [2 ^ 62, 2 ^ 62 + 4, 2 ^ 63, 2 ^ 64 - 16, 2 ^ 64 - 1, 2 ^ 62 + (← below (2 ^ 62))] do
      for w in featureWords do o := o.refused c w n
    let c ← codeOf sumPlan
    IO.println s!"{sumPlan.name}: {c.size} bytes"
    for n in sizes do
      let b ← randBytes (8 * (if n < 10000 then n else 4003))
      for w in featureWords do o ← o.add sumPlan c (w + (← garbage)) [.bytes b]
    IO.println s!"named entries: {o.cases} cases, {o.run} run, {o.fast} of them with the fast version"
    let mut (size, made) := (0, 0)
    for i in [0:plans.toNat!] do
      let (base, fast) := bases.getD (i % bases.length) (sumK, none)
      let p : Plan := { name := base.name, guard := ← randGuard base.params.length, base, needs := features base
                        fast := fast.map fun k => (k, features k) }
      let c ← codeOf p
      size := size + c.size
      made := made + 1
      for w in [0x3f, 0x7, 0x3f, featureWords.getD (← below 8) 0] do o ← o.add p c (w + (← garbage)) (← randArgs base)
    IO.println s!"random guards: {made} entries, {size} bytes of code; all: {o.cases} cases, {o.run} run, {o.fast} with the fast version"
    return o
  -- status 2 for a refusal, a store before the guard, a run where the guard says no, the other version
  let wrong : G File := do
    let xs ← randArray 16 5
    let c ← codeOf filterPlan
    let b := bytesOfArray xs
    let two : ByteArray := ⟨#[0xb8, 0, 0, 0, 0, 0xba, 2, 0, 0, 0, 0xc3]⟩ -- mov eax, 0; mov edx, 2; ret
    let o := ({} : File).refused two 0x3f (2 ^ 62)
    let store : ByteArray := ⟨#[0xc6, 0x02, 0]⟩ -- mov byte [rdx], 0
    let p := { filterPlan with guard := [⟨0, .ult, 8⟩] }
    let o ← o.add p (store ++ (← codeOf p)) 0x3f [.bytes b]
    let o ← o.add { filterPlan with guard := [⟨0, .ne, 64⟩] } c 0x3f [.bytes b]
    o.add { filterPlan with fast := none } c 0x3f [.bytes b] (some (answer xs))
  let (o, _) ← (if kind = ["wrong"] then wrong else go).run (mkStdGen seed.toNat!)
  IO.FS.writeBinFile path o.file
