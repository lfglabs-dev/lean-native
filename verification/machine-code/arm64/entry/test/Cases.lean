import Entry.Sum
import Entry.User
import Entry.Boxed
import ArmLower.Compress

/-! Test cases for `harness.c`: the bytes of an entry, arguments, the status and the result.
`lake env lean --run test/Cases.lean FILE SEED PLANS [wrong | illegal | boxed | boxed-wrong]` -/

open Entry ArmLower Programs LeanNative.Loop LeanNative.Backend.TargetIR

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

def codeOf (p : Plan) : G ByteArray := do
  let some b := compile p | throw (.userError s!"{p.name} does not compile")
  return ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩

/-- Garbage in the open upper bits of a narrow word. -/
def putArg (b : ByteArray) : Arg → G ByteArray
  | .word w v => do return putWord (putWord b 0) ((v.toNat + 2 ^ w.bits * (← rand64)) % 2 ^ 64)
  | .bytes v => return putBytes (putWord b 1) v

/-- A call with real arrays. `want` is the result if it is known in another way than by `K.denote`. -/
def File.add (o : File) (p : Plan) (code : ByteArray) (mode : Nat) (xs : List Arg) (want : Option ByteArray := none) : G File := do
  let mut b := putWord (putWord (putBytes o.file code) mode) xs.length
  for x in xs do b ← putArg b x
  let run := p.guard.holds xs
  b := putWord b (if run then 1 else 0)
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
  return { file := b, cases := o.cases + 1, run := o.run + if run then 1 else 0 }

/-- A call with a size that the guard refuses, and with pointers to nothing. -/
def File.refused (o : File) (code : ByteArray) (mode size : Nat) (into : Bool) : File :=
  let b := putWord (putWord (putWord (putWord (putBytes o.file code) mode) 1) 2) size
  let b := putWord (putWord b 0) (if into then 1 else 0)
  let b := if into then putWord (putWord b 1) (size + 8) else putWord b 0
  { o with file := b, cases := o.cases + 1 }

def pushWord (b : ByteArray) (y : UInt32) : ByteArray :=
  b.push y.toUInt8 |>.push (y >>> 8).toUInt8 |>.push (y >>> 16).toUInt8 |>.push (y >>> 24).toUInt8

def bytesOfArray (xs : Array UInt32) : ByteArray := xs.foldl pushWord (.emptyWithCapacity (4 * xs.size))

/-- What the user's function gives, in the layout of the buffer. -/
def answer (xs : Array UInt32) : ByteArray :=
  let ys := multiplesOf3 xs
  let b := ys.foldl pushWord (.emptyWithCapacity (4 * xs.size + 8))
  putWord ((List.range (xs.size - ys.size)).foldl (fun b _ => pushWord b 0) b) ys.size

/-! ## `boxedPlan`: the words behind the last element are not specified -/

/-- The whole words of `b`. -/
def wordsOf (b : ByteArray) : Array UInt32 :=
  Array.ofFn (n := b.size / 4) fun i => ((List.range 4).foldr (fun j v => 256 * v + (b.get! (4 * i.val + j)).toNat) 0).toUInt32

/-- The number kept, the number read, and `2 * x + 1` for each element that Lean's `filter` keeps. -/
def boxedAnswer (p : Compact.Pred) (xs : Array UInt32) : ByteArray :=
  let ys := xs.filter p.keep
  ys.foldl (fun b y => putWord b (2 * y.toNat + 1)) (putWord (putWord (.emptyWithCapacity (16 + 8 * ys.size)) ys.size) xs.size)

/-- A call that runs. Only the bytes of `want` are compared. -/
def File.addBoxed (o : File) (code : ByteArray) (mode : Nat) (b want : ByteArray) : File :=
  let f := putBytes (putWord (putWord (putWord (putBytes o.file code) mode) 1) 1) b
  { file := putBytes (putWord (putWord (putWord f 1) 2) (16 + 8 * (b.size / 4))) want, cases := o.cases + 1, run := o.run + 1 }

/-- `by3` first; the others are for tests only. -/
def tests : List Compact.Pred := [by3, .dvd 7 0xb6db6db7, .eq 5, .ne 0, .lt 0x80000000, .le 9, .gt 0x7fffffff, .ge 0xfffffff0,
  .mask 1 0, .neg (.mask 6 2), .conj by3 (.lt 0xc0000000), .disj (.dvd 5 0xcccccccd) (.mask 3 3)]

def sizes : List Nat := [0, 1, 15, 16, 17, 1003, 1000003]

/-! ## Plans for tests only: they have no `Rule`, and their guards are any comparisons -/

def cmpOps : List LeanNative.Loop.CmpOp := [.eq, .ne, .ult, .ule, .slt, .sle]

def randGuard (params : Nat) : G Guard := do
  let mut g : Guard := []
  for _ in [0:(← below 4)] do
    g := ⟨← below params, cmpOps.getD (← below 6) .ult, BitVec.ofNat 64 (← oddWord)⟩ :: g
  return g

def bases : List (K × Option K) := [(sumK, none), (scaleK, none), (trialK, none), (gcdK, none), (filterK, none),
  (compact32K, some compress32K), (compact64K, some compress64K), (filterBase, some filterSve)]

def randArgs (k : K) : G (List Arg) := k.params.mapM fun
  | .bytes => return .bytes (← randBytes (8 * (← below 12)))
  | .word w => return .word w (BitVec.ofNat _ (← if k.name == trialK.name then below 300 else oddWord))

def main (args : List String) : IO Unit := do
  let path :: seed :: plans :: kind := args | throw (.userError "FILE SEED PLANS [wrong | illegal | boxed | boxed-wrong]")
  let go : G File := do
    let mut o : File := {}
    let c ← codeOf filterPlan
    IO.println s!"{filterPlan.name}: {c.size} bytes"
    for n in sizes ++ [← below 5000, ← below 5000, ← below 100000] do
      for share in if n < 10000 then [0, 3, 10] else [3] do
        let xs ← randArray n share
        let b := bytesOfArray xs
        if n < 2000 then
          unless filterBase.denote [.bytes b] == .buf (answer xs) && filterSve.denote [.bytes b] == .buf (answer xs) do
            throw (.userError "K.denote is not the user's function")
        for mode in [0, 1] do o ← o.add filterPlan c mode [.bytes b] (some (answer xs))
    -- sizes in bytes that are no multiple of 4
    for n in [1, 2, 3, 5, 63, 65, 66, 67, 1001] do for mode in [0, 1] do o ← o.add filterPlan c mode [.bytes (← randBytes n)]
    for n in [2 ^ 62, 2 ^ 62 + 4, 2 ^ 63, 2 ^ 64 - 16, 2 ^ 64 - 1, 2 ^ 62 + (← below (2 ^ 62))] do
      for mode in [0, 1] do o := o.refused c mode n true
    let c ← codeOf sumPlan
    IO.println s!"{sumPlan.name}: {c.size} bytes"
    for n in sizes do o ← o.add sumPlan c 0 [.bytes (← randBytes (8 * (if n < 10000 then n else 4003)))]
    IO.println s!"named entries: {o.cases} cases, {o.run} run"
    let mut size := 0
    for i in [0:plans.toNat!] do
      let (base, sve) := bases.getD (i % bases.length) (sumK, none)
      let p : Plan := { name := base.name, guard := ← randGuard base.params.length, base, sve }
      let c ← codeOf p
      size := size + c.size
      for mode in [0, 1, 0, 1] do o ← o.add p c mode (← randArgs base)
    IO.println s!"random guards: {plans} entries, {size} bytes of code; all: {o.cases} cases, {o.run} run"
    return o
  -- a refusal with status 2, a store before the guard, a run where the guard says no
  let wrong : G File := do
    let xs ← randArray 16 5
    let c ← codeOf filterPlan
    let b := bytesOfArray xs
    let last := c.size - 4
    let o := ({} : File).refused (c.set! (last - 4) (c.get! (last - 4) ^^^ 0x40)) 1 (2 ^ 62) true
    let store : ByteArray := ⟨#[0x5f, 0, 0, 0x39]⟩ -- strb wzr, [x2]
    let p := { filterPlan with guard := [⟨0, .ult, 8⟩] }
    let o ← o.add p (store ++ (← codeOf p)) 1 [.bytes b]
    o.add { filterPlan with guard := [⟨0, .ne, 64⟩] } c 1 [.bytes b]
  -- the SVE bit is set by force
  let illegal : G File := do
    let xs ← randArray 16 5
    ({} : File).add filterPlan (← codeOf filterPlan) 2 [.bytes (bytesOfArray xs)] (some (answer xs))
  let boxed : G File := do
    let mut o : File := {}
    for p in tests do
      unless p.good do throw (.userError "a wrong inverse")
      let c ← codeOf (boxedPlan "boxed" p)
      let before := o.cases
      let more := [2, 3, 4, 5, 6, 7, 8, ← below 5000, ← below 100000]
      for n in if p = by3 then sizes ++ more else [0, 1, 3, 4, 18, 301] do
        for share in if n < 10000 then [0, 3, 10] else [3] do
          -- also small numbers, so that every test keeps some
          let xs := (← randArray n share).mapIdx fun i x => if i % 4 = 1 then x % 16 else x
          for mode in [0, 1] do o := o.addBoxed c mode (bytesOfArray xs) (boxedAnswer p xs)
      for n in [1, 2, 3, 5, 63, 65, 66, 67, 1001] do
        let b ← randBytes n
        for mode in [0, 1] do o := o.addBoxed c mode b (boxedAnswer p (wordsOf b))
      for n in [2 ^ 60, 2 ^ 60 + 4, 2 ^ 62, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 60 + (← below (2 ^ 63))] do
        for mode in [0, 1] do o := o.refused c mode n true
      IO.println s!"boxed, {repr p}: {c.size} bytes, {o.cases - before} cases"
    return o
  -- a wrong last element, the code of another test
  let boxedWrong : G File := do
    let xs ← randArray 17 5
    let b := bytesOfArray (xs.push 3)
    let want := boxedAnswer by3 (xs.push 3)
    let o := ({} : File).addBoxed (← codeOf boxed3Plan) 0 b (want.set! (want.size - 1) 1)
    return o.addBoxed (← codeOf (boxedPlan "boxed" (.ne 0))) 0 b want
  let (o, _) ← (match kind with | ["wrong"] => wrong | ["illegal"] => illegal | ["boxed"] => boxed | ["boxed-wrong"] => boxedWrong | _ => go).run (mkStdGen seed.toNat!)
  IO.FS.writeBinFile path o.file
