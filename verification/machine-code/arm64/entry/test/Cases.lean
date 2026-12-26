import Entry.Sum
import Entry.User
import Entry.Boxed
import Entry.Name
import Rules.Boxes
import ArmLower.Compress

/-! Test cases for `harness.c`: the bytes of an entry, arguments, the status and the result.
`lake env lean --run test/Cases.lean FILE SEED PLANS [wrong | illegal | boxed | boxed-wrong | rules | words]` -/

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

/-! ## Entries for `emit c g`, on the slots of Lean arrays -/

/-- Functions as a user writes them, and the names of their plans. -/
def users : List (String × (Array UInt32 → Array UInt32)) := [
  ("ATErv3_0_v", fun xs => xs.filter fun x => x % 3 == 0),
  ("Lv100_mv7_", fun xs => (xs.filter (· < 100)).map (· * 7)),
  ("AEnv1_0_Mv1000_av1_", fun xs => (xs.filter fun x => x &&& 1 == 0 && x ≤ 1000).map (· + 1)),
  ("OErv3_0_Erv5_0_v", fun xs => xs.filter fun x => x % 3 == 0 || x % 5 == 0),
  ("CErv7_0_xv255_", fun xs => (xs.filter fun x => x % 7 != 0).map (· ^^^ 255)),
  ("Nv0_dv2_", fun xs => (xs.filter (· != 0)).map (· / 2)),
  ("Fv", fun xs => xs.filter fun _ => false),
  ("Tav1_", fun xs => xs.map (· + 1)),
  ("Tmv3_", fun xs => xs.map (· * 3)),
  ("Tsv1_", fun xs => xs.map (· - 1)),
  ("Taxv5_hv3_", fun xs => xs.map fun (x : UInt32) => (x ^^^ 5) + (x >>> (3 : UInt32))),
  ("TiLv10_v10_", fun xs => xs.map fun x => if x < 10 then x else 10),
  ("Tdv10_", fun xs => xs.map (· / 10)),
  ("Tolv5_hv27_", fun xs => xs.map fun (x : UInt32) => (x <<< (5 : UInt32)) ||| (x >>> (27 : UInt32))),
  ("TiErv2_0_dv2_amv3_1_", fun xs => xs.map fun x => if x % 2 == 0 then x / 2 else x * 3 + 1)]

def randConstant : G Nat := do
  match ← below 5 with
  | 0 => below 8
  | 1 => return 2 ^ (← below 32)
  | 2 => return 2 ^ 32 - 1 - (← below 4)
  | 3 => below 2000
  | _ => below (2 ^ 32)

def randTerm {m : Nat} : (depth : Nat) → (k : Kind) → G (Term m k)
  | 0, .word => do if (← below 2) = 0 then return .x else return .lit (← randConstant)
  | 0, .cond => return .cmp (← randCmp) .x (.lit (← randConstant))
  | d + 1, .word => do
    match ← below 8 with
    | 0 => randTerm 0 .word
    | 1 => return .ite (← randTerm d .cond) (← randTerm d .word) (← randTerm d .word)
    | 2 => return .bin (← pick [.div, .mod] .div) (← randTerm d .word) (.lit (← randConstant))
    | 3 => return .bin (← pick [.shl, .shr] .shl) (← randTerm d .word) (.lit (← below 32))
    | _ => return .bin (← pick [.add, .sub, .mul, .and, .or, .xor] .add) (← randTerm d .word) (← randTerm d .word)
  | d + 1, .cond => do
    match ← below 6 with
    | 0 => return .and (← randTerm d .cond) (← randTerm d .cond)
    | 1 => return .or (← randTerm d .cond) (← randTerm d .cond)
    | 2 => return .not (← randTerm d .cond)
    | _ => return .cmp (← randCmp) (← randTerm d .word) (← randTerm d .word)
where
  pick {α : Type} (l : List α) (a : α) : G α := return l.getD (← below l.length) a
  randCmp : G Cmp := pick [.eq, .ne, .lt, .le] .eq

/-- `2 * x + 1` in 8 bytes for each element: what is behind the header of a Lean array. -/
def slotsOf (xs : Array UInt32) : ByteArray := xs.foldl (fun b x => putWord b (2 * x.toNat + 1)) (.emptyWithCapacity (8 * xs.size))

/-- The number of results, the capacity, the slots of the results; the slots behind them are not specified. -/
def slotAnswer (n : Nat) (ys : Array UInt32) : ByteArray := putWord (putWord .empty ys.size) n ++ slotsOf ys

def File.addSlots (o : File) (code : ByteArray) (mode : Nat) (xs ys : Array UInt32) : File :=
  let f := putBytes (putWord (putWord (putWord (putBytes o.file code) mode) 1) 1) (slotsOf xs)
  { file := putBytes (putWord (putWord (putWord f 1) 2) (16 + 8 * xs.size)) (slotAnswer xs.size ys), cases := o.cases + 1, run := o.run + 1 }

/-- Any words, small ones, and words next to a power of two. -/
def randWords (n : Nat) : G (Array UInt32) := do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    let r ← below (2 ^ 32)
    a := a.push (UInt32.ofNat (match i % 4 with | 0 => r % 300 | 1 => 2 ^ (r % 33) + 2 ^ 32 - 2 + r / 64 % 4 | _ => r))
  return a

/-! ## Entries for `total g i` and `joined op g i` -/

/-- `boxed`, in time proportional to the size. -/
def slotted {α : Type} {n : Nat} [Word α n] (xs : Array α) : ByteArray :=
  let b := xs.foldl (fun b x => putWord b (tagged x)) (.emptyWithCapacity (8 * xs.size))
  if xs.size < 40 && b != boxed xs then panic! "slotted" else b

/-- A call of `p`, which is `mixPlan _ n op g i _`. The low bits of the result are those of `want`; what is above them is not specified, so that
comes from the loop itself. -/
def File.addWord {α β : Type} {n m : Nat} [Word α n] [Word β m] (o : File) (code : ByteArray) (whole : BitVec 64) (xs : Array α) (want : β) : G File := do
  unless whole.setWidth m = Word.bits want do throw (.userError "the loop is not the user's function")
  let f := putBytes (putWord (putWord (putWord (putBytes o.file code) 0) 1) 1) (slotted xs)
  return { file := putWord (putWord (putWord f 1) 0) whole.toNat, cases := o.cases + 1, run := o.run + 1 }

def randElements {α : Type} {n : Nat} [Word α n] (k : Nat) : G (Array α) :=
  return (← randWords k).map fun x => Word.word (x.toBitVec.setWidth n)

/-- Functions as a user writes them. -/
def adders : List (String × (Array UInt32 → UInt32)) := [
  ("total_u32_u32_0_v", fun xs => xs.foldl (· + ·) 0),
  ("total_u32_u32_7_mvv", fun xs => xs.foldl (fun a x => a + x * x) 7),
  ("total_u32_u32_0_iErv3_0_1_0_", fun xs => xs.foldl (fun a x => if x % 3 == 0 then a + 1 else a) 0),
  ("total_u32_u32_0_iErv3_0_v0_", fun xs => (xs.filter (· % 3 == 0)).foldl (· + ·) 0),
  ("total_u32_u32_0_dv10_", fun xs => xs.foldl (fun a x => a + x / 10) 0),
  ("join_xor_u32_u32_0_v", fun xs => xs.foldl (· ^^^ ·) 0),
  ("join_and_u32_u32_4294967295_v", fun xs => xs.foldl (· &&& ·) 0xffffffff),
  ("join_or_u32_u32_0_av1_", fun xs => xs.foldl (fun a x => a ||| (x + 1)) 0),
  ("join_min_u32_u32_4294967295_v", fun xs => xs.foldl min 0xffffffff),
  ("join_max_u32_u32_0_xv255_", fun xs => xs.foldl (fun a x => max a (x ^^^ 255)) 0)]

def wideAdders : List (String × (Array UInt32 → UInt64)) := [
  ("total_u32_u64_0_v", fun xs => xs.foldl (fun a x => a + x.toUInt64) 0),
  ("total_u32_u64_0_mvv", fun xs => xs.foldl (fun a x => a + x.toUInt64 * x.toUInt64) 0),
  ("total_u32_u64_0_iErv3_0_v0_", fun xs => xs.foldl (fun a x => if x % 3 == 0 then a + x.toUInt64 else a) 0),
  ("join_max_u32_u64_0_v", fun xs => xs.foldl (fun a x => max a x.toUInt64) 0)]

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

/-- Whether a statement reads blocks. -/
def blocks : Stmt → Bool
  | .seq a b | .ite _ a b => blocks a || blocks b
  | .for_ _ _ _ _ a | .alloc _ _ a | .while_ _ _ a => blocks a
  | .vload .. => true
  | _ => false

def hasVectors (p : Plan) : Bool := blocks p.base.body

/-- The number of the kernel, computed as the theorems say. -/
def numberOf (op : Mix) (m : Nat) (g : Term m .word) (i : Nat) (vectors : Bool) (xs : Array UInt32) : Option (BitVec 64) :=
  some <| gathered op (gatherTerm 32 op g vectors).den (op.start m i) (slotted xs) xs.size

/-- Seven sizes for a random body. -/
def some8 {α β : Type} {n m : Nat} [Word α n] [Word β m] (o : File) (op : Mix) (d i : Nat) : G (Option (File × Nat × Nat)) := do
  let g : Term m .word ← randTerm d .word
  let i := i % 2 ^ m
  let some p := (match op with | .add => makers.total n g i | .join op => makers.joined n op g i) | return none
  let some q := planOf? p.name | throw (.userError s!"{p.name} is no name")
  unless q.name = p.name do throw (.userError "another plan")
  let code ← codeOf p
  let mut o := o
  for k in [0, 1, 2, 3, 15, 16, 17, ← below 200] do
    let xs : Array α ← randElements k
    let whole := gathered op (gatherTerm n op g (hasVectors p)).den (op.start m i) (slotted xs) xs.size
    o ← o.addWord code whole xs (mixed op g i xs : β)
  return some (o, code.size, if hasVectors p then 1 else 0)

def main (args : List String) : IO Unit := do
  let path :: seed :: plans :: kind := args | throw (.userError "FILE SEED PLANS [wrong | illegal | boxed | boxed-wrong | rules | words]")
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
  let rules : G File := do
    let mut o : File := {}
    for (name, f) in users do
      let some p := planOf? ("emit_u32_" ++ name) | IO.println s!"emit_u32_{name}: no plan"; continue
      let c ← codeOf p
      let before := o.cases
      for n in (if name = "ATErv3_0_v" || name = "Tav1_" then sizes else sizes.filter (· < 10000)) ++ [2, 3, 4, 5, ← below 300, ← below 5000] do
        let xs ← randWords n
        for mode in [0, 1] do o := o.addSlots c mode xs (f xs)
      IO.println s!"{p.name}: {c.size} bytes, {o.cases - before} cases"
    let mut none_ := 0
    let mut size := 0
    let before := o.cases
    for i in [0:plans.toNat!] do
      let c ← if i % 3 = 0 then pure (.bool true) else randTerm (← below 3) .cond
      let g ← if i % 3 = 1 then pure .x else randTerm (← below 4) .word
      let some p := planOf? (emitName c g) | none_ := none_ + 1; continue
      let code ← codeOf p
      size := size + code.size
      for n in [0, 1, 2, 15, 16, 17, ← below 200] do
        let xs ← randWords n
        for mode in [0, 1] do o := o.addSlots code mode xs (emit c g xs)
    IO.println s!"random terms: {plans}, {none_} without a plan, {size} bytes of code, {o.cases - before} cases"
    return o
  let words : G File := do
    let mut o : File := {}
    let whole (name : String) (vectors : Bool) (xs : Array UInt32) : Option (BitVec 64) :=
      -- the number of the kernel, computed as the theorems say
      match name.splitOn "_" with
      | "total" :: _ :: m :: i :: rest => do
        let (g, _) ← Term.read (if m = "u64" then 64 else 32) 1000 .word ("_".intercalate rest).toList
        numberOf .add (if m = "u64" then 64 else 32) g (← i.toNat?) vectors xs
      | "join" :: op :: _ :: m :: i :: rest => do
        let op ← [Join.xor, .and, .or, .min, .max].find? (·.text == op)
        let (g, _) ← Term.read (if m = "u64" then 64 else 32) 1000 .word ("_".intercalate rest).toList
        numberOf (.join op) (if m = "u64" then 64 else 32) g (← i.toNat?) vectors xs
      | _ => none
    for (name, f) in adders do
      let some p := planOf? name | IO.println s!"{name}: no plan"; continue
      let c ← codeOf p
      let fast := hasVectors p
      for n in (if name = "total_u32_u32_0_v" then sizes else sizes.filter (· < 10000)) ++ [2, 3, 4, 5, 6, 7, 8, ← below 300, ← below 5000] do
        let xs ← randWords n
        let some w := whole name fast xs | throw (.userError name)
        o ← o.addWord c w xs (f xs)
      IO.println s!"{p.name}: {c.size} bytes, {if fast then "vectors" else "one at a time"}"
      (← IO.getStdout).flush
    for (name, f) in wideAdders do
      let some p := planOf? name | IO.println s!"{name}: no plan"; continue
      let c ← codeOf p
      let fast := hasVectors p
      for n in sizes.filter (· < 10000) ++ [2, 3, 4, 5, 6, 7, 8, ← below 300, ← below 5000] do
        let xs ← randWords n
        let some w := whole name fast xs | throw (.userError name)
        o ← o.addWord c w xs (f xs)
      IO.println s!"{p.name}: {c.size} bytes, {if fast then "vectors" else "one at a time"}"
      (← IO.getStdout).flush
    let mut size := 0
    let mut fast := 0
    let mut none_ := 0
    let before := o.cases
    for i in [0:plans.toNat!] do
      let op := [Mix.add, .add, .add, .join .xor, .join .and, .join .or, .join .min, .join .max].getD (← below 8) .add
      let d ← below 4
      let i0 ← rand64
      match i % 5 with
      | 0 => if let some (o', s, v) ← some8 o (α := UInt8) (β := UInt8) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
      | 1 => if let some (o', s, v) ← some8 o (α := UInt16) (β := UInt32) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
      | 2 => if let some (o', s, v) ← some8 o (α := UInt32) (β := UInt64) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
      | _ => if let some (o', s, v) ← some8 o (α := UInt32) (β := UInt32) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
    IO.println s!"random terms: {plans}, {fast} with vectors, {none_} without a plan, {size} bytes of code, {o.cases - before} cases"
    return o
  let (o, _) ← (match kind with | ["rules"] => rules | ["words"] => words | ["wrong"] => wrong | ["illegal"] => illegal | ["boxed"] => boxed | ["boxed-wrong"] => boxedWrong | _ => go).run (mkStdGen seed.toNat!)
  IO.FS.writeBinFile path o.file
