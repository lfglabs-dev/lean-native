import Plans.EmitUser
import Plans.JoinUser
import Plans.Name

/-! Test cases for `../entry/test/harness.c`: the bytes of a plan, a feature word, an array, the status and the result.
`cases FILE SEED COUNT KIND`, where KIND is `arrays` (filters and maps), `words` (sums and other folds) or `wrong` (cases that must fail),
and COUNT the number of random terms. Each expected result is that of the user's function in Lean. -/

open Entry X86Lower LeanNative.Loop LeanNative.Backend.TargetIR

abbrev G := StateT StdGen IO

def below (n : Nat) : G Nat := do
  let (v, g) := randNat (← get) 0 (n - 1); set g; return v

def rand64 : G Nat := do return (← below (2 ^ 31)) + 2 ^ 31 * (← below (2 ^ 31)) + 2 ^ 62 * (← below 4)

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

structure Code where
  plan : Plan
  bytes : ByteArray

def codeOf (p : Plan) : G Code := do
  let some b := compile p | throw (.userError s!"{p.name} does not compile")
  return ⟨p, ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩⟩

/-- What the code adds to the argument in register `i`; the caller gives a pointer that is lower by so much. -/
def movedBy (p : Plan) (i : Nat) : Nat := ((p.moves.find? (·.1 = i)).map (·.2.toNat)).getD 0

/-- Feature words: that of this machine, one without AVX-512, too little for `popcnt`, and two between them. -/
def featureWords : List Nat := [0x3f, 0x7, 0x1f, 0x2, 0]

/-- `2 * x + 1` in 8 bytes for each element: what is behind the header of a Lean array. The same as `boxed`, in time proportional to the size. -/
def slotted {α : Type} {n : Nat} [Word α n] (xs : Array α) : ByteArray :=
  let b := xs.foldl (fun b x => putWord b (tagged x)) (.emptyWithCapacity (8 * xs.size))
  if xs.size < 40 && b != boxed xs then panic! "slotted" else b

def has (word : Nat) (fs : List X86.Feature) : Bool := covers (BitVec.ofNat 64 word) fs

/-- Whether the entry must run, and whether with AVX-512. -/
def choice (p : Plan) (word : Nat) : Bool × Bool :=
  let run := has word p.needs
  (run, run && p.fast.any (has word ·.2))

/-- One call up to the expected version. Above bit 6 the feature word is garbage. For fewer than 64 slots the round with vectors may not run,
so that the harness cannot see which version it was. -/
def File.call (o : File) (c : Code) (word : Nat) (slots : ByteArray) : G (File × ByteArray) := do
  let (run, fast) := choice c.plan word
  let b := putWord (putWord (putBytes o.file c.bytes) (word + (← rand64) / 64 * 64)) 1
  let b := putBytes (putWord (putWord b 1) (movedBy c.plan 0)) slots
  let version := if fast then (if slots.size < 8 * 64 then 2 else 1) else if run && c.plan.needs.contains .avx512f then 2 else 0
  let b := putWord (putWord b (if run then 1 else 0)) version
  return ({ file := .empty, cases := o.cases + 1, run := o.run + if run then 1 else 0, fast := o.fast + if fast then 1 else 0 }, b)

/-- A call for an array with a size that the guard refuses, and with pointers to nothing. A fold has no guard. -/
def File.refused (o : File) (c : Code) (word size : Nat) : File :=
  let b := putWord (putWord (putWord (putWord (putBytes o.file c.bytes) word) 1) 2) size
  { o with file := [0, 0, 1, 1, 0, 0, size + 16].foldl putWord b, cases := o.cases + 1 }

/-! ## Plans for `emit c g`, on the slots of Lean arrays -/

/-- Sizes in bytes that the guard refuses. -/
def tooLarge : List Nat := [2 ^ 62, 2 ^ 62 + 8, 2 ^ 63, 2 ^ 64 - 8]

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

/-- The number of results, the capacity, the slots of the results; the slots behind them are not specified. -/
def File.addSlots (o : File) (c : Code) (word : Nat) (xs ys : Array UInt32) : G File := do
  let (o, b) ← o.call c word (slotted xs)
  let answer := putWord (putWord .empty ys.size) xs.size ++ slotted ys
  let all := answer ++ ⟨Array.replicate (8 * (xs.size - ys.size)) 0⟩
  let b := putWord (putWord (putWord b 1) 0) (movedBy c.plan 2)
  return { o with file := putBytes (putWord b (if (choice c.plan word).1 then answer.size else 0)) all }

def sizes : List Nat := [0, 1, 15, 16, 17, 1003, 1000003]

/-- Any words, small ones, and words next to a power of two. -/
def randWords (n : Nat) : G (Array UInt32) := do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    let r ← below (2 ^ 32)
    a := a.push (UInt32.ofNat (match i % 4 with | 0 => r % 300 | 1 => 2 ^ (r % 33) + 2 ^ 32 - 2 + r / 64 % 4 | _ => r))
  return a

/-! ## Plans for `total g i` and `joined op g i` -/

/-- A call of a fold. The low bits of the result are those of `want`; what is above them is not specified, so that comes from the loop itself. -/
def File.addWord {α β : Type} {n m : Nat} [Word α n] [Word β m] (o : File) (c : Code) (word : Nat) (xs : Array α) (want : β) (more : Nat := 0) :
    G File := do
  let slots := slotted xs
  let (run, fast) := choice c.plan word
  let k := if fast then (c.plan.fast.map (·.1)).getD c.plan.base else c.plan.base
  let r := match if run then k.denote [.bytes slots] else .word .i64 0 with | .word _ v => v.toNat | .buf _ => 0
  if run && BitVec.ofNat m r != Word.bits want then throw (.userError s!"{c.plan.name}: the loop is not the user's function")
  let (o, b) ← o.call c word slots
  return { o with file := putWord (putWord b 0) (r + more) }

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

/-- Eight sizes for a random body. -/
def some8 {α β : Type} {n m : Nat} [Word α n] [Word β m] (o : File) (op : Option Join) (d i : Nat) : G (Option (File × Nat)) := do
  let g : Term m .word ← randTerm d .word
  let i := i % 2 ^ m
  let s : Spec := match op with | none => .total n g i | some op => .joined n op g i
  let some p := planOf s | return none
  let some q := planOf? p.name | throw (.userError s!"{p.name} is no name")
  unless q.name = p.name do throw (.userError "another plan")
  let c ← codeOf p
  let mut o := o
  for k in [0, 1, 2, 7, 8, 9, 65, ← below 200] do
    let xs : Array α ← randElements k
    for w in [0x3f, 0x7] do
      o ← o.addWord c w xs (match op with | none => total g i xs | some op => joined op g i xs : β)
  return some (o, c.bytes.size)

def main (args : List String) : IO Unit := do
  let [path, seed, count, kind] := args | throw (.userError "cases FILE SEED COUNT (arrays | words | wrong)")
  let arrays : G File := do
    let mut o : File := {}
    for (name, f) in users do
      let some p := planOf? ("emit_u32_" ++ name) | throw (.userError s!"emit_u32_{name}: no plan")
      let c ← codeOf p
      let before := o.cases
      for n in (if name = "ATErv3_0_v" || name = "Tav1_" then sizes else sizes.filter (· < 10000)) ++ [2, 3, 7, 8, 9, 63, 64, 65, ← below 300, ← below 5000] do
        let xs ← randWords n
        for w in featureWords do o ← o.addSlots c w xs (f xs)
      for n in tooLarge do for w in featureWords do o := o.refused c w n
      IO.println s!"{p.name}: {c.bytes.size} bytes, {o.cases - before} cases"
    let mut none_ := 0
    let mut size := 0
    let before := o.cases
    for i in [0:count.toNat!] do
      let c ← if i % 3 = 0 then pure (.bool true) else randTerm (← below 3) .cond
      let g ← if i % 3 = 1 then pure .x else randTerm (← below 4) .word
      let some p := planOf? (emitName c g) | none_ := none_ + 1; continue
      let code ← codeOf p
      size := size + code.bytes.size
      for n in [0, 1, 7, 8, 9, 65, ← below 200] do
        let xs ← randWords n
        for w in [0x3f, 0x7] do o ← o.addSlots code w xs (emit c g xs)
    IO.println s!"random terms: {count}, {none_} without a plan, {size} bytes of code, {o.cases - before} cases"
    return o
  let words : G File := do
    let mut o : File := {}
    let named {β : Type} {m : Nat} [Word β m] (o : File) (name : String) (f : Array UInt32 → β) : G File := do
      let some p := planOf? name | throw (.userError s!"{name}: no plan")
      let c ← codeOf p
      let mut o := o
      for n in sizes.filter (· < 10000) ++ [2, 3, 7, 8, 9, 63, 64, 65, ← below 300, ← below 5000] do
        let xs ← randWords n
        for w in featureWords do o ← o.addWord c w xs (f xs)
      IO.println s!"{p.name}: {c.bytes.size} bytes"
      return o
    for (name, f) in adders do o ← named o name f
    for (name, f) in wideAdders do o ← named o name f
    let mut size := 0
    let mut none_ := 0
    let before := o.cases
    for i in [0:count.toNat!] do
      let op := [none, none, none, some Join.xor, some .and, some .or, some .min, some .max].getD (← below 8) none
      let d ← below 4
      let i0 ← rand64
      let r ← match i % 5 with
        | 0 => some8 o (α := UInt8) (β := UInt8) op d i0
        | 1 => some8 o (α := UInt16) (β := UInt32) op d i0
        | 2 => some8 o (α := UInt32) (β := UInt64) op d i0
        | _ => some8 o (α := UInt32) (β := UInt32) op d i0
      match r with
      | some (o', s) => o := o'; size := size + s
      | none => none_ := none_ + 1
    IO.println s!"random terms: {count}, {none_} without a plan, {size} bytes of code, {o.cases - before} cases"
    return o
  -- wrong: the last slot, a sum, the code of another filter, the version without vectors where the other is said; then two right ones
  let wrong : G File := do
    let xs := (← randWords 99).push 3
    let plan (name : String) : G Code := do
      let some p := planOf? name | throw (.userError "no plan")
      codeOf p
    let p ← plan "emit_u32_ATErv3_0_v"
    let q ← plan "emit_u32_Nv0_dv2_"
    let t ← plan "total_u32_u32_0_v"
    let ys := xs.filter (· % 3 == 0)
    let sum := xs.foldl (· + ·) 0
    let o ← ({} : File).addSlots p 0x3f xs (ys.pop.push 6)
    let o ← o.addWord t 0x3f xs sum 1
    let o ← o.addSlots ⟨p.plan, q.bytes⟩ 0x3f xs ys
    let slow ← codeOf { p.plan with fast := none }
    let o ← o.addSlots ⟨p.plan, slow.bytes⟩ 0x3f xs ys
    let o ← o.addSlots p 0x3f xs ys
    o.addWord t 0x3f xs sum
  let go ← match kind with
    | "arrays" => pure arrays | "words" => pure words | "wrong" => pure wrong
    | _ => throw (.userError "no such kind")
  let (o, _) ← go.run (mkStdGen seed.toNat!)
  IO.println s!"all: {o.cases} cases, {o.run} run, {o.fast} with the fast version"
  IO.FS.writeBinFile path o.file
