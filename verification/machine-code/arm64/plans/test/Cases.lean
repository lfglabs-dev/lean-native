import Plans.EmitUser
import Plans.GatherUser
import Plans.Name
import Rules.Boxes

/-! Test cases for `../entry/test/harness.c`: the bytes of a plan, arguments, the status and the result. `cases FILE SEED COUNT KIND`, where
KIND is `arrays` (filters and maps), `words` (sums and other folds), `words-no-sve` (the same for a CPU without SVE) or `wrong` (cases that must fail), and COUNT the
number of random terms.
Every case is there twice: for the entry itself, with the address of the slots, and for `compileMoved`, the code that the theorems are about,
with the address of an array object.
Each expected result is that of the user's function in Lean. For a fold all 64 bits of x0 are compared, also those above the user's number;
there the version for SVE may differ from the other one, so there are two files. -/

open Entry ArmLower LeanNative.Loop LeanNative.Backend.TargetIR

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

/-- An entry, and the same behind the additions of `moves`. -/
structure Code where
  entry : ByteArray
  moved : ByteArray

/-- The additions for a plan: a filter and a map have two objects, a fold has one. -/
def movesOf (p : Plan) : Moves := match p.base.out with
  | .word .. => wordMoves
  | _ => objectMoves

def codeWith (moves : Moves) (p : Plan) : G Code := do
  let some a := Keep.compile p | throw (.userError s!"{p.name} does not compile")
  let some b := compileMoved moves p | throw (.userError s!"{p.name} does not compile with the additions")
  let array (b : Built) : ByteArray := ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩
  return { entry := array a, moved := array b }

def codeOf (p : Plan) : G Code := codeWith (movesOf p) p

/-- The bytes of an array object before its slots, with nothing that looks like a slot of a small number. -/
def header : ByteArray := ⟨Array.replicate 24 0x5a⟩

/-- One argument, an array: its slots, or the object. -/
def putArray (b : ByteArray) (object : Bool) (slots : ByteArray) : ByteArray :=
  let b := putWord b 1
  if object then putBytes (putWord (putWord b 3) header.size) (header ++ slots) else putBytes (putWord b 1) slots

/-- A call with a size that the guard refuses, and with pointers to nothing. -/
def File.refused (o : File) (code : Code) (mode size : Nat) : File :=
  let one (f code : ByteArray) : ByteArray :=
    let b := putWord (putWord (putWord (putWord (putBytes f code) mode) 1) 2) size
    putWord (putWord (putWord (putWord b 0) 1) 1) (size + 8)
  { o with file := one (one o.file code.entry) code.moved, cases := o.cases + 2 }

/-! ## Plans for `emit c g`, on the slots of Lean arrays -/

/-- Sizes in bytes that the guard refuses. -/
def tooLarge : List Nat := [2 ^ 60, 2 ^ 60 + 8, 2 ^ 63, 2 ^ 64 - 8]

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

/-- The second object has 8 bytes before its size. -/
def File.addSlots (o : File) (code : Code) (mode : Nat) (xs ys : Array UInt32) : File :=
  let slots := slotsOf xs
  let answer := slotAnswer xs.size ys
  let room := 16 + 8 * xs.size
  let one (f code : ByteArray) (object : Bool) : ByteArray :=
    let f := putWord (putArray (putWord (putBytes f code) mode) object slots) 1
    let f := if object then putWord (putWord (putWord (putWord f 3) 8) 0) (8 + room) else putWord (putWord (putWord f 2) 0) room
    putBytes f answer
  { file := one (one o.file code.entry false) code.moved true, cases := o.cases + 2, run := o.run + 2 }

def sizes : List Nat := [0, 1, 15, 16, 17, 1003, 1000003]

/-- Any words, small ones, and words next to a power of two. -/
def randWords (n : Nat) : G (Array UInt32) := do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    let r ← below (2 ^ 32)
    a := a.push (UInt32.ofNat (match i % 4 with | 0 => r % 300 | 1 => 2 ^ (r % 33) + 2 ^ 32 - 2 + r / 64 % 4 | _ => r))
  return a

/-! ## Plans for `total g i` and `joined op g i` -/

/-- `boxed`, in time proportional to the size. -/
def slotted {α : Type} {n : Nat} [Word α n] (xs : Array α) : ByteArray :=
  let b := xs.foldl (fun b x => putWord b (tagged x)) (.emptyWithCapacity (8 * xs.size))
  if xs.size < 40 && b != boxed xs then panic! "slotted" else b

/-- A call of `p`, which is `mixPlan _ n op g i _`. The low bits of the result are those of `want`; what is above them is not specified, so that
comes from the loop itself. -/
def File.addWord {α β : Type} {n m : Nat} [Word α n] [Word β m] (o : File) (code : Code) (whole : BitVec 64) (xs : Array α) (want : β) : G File := do
  unless whole.setWidth m = Word.bits want do throw (.userError "the loop is not the user's function")
  let slots := slotted xs
  let one (f code : ByteArray) (object : Bool) : ByteArray :=
    putWord (putWord (putWord (putArray (putWord (putBytes f code) 0) object slots) 1) 0) whole.toNat
  return { file := one (one o.file code.entry false) code.moved true, cases := o.cases + 2, run := o.run + 2 }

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

/-- Whether a statement reads blocks. -/
def blocks : Stmt → Bool
  | .seq a b | .ite _ a b => blocks a || blocks b
  | .for_ _ _ _ _ a | .alloc _ _ a | .while_ _ _ a => blocks a
  | .vload .. => true
  | _ => false

/-- Whether the version for this CPU, with SVE or without it, reads blocks. -/
def hasVectors (sve : Bool) (p : Plan) : Bool := blocks ((if sve then p.sve else none).getD p.base).body

/-- The number of the kernel, computed as the theorems say. -/
def numberOf (op : Mix) (m : Nat) (g : Term m .word) (i : Nat) (vectors : Bool) (xs : Array UInt32) : Option (BitVec 64) :=
  some <| gathered op (gatherTerm 32 op g vectors).den (op.start m i) (slotted xs) xs.size

/-- Seven sizes for a random body. -/
def some8 {α β : Type} {n m : Nat} [Word α n] [Word β m] (sve : Bool) (o : File) (op : Mix) (d i : Nat) : G (Option (File × Nat × Nat)) := do
  let g : Term m .word ← randTerm d .word
  let i := i % 2 ^ m
  let some p := (match op with | .add => planOf (.total n g i) | .join op => planOf (.joined n op g i)) | return none
  let some q := planOf? p.name | throw (.userError s!"{p.name} is no name")
  unless q.name = p.name do throw (.userError "another plan")
  let code ← codeOf p
  let mut o := o
  for k in [0, 1, 2, 3, 15, 16, 17, ← below 200] do
    let xs : Array α ← randElements k
    let whole := gathered op (gatherTerm n op g (hasVectors sve p)).den (op.start m i) (slotted xs) xs.size
    o ← o.addWord code whole xs (mixed op g i xs : β)
  return some (o, code.entry.size, if hasVectors sve p then 1 else 0)

/-- The plan with this name; if it is a filter for which the choice leaves out the loop with SVE, the plan with that loop too. -/
def bothPlans (name : String) : List Plan := match planOf? name with
  | none => []
  | some p => match Spec.read name with
    | some (.emit c g) => match p.sve, emitPlan? c g true with
      | none, some q => if q.sve.isSome then [p, q] else [p]
      | _, _ => [p]
    | _ => [p]

def main (args : List String) : IO Unit := do
  let [path, seed, count, kind] := args | throw (.userError "cases FILE SEED COUNT (arrays | words | words-no-sve | wrong)")
  let arrays : G File := do
    let mut o : File := {}
    for (name, f) in users do
      let plans := bothPlans ("emit_u32_" ++ name)
      if plans.isEmpty then IO.println s!"emit_u32_{name}: no plan"
      for p in plans do
        let c ← codeOf p
        let before := o.cases
        for n in (if name = "ATErv3_0_v" || name = "Tav1_" then sizes else sizes.filter (· < 10000)) ++ [2, 3, 4, 5, ← below 300, ← below 5000] do
          let xs ← randWords n
          for mode in [0, 1] do o := o.addSlots c mode xs (f xs)
        for n in tooLarge do for mode in [0, 1] do o := o.refused c mode n
        IO.println s!"{p.name}: {c.entry.size} bytes, {if p.sve.isSome then "SVE too, " else ""}{o.cases - before} cases"
    let mut none_ := 0
    let mut size := 0
    let mut left := 0
    let mut sve := 0
    let before := o.cases
    for i in [0:count.toNat!] do
      let c ← if i % 3 = 0 then pure (.bool true) else randTerm (← below 3) .cond
      let g ← if i % 3 = 1 then pure .x else randTerm (← below 4) .word
      let plans := bothPlans (emitName c g)
      if plans.isEmpty then none_ := none_ + 1
      if plans.length = 2 then left := left + 1
      if plans.any (·.sve.isSome) then sve := sve + 1
      for p in plans do
        let code ← codeOf p
        size := size + code.entry.size
        for n in [0, 1, 2, 15, 16, 17, ← below 200] do
          let xs ← randWords n
          for mode in [0, 1] do o := o.addSlots code mode xs (emit c g xs)
    IO.println s!"random terms: {count}, {none_} without a plan, {sve} with SVE ({left} of them left out by the choice), {size} bytes of code, {o.cases - before} cases"
    return o
  let words (sve : Bool) : G File := do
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
      let fast := hasVectors sve p
      for n in (if name = "total_u32_u32_0_v" then sizes else sizes.filter (· < 10000)) ++ [2, 3, 4, 5, 6, 7, 8, ← below 300, ← below 5000] do
        let xs ← randWords n
        let some w := whole name fast xs | throw (.userError name)
        o ← o.addWord c w xs (f xs)
      IO.println s!"{p.name}: {c.entry.size} bytes, {if fast then "vectors" else "one at a time"}"
      (← IO.getStdout).flush
    for (name, f) in wideAdders do
      let some p := planOf? name | IO.println s!"{name}: no plan"; continue
      let c ← codeOf p
      let fast := hasVectors sve p
      for n in sizes.filter (· < 10000) ++ [2, 3, 4, 5, 6, 7, 8, ← below 300, ← below 5000] do
        let xs ← randWords n
        let some w := whole name fast xs | throw (.userError name)
        o ← o.addWord c w xs (f xs)
      IO.println s!"{p.name}: {c.entry.size} bytes, {if fast then "vectors" else "one at a time"}"
      (← IO.getStdout).flush
    let mut size := 0
    let mut fast := 0
    let mut none_ := 0
    let before := o.cases
    for i in [0:count.toNat!] do
      let op := [Mix.add, .add, .add, .join .xor, .join .and, .join .or, .join .min, .join .max].getD (← below 8) .add
      let d ← below 4
      let i0 ← rand64
      match i % 5 with
      | 0 => if let some (o', s, v) ← some8 sve o (α := UInt8) (β := UInt8) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
      | 1 => if let some (o', s, v) ← some8 sve o (α := UInt16) (β := UInt32) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
      | 2 => if let some (o', s, v) ← some8 sve o (α := UInt32) (β := UInt64) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
      | _ => if let some (o', s, v) ← some8 sve o (α := UInt32) (β := UInt32) op d i0 then o := o'; size := size + s; fast := fast + v else none_ := none_ + 1
    IO.println s!"random terms: {count}, {fast} with vectors, {none_} without a plan, {size} bytes of code, {o.cases - before} cases"
    return o
  -- six cases with a wrong last slot, a wrong sum or the code of another filter, then three right ones, each with one whose additions are wrong
  let wrong : G File := do
    let xs := (← randWords 17).push 3
    let some p := planOf? "emit_u32_ATErv3_0_v" | throw (.userError "no plan")
    let some q := planOf? "emit_u32_Nv0_dv2_" | throw (.userError "no plan")
    let some t := planOf? "total_u32_u32_0_v" | throw (.userError "no plan")
    let ys := xs.filter (· % 3 == 0)
    let sum := xs.foldl (· + ·) 0
    let some whole := numberOf .add 32 .x 0 (hasVectors true t) xs | throw (.userError "no number")
    let o := ({} : File).addSlots (← codeOf p) 0 xs (ys.pop.push 6)
    let o ← o.addWord (← codeOf t) (whole + 1) xs (sum + 1)
    let o := o.addSlots (← codeOf q) 0 xs ys
    let o ← o.addWord (← codeWith [(0, 16)] t) whole xs sum
    let o := o.addSlots (← codeWith [(0, 16), (2, 8)] p) 0 xs ys
    return o.addSlots (← codeWith [(0, 24), (2, 0)] p) 0 xs ys
  let go ← match kind with
    | "arrays" => pure arrays | "words" => pure (words true) | "words-no-sve" => pure (words false) | "wrong" => pure wrong
    | _ => throw (.userError "no such kind")
  let (o, _) ← go.run (mkStdGen seed.toNat!)
  IO.println s!"all: {o.cases} cases, {o.run} run"
  IO.FS.writeBinFile path o.file
