import X86Lower.Instances
import X86Lower.FastInstances

/-! Test cases for `harness.c`: compiled bytes, arguments and the value of `K.denote`.
`lake env lean --run test/Cases.lean FILE SEED PROGRAMS`; with `wrong` for PROGRAMS, six cases of wrong
code that the harness must report. -/

open X86Lower Programs LeanNative.Loop LeanNative.Backend.TargetIR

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

/-! ## The file -/

def putWord (b : ByteArray) (v : Nat) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (v / 256 ^ i))) b

def putBytes (b : ByteArray) (v : ByteArray) : ByteArray :=
  (List.range ((8 - v.size % 8) % 8)).foldl (fun b _ => b.push 0) (putWord b v.size ++ v)

structure Out' where
  file : ByteArray := .empty
  cases : Nat := 0
  refused : Nat := 0
  outside : Nat := 0
  size : Nat := 0

/-- Garbage in the open upper bits of a narrow word. -/
def putArg (b : ByteArray) : Arg → G ByteArray
  | .word w v => do return putWord (putWord b 0) ((v.toNat + 2 ^ w.bits * (← rand64)) % 2 ^ 64)
  | .bytes v => return putBytes (putWord b 1) v

def Out'.add (o : Out') (k : K) (code : List (BitVec 8)) (xs : List Arg) : G Out' := do
  if !k.inBounds xs then return { o with outside := o.outside + 1 }
  let mut b := putBytes o.file ⟨(code.map UInt8.ofBitVec).toArray⟩
  b := putWord b xs.length
  for x in xs do b ← putArg b x
  match k.denote xs with
  | .word _ v => b := putWord (putWord b 0) v.toNat
  | .buf v => b := putBytes (putWord b 1) v
  return { o with file := b, cases := o.cases + 1 }

/-! ## Random programs of the supported subset -/

def widths : List IntWidth := [.i8, .i16, .i32, .i64]

def randWidth : G IntWidth := do return widths.getD (← below 4) .i64

def binOps : List LeanNative.Loop.BinOp :=
  [.add, .sub, .mul, .udiv, .urem, .and_, .or_, .xor, .shl, .lshr, .ashr]
def cmpOps : List LeanNative.Loop.CmpOp := [.eq, .ne, .ult, .ule, .slt, .sle]

/-- Variables 0 to 3 of each width; 0 and 1 of width 64 are the sizes of the arrays. -/
partial def randExp (depth : Nat) (w : IntWidth) : G (Exp w) := do
  if depth = 0 then
    if (← below 3) = 0 then return .lit (BitVec.ofNat _ (← oddWord)) else return .var (← below 4)
  if h : w = .i64 then
    if (← below 12) = 0 then return h ▸ .popcount (← randExp (depth - 1) .i64)
  match ← below 10 with
  | 0 => randExp 0 w
  | 1 | 2 | 3 | 4 | 5 => return .bin (binOps.getD (← below 11) .add) (← randExp (depth - 1) w) (← randExp (depth - 1) w)
  | 6 | 7 => do
    let c ← randCond (depth - 1)
    return .sel c (← randExp (depth - 1) w) (← randExp (depth - 1) w)
  | _ => do
    let v ← randWidth
    return .conv ((← below 2) = 0) w (← randExp (depth - 1) v)
where
  randCond (depth : Nat) : G (Exp .i1) := do
    let v ← randWidth
    let c := Exp.cmp (cmpOps.getD (← below 6) .eq) (← randExp depth v) (← randExp depth v)
    if depth > 0 ∧ (← below 4) = 0 then return .bin .xor c (← randCond (depth - 1)) else return c

def randCond := randExp.randCond

/-- An offset below 57, so that a word fits into 64 bytes. -/
def randOff : G (Exp .i64) := do
  return .bin .urem (← randExp 1 .i64) (.lit 57)

/-- Vectors of `bits` bits, or masks. -/
partial def randVExp (bits depth n : Nat) (w : IntWidth) : G (VExp n w) := do
  if depth = 0 then
    if (← below 3) > 0 then return .var (← below 2)
    if w = .i1 then return .splat (.lit (BitVec.ofNat _ (← below 2))) else return .splat (← randExp 1 w)
  let wide : IntWidth := if bits = 32 * n then .i32 else .i64
  let again (w : IntWidth) := randVExp bits (depth - 1) n w
  match ← below (if n = 8 then 5 else 6) with  -- `compress` has 2, 4 or 16 lanes
  | 0 => return .bin ([VBin.and_, .or_, .xor].getD (← below 3) .xor) (← again w) (← again w)
  | 1 =>
    if w = .i1 then return .bin .xor (← again w) (← again w)
    else if (← below 3) = 0 then
      return .bin ([VBin.shl, .lshr, .ashr].getD (← below 3) .shl) (← again w) (.splat (.lit (BitVec.ofNat _ (← below w.bits))))
    else return .bin ([VBin.add, .sub, .mul].getD (← below 3) .add) (← again w) (← again w)
  | 2 =>
    let op := cmpOps.getD (← below 6) .eq
    if w = .i1 then return .sel op (← again wide) (← again wide) (.splat (.lit (BitVec.ofNat _ 1))) (.splat (.lit (BitVec.ofNat _ 0)))
    else return .sel op (← again wide) (← again wide) (← again w) (← again w)
  | 3 => return .sel .ne (← again .i1) (.splat (.lit 0#1)) (← again w) (← again w)
  | 4 =>
    let d ← below n
    if (← below 2) = 0 then return .shuffle ((List.range n).map fun i => (i + d) % n) (← again w) (.var 0)
    else return .shuffle ((List.range n).map (· + d)) (← again w) (← again w)
  | _ => return .compress (← again .i1) (← again w)

def randVec (bits : Nat) (into : Bool) : G Stmt := do
  let (n, w) := if (← below 2) = 0 then (bits / 32, IntWidth.i32) else (bits / 64, .i64)
  let off : Exp .i64 := .bin .urem (← randExp 1 .i64) (.lit (BitVec.ofNat _ (65 - bits / 8)))
  match ← below (if into then 6 else 5) with
  | 0 => return .vload n w (← below 2) (if into ∧ (← below 2) = 0 then .priv 0 else .inp 0) off
  | 1 => return .vset n .i1 (← below 2) (← randVExp bits 2 n .i1)
  | 2 => return .vset n w (← below 2) (← randVExp bits 2 n w)
  | 3 | 4 => return .lane n w (2 + (← below 2)) (← randVExp bits 1 n w) (← below n)
  | _ => return .vstore n w 0 off (← randVExp bits 1 n w)

/-- What the bodies of filters and folds are made of: a test, with a comparison of bits with 0 more often than not, and with it a compression and
a count of the same lanes, or a sum with the word that changes nothing where the test fails, mostly; or min and max. -/
def randShape (bits : Nat) (into : Bool) : G Stmt := do
  let (n, w) := if (← below 2) = 0 then (bits / 32, IntWidth.i32) else (bits / 64, .i64)
  let word := randVExp bits 1 n w
  let splat (v : Nat) : VExp n w := .splat (.lit (BitVec.ofNat _ v))
  let test {v : IntWidth} (t e : VExp n v) : G (VExp n v) := do
    let op := cmpOps.getD (← below 6) .eq
    let zero := cmpOps.getD (← below 2) .eq
    match ← below 6 with
    | 0 | 1 => return .sel op (← word) (← word) t e
    | 2 => return .sel zero (← word) (splat 0) t e
    | _ => return .sel zero (.bin .and_ (← word) (← word)) (splat 0) t e
  let v ← below 2
  match ← below 4 with
  | 0 => do
    let m := Stmt.vset n .i1 0 (← test (.splat (.lit (BitVec.ofNat _ 1))) (.splat (.lit (BitVec.ofNat _ 0))))
    let count := Stmt.count n .i1 (2 + (← below 2)) (.var 0)
    let c : VExp n w := .compress (.var 0) (← word)
    let keep := if into then Stmt.vstore n w 0 (c64 0) c else .vset n w v c
    return if w = .i64 ∨ n ≠ 8 then block [m, keep, count] else .seq m count
  | 1 => return .count n w (2 + (← below 2)) (← word)
  | 2 =>
    let op := [VBin.umin, .umax].getD (← below 2) .umin
    return .vset n w v (.bin op (.var v) (← word))
  | _ =>
    let op := [VBin.add, .sub, .mul, .and_, .or_, .xor, .umin, .umax].getD (← below 8) .add
    let all := 2 ^ w.bits - 1
    let unit := match op with | .and_ | .umin => all | .mul => 1 | _ => 0
    let other := [0, 1, all].getD (← below 3) 0
    let e := if (← below 6) = 0 then other else unit
    return .vset n w v (.bin op (.var v) (← test (← word) (splat e)))

/-- Loops at level `l` use counters 10 + l and 20 + l, which no other statement sets. -/
partial def randStmt (bits : Nat) (into : Bool) (l depth : Nat) : G Stmt := do
  if depth = 0 then
    if (← below 2) = 0 then
      if (← below 3) = 0 then return ← randShape bits into
      return ← randVec bits into
    match ← below (if into then 4 else 3) with
    | 0 | 1 => do let w ← randWidth; return .set w (2 + (← below 2)) (← randExp 2 w)
    | 2 => do let w ← randWidth; return .load w (2 + (← below 2)) (if into ∧ (← below 2) = 0 then .priv 0 else .inp 0) (← randOff)
    | _ => do let w ← randWidth; return .store w 0 (← randOff) (← randExp 1 w)
  match ← below 6 with
  | 0 | 1 | 2 => return .seq (← randStmt bits into l (depth - 1)) (← randStmt bits into l (depth - 1))
  | 3 => return .ite (← randCond 1) (← randStmt bits into l (depth - 1)) (← randStmt bits into l (depth - 1))
  | 4 => do
    let b ← randStmt bits into (l + 1) (depth - 1)
    let b := if (← below 2) = 0 then Stmt.seq b (set 3 (v64 3 + v64 (10 + l))) else b
    return .for_ (10 + l) (c64 (← below 4)) (.bin .urem (← randExp 1 .i64) (c64 9)) (c64 (1 + (← below 3))) b
  | _ => do
    let b ← randStmt bits into (l + 1) (depth - 1)
    let c := v64 (20 + l)
    return .seq (set (20 + l) (c64 (← below 6)))
      (.while_ (c64 10) (.cmp .ne c (c64 0)) (.seq (set (20 + l) (c - c64 1)) b))

def randK : G K := do
  let into := (← below 2) = 0
  let bits := 128 * 2 ^ (← below 3)
  let body ← randStmt bits into 0 4
  let w ← randWidth
  let e ← randExp 2 w
  return { name := "random", params := [.bytes, .word .i64, .word (← randWidth)], body
           out := if into then .into (c64 64) else .word w e }

/-! ## Random loops that `widen` takes -/

/-- Computed lane by lane from the words `vars`. -/
partial def randLane (vars : List Nat) (depth : Nat) : G (Exp .i64) := do
  if depth = 0 then
    if (← below 4) = 0 then return .lit (BitVec.ofNat _ (← oddWord)) else return .var (vars.getD (← below vars.length) 0)
  let again := randLane vars (depth - 1)
  match ← below 5 with
  | 0 => return .bin ([LeanNative.Loop.BinOp.shl, .lshr, .ashr].getD (← below 3) .shl) (← again) (c64 (← below 64))
  | 1 => return .sel (.cmp (cmpOps.getD (← below 6) .eq) (← again) (← again)) (← again) (← again)
  | _ => return .bin ([LeanNative.Loop.BinOp.add, .sub, .mul, .and_, .or_, .xor].getD (← below 6) .add) (← again) (← again)

/-- Word 10 counts, 11 may be loaded, 12 and 13 are set, and 14 and 15 are sums. All of them are used at the end, so
the values after the last round count too. -/
def randLoop : G K := do
  let load := (← below 2) = 0
  let vars := [0, 1, 2, 10] ++ if load then [11, 11] else []
  let a ← randLane vars 2
  let b ← randLane (12 :: vars) 2
  let c ← randLane ((if (← below 8) = 0 then [12, 13] else [12]) ++ vars) 1  -- 13 is from the round before
  let d ← randLane (12 :: 13 :: vars) 2
  let body := block ((if load then [.load .i64 11 (.inp 0) (.bin .shl (v64 10) (c64 3))] else []) ++
    [set 12 a, set 14 (v64 14 + c), set 13 b, set 15 (v64 15 + d)])
  let start ← if load ∨ (← below 4) > 0 then below 4 else (2 ^ 60 - 40 + ·) <$> below 80
  let stop ← if load then pure (lshr (v64 0) 3) else pure (c64 start + .bin .urem (v64 1) (c64 (1 + (← below 90))))
  return { name := "loop", params := [.bytes, .word .i64, .word .i64]
           body := .seq (set 14 (v64 2)) (.for_ 10 (c64 start) stop (c64 1) body)
           out := .word .i64 (.bin .xor (.bin .xor (v64 14) (c64 3 * v64 15)) (c64 5 * v64 12 + c64 7 * v64 13)) }

/-- The same with a store in each round, in the place of the sums. The values after the last round are stored behind. -/
def randStore : G K := do
  let load := (← below 4) > 0
  let vars := [0, 1, 2, 10] ++ if load then [11, 11] else []
  let a ← randLane vars 2
  let b ← randLane ((if (← below 8) = 0 then [12, 13] else [12]) ++ vars) 2
  let e ← randLane (12 :: 13 :: vars) 2
  let body := block ((if load then [.load .i64 11 (.inp 0) (.bin .shl (v64 10) (c64 3))] else []) ++
    [set 12 a, set 13 b, .store .i64 0 (.bin .shl (v64 10) (c64 3)) e])
  let stop := lshr (v64 0) 3
  return { name := "store", params := [.bytes, .word .i64, .word .i64]
           body := .seq (.for_ 10 (c64 (← below 4)) stop (c64 1) body)
             (.store .i64 0 (.bin .shl stop (c64 3)) (.bin .xor (v64 12) (c64 7 * v64 13)))
           out := .into (.bin .shl stop (c64 3) + c64 8) }

/-! ## Random loops that fill the buffer -/

/-- One or two stores in each round, one behind the other. Most of the programs write all of the buffer; the others
start late, leave a store out, store in one case only, or have a longer buffer. The harness fills the buffer with 0xcc before the call. -/
def randFill : G K := do
  let w ← randWidth
  let s := match w with | .i8 => 0 | .i16 => 1 | .i32 => 2 | _ => 3
  let w := match w with | .i8 => .i8 | .i16 => .i16 | .i32 => .i32 | _ => IntWidth.i64
  let u ← below 2
  let fault ← below 11
  let at_ (j : Nat) : Exp .i64 := .bin .shl (v64 10) (c64 (s + u)) + c64 (2 ^ s * j)
  let one (j : Nat) : G Stmt := do
    let a := Stmt.store w 0 (at_ j) (← randExp 2 w)
    let e ← randExp 1 w
    let b := if fault = 0 then .skip else .store w 0 (at_ j) e
    match ← below 4 with
    | 0 => return .ite (← randCond 1) a b
    | _ => return a
  let mut body := Stmt.seq (.load .i64 2 (.inp 0) (.bin .shl (v64 10) (c64 3))) (← one 0)
  if u = 1 ∧ fault ≠ 1 then body := .seq body (← one 1)
  let rounds := lshr (v64 1) 3
  let size : Exp .i64 := .bin .shl rounds (c64 (s + u))
  let tail := (← below 2) = 0
  let last ← randExp 1 .i64
  let main := Stmt.seq (set 1 (v64 0)) (.for_ 10 (c64 (if fault = 2 then 1 else 0)) rounds (c64 1) body)
  return { name := "fill", params := [.bytes, .word .i64, .word .i64]
           body := if tail then .seq main (.store .i64 0 size last) else main
           out := .into (.bin .shl (lshr (v64 0) 3) (c64 (s + u)) + c64 ((if tail then 8 else 0) + if fault = 3 then 8 else 0)) }

/-! ## All cases -/

def sizes : List Nat := [0, 1, 2, 15, 16, 17, 1003]

def main (args : List String) : IO Unit := do
  let [path, seed, programs] := args | throw (.userError "FILE SEED PROGRAMS")
  let go : G Out' := do
    let mut o : Out' := {}
    let need (k : K) : G (List (BitVec 8)) := match compile k with
      | some b => return b
      | none => throw (.userError s!"{k.name} does not compile")
    let c ← need sumK
    for n in sizes do o ← o.add sumK c [.bytes (← randBytes (8 * n))]
    for n in List.range 70 do o ← o.add sumK sumFast [.bytes (← randBytes (8 * n + (← below 8)))]
    let c ← need scaleK
    for n in sizes do o ← o.add scaleK c [.bytes (← randBytes (4 * n)), .word .i8 (BitVec.ofNat _ (← below 256))]
    let c ← need filterK
    for n in sizes do o ← o.add filterK c [.bytes (← randBytes (8 * n)), .word .i64 (BitVec.ofNat _ (← rand64))]
    let c ← need popK
    for n in sizes do o ← o.add popK c [.bytes (← randBytes (8 * n))]
    let c ← need compact32K; let d ← need compact64K; let e ← need compactWideK
    for n in sizes do
      for limit in [0, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 63, 2 ^ 64 - 1, ← rand64] do
        o ← o.add compact32K c [.bytes (← randBytes (4 * n)), .word .i32 (BitVec.ofNat _ limit)]
        o ← o.add compact64K d [.bytes (← randBytes (8 * n)), .word .i64 (BitVec.ofNat _ limit)]
        o ← o.add compactWideK e [.bytes (← randBytes (4 * n)), .word .i32 (BitVec.ofNat _ limit)]
        o ← o.add compactWideK e [.bytes (← randBytes n), .word .i32 (BitVec.ofNat _ limit)]
        -- `n` bytes, with an incomplete word at the end
        o ← o.add compact32K c [.bytes (← randBytes n), .word .i32 (BitVec.ofNat _ limit)]
        o ← o.add compact64K d [.bytes (← randBytes n), .word .i64 (BitVec.ofNat _ limit)]
    let c ← need trialK; let d ← need divisorK
    for n in sizes ++ [360, 65536] do
      o ← o.add trialK c [.word .i64 (BitVec.ofNat _ n)]
      o ← o.add divisorK d [.word .i64 (BitVec.ofNat _ n)]
    for n in sizes ++ [360, 65536, 1000003, 97772875200, 2 ^ 40, 2 ^ 34 - 41] do
      o ← o.add divisorK divisorFast [.word .i64 (BitVec.ofNat _ n)]
    let c ← need gcdK
    for _ in [0:50] do o ← o.add gcdK c [.word .i64 (BitVec.ofNat _ (← oddWord)), .word .i64 (BitVec.ofNat _ (← oddWord))]
    IO.println s!"named programs: {o.cases} cases, {o.outside} out of contract"
    for _ in [0:programs.toNat!] do
      let k ← randK
      match compile k with
      | none => o := { o with refused := o.refused + 1 }
      | some c =>
        o := { o with size := o.size + c.length }
        for _ in [0:4] do
          let w := match k.params with | [_, _, .word w] => w | _ => .i64
          o ← o.add k c [.bytes (← randBytes (64 + (← below 9))), .word .i64 (BitVec.ofNat _ (← oddWord)), .word w (BitVec.ofNat _ (← oddWord))]
    IO.println s!"random programs: {programs}, refused {o.refused}, {o.size} bytes of code"
    for (what, rand) in [("loops", randLoop), ("loops that store", randStore)] do
      let mut (loops, plain, refused) := (0, 0, 0)
      for _ in [0:programs.toNat!] do
        let k ← rand
        let (l, m) := (← below 3, ← below 8)
        match [(l, m), (0, m), (0, 0)].findSome? fun (l, m) => (compile (vectors l m k) (Mach.fills k)).map (·, vectors l m k) with
        | none => refused := refused + 1
        | some (c, w) =>
          if (features w (Mach.fills k)).contains .avx512f then loops := loops + 1 else plain := plain + 1
          for n in [0, 9 + (← below 30), 80 + (← below 400)] do
            o ← o.add k c [.bytes (← randBytes n), .word .i64 (BitVec.ofNat _ (← oddWord)), .word .i64 (BitVec.ofNat _ (← oddWord))]
      IO.println s!"random {what} with vectors: {loops}, without {plain}, refused (registers) {refused}"
    let mut (filled, cleared, refused) := (0, 0, 0)
    for _ in [0:programs.toNat!] do
      let k ← randFill
      match compile k with
      | none => refused := refused + 1
      | some c =>
        if Mach.fills k then filled := filled + 1 else cleared := cleared + 1
        for n in [0, 9 + (← below 30), 80 + (← below 100)] do
          o ← o.add k c [.bytes (← randBytes n), .word .i64 (BitVec.ofNat _ (← oddWord)), .word .i64 (BitVec.ofNat _ (← oddWord))]
    IO.println s!"random loops that store: buffer not cleared {filled}, cleared {cleared}, refused (registers) {refused}"
    IO.println s!"all: {o.cases} cases, {o.outside} out of contract"
    return o
  let wrong : G Out' := do
    let xs := [Arg.bytes (← randBytes 128)]
    let mut o : Out' := {}
    for prefix_ in [[0x48, 0xff, 0xc3], [0xc6, 0x07, 0x00], [0xfd],   -- inc rbx; mov byte [rdi], 0; std
        [0xc5, 0xfd, 0x6f, 0x07],                                       -- vmovdqa ymm0, [rdi]
        [0x48, 0x83, 0xee, 0x08]] do                                    -- sub rsi, 8: a word is not added
      o ← o.add sumK (prefix_.map (BitVec.ofNat 8) ++ sumCode) xs
    o.add { scaleK with out := .into (v64 0 + c64 8) } scaleCode [.bytes (← randBytes 128), .word .i8 5]  -- 8 bytes not written
  let (o, _) ← (if programs = "wrong" then wrong else go).run (mkStdGen seed.toNat!)
  IO.FS.writeBinFile path o.file
