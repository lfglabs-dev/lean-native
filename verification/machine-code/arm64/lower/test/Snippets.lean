import ArmLower.FormsProof
import Std.Data.HashMap

/-! Snippets for `../difftest/emitted.py`: for every form in `forms`, instructions that `emit` gives, and for the
other forms of the hardware table those of `Forms.more` with other registers and constants.
`lake env lean --run test/Snippets.lean OLD SNIPPETS TABLE SEED [DROP]`; DROP leaves out the snippets of one
form, to test that this is an error.

OLD holds the hand-written snippets of `cases.py` as `name|code`. SNIPPETS gets one line per new snippet,
`name|code|x registers|v registers|predicates|memory|flags`; TABLE gets one line per form.
Exit code 1 if a form, or a constant that a form needs, has no snippet. -/

open Arm64 ArmLower LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

abbrev G := StateT StdGen IO

def below (n : Nat) : G Nat := do
  let (v, g) := randNat (← get) 0 (n - 1); set g; return v

def pick {α : Type} (l : List α) (d : α) : G α := return l.getD (← below l.length) d

/-! ## Constants -/

/-- The constant number `t` of a list, then random ones below `n`. -/
def konst (l : List Nat) (n t : Nat) : G Nat := if h : t < l.length then pure l[t] else below n

def half (t : Nat) : G Nat := konst [0, 0xffff, 1, 0x7fff, 0x8000, 0xfffe] 0x10000 t
def twelve (t : Nat) : G Nat := konst [0, 4095, 1, 2047, 2048, 4094] 4096 t

/-- Another constant that is loaded or encoded like `v`. -/
def constant (t : Nat) (v : BitVec 64) : G (BitVec 64) := do
  if v = 0 then return 0
  if v = 1 then return BitVec.ofNat 64 (← twelve t)
  if v = 0xfffffffffffffffe then return ~~~BitVec.ofNat 64 (← half t)
  return BitVec.ofNat 64 ((← half t) + 2 ^ 16 * (← half (t / 2)) + 2 ^ 32 * (← half (t / 3)) + 2 ^ 48 * (← half t))

/-! ## Other registers and constants in the examples of `Forms` -/

/-- `f` gives the constants; registers come from a list, a short one for equal registers. -/
def opd (rs : List Nat) (f : BitVec 64 → G (BitVec 64)) : Opd Nat → G (Opd Nat)
  | .reg _ => return .reg (← pick rs 0)
  | .imm v => return .imm (← f v)

/-- `opd` for an address; `emit` has no indexed one. -/
def off (rs : List Nat) (f : BitVec 64 → G (BitVec 64)) : Off Nat → G (Off Nat)
  | .opd a => return .opd (← opd rs f a)
  | a => return a

def offset (t n : Nat) (v : BitVec 64) : G (BitVec 64) := do
  if v = 1 then return BitVec.ofNat 64 (n * (← konst [1, 4095, 2, 2048, 4094] 4096 t))
  constant t v

def vary (t : Nat) (i : Mach.Instr Nat) : G (Mach.Instr Nat) := do
  let all := List.range 16
  let rs ← match t % 4 with
    | 0 => pure [← below 16]
    | 1 => pure [← below 16, ← below 16]
    | _ => pure all
  let r := pick rs 0
  let o := opd rs (constant t)
  let sh : Opd Nat → G (Opd Nat) := opd rs fun v => pure <| if v = 0 then 0 else BitVec.ofNat 64 (t % 64)
  match i with
  | .store w _ a b => return .store w (← r) (← off rs (offset t w.byteSize) a) (← o b)
  | .vstore _ a _ => return .vstore (← r) (← off rs (offset t 16) a) (← r)
  | .set _ e =>
    let e ← match e with
      | .opd a => pure (.opd (← o a))
      | .bin op a b => pure (.bin op (← o a) (← if op == .shl || op == .lshr || op == .ashr then sh b else o b))
      | .ext s w a => pure (.ext s w (← o a))
      | .cset c => pure (.cset ⟨c.op, ← o c.a, ← o c.b⟩)
      | .csel c a b => pure (.csel ⟨c.op, ← o c.a, ← o c.b⟩ (← o a) (← o b))
      | .pop a => pure (.pop (← o a))
      | .load w _ a => pure (.load w (← r) (← off rs (offset t w.byteSize) a))
      | .lane k i _ => pure (.lane k i (← r))
    return .set (← r) e
  | .vset _ e =>
    let e ← match e with
      | .mov _ => pure (.mov (← r))
      | .splat k a => pure (.splat k (← o a))
      | .bin k op _ _ => pure (.bin k op (← r) (← r))
      | .cmp k op _ _ => pure (.cmp k op (← r) (← r))
      | .blend _ _ _ => pure (.blend (← r) (← r) (← r))
      | .ext _ _ _ => pure (.ext (t % 16) (← r) (← r))
      | .compress k _ _ => pure (.compress k (← r) (← r))
      | .shift k op _ _ => pure (.shift k op (← r) (1 + t % (k - 1)))
      | .zip k hi _ _ => pure (.zip k hi (← r) (← r))
      | .sel k op x y a b => pure (.sel k op x y a b)
      | .load _ a => pure (.load (← r) (← off rs (offset t 16) a))
    return .vset (← r) e

/-- The instructions of `Forms.more` with other registers, some of them equal; `t` runs through all constants. The frame of
`cases.py` keeps x28 to x30 for itself. -/
def extra (t : Nat) : G (List Arm64.Instr) := do
  let same := (t + t / 128) % 4
  let rs ← match same with
    | 0 => pure [← below 28]
    | 1 => pure [← below 32, ← below 32]
    | _ => pure (List.range 32)
  let r : G (BitVec 5) := return BitVec.ofNat 5 (← pick rs 0)
  let (d, n, m) := (← r, ← r, ← r)
  let e := d + 1 + BitVec.ofNat 5 (← below 31)
  let p := BitVec.ofNat 4 (← below 16)
  let q ← if same = 0 then pure p.toNat else below 16
  return (Forms.more d e n m (BitVec.ofNat 3 (← below 8)) p (BitVec.ofNat 4 q) t).filter fun
    | .ldpSimd _ _ _ (.Offset (.gpr b) _) | .stpSimd _ _ _ (.Offset (.gpr b) _) | .sve (.cntp _ _ _ b) => b.toNat < 28
    | _ => true

/-! ## What an instruction reads -/

/-- Registers that get special values, and one memory access `base,index,offset,size,L or S`. -/
structure Reads where
  x : List Nat := []
  v : List Nat := []
  p : List Nat := []
  mem : String := ""

def num : Reg → List Nat
  | .gpr i => [i.toNat]
  | _ => []

def access (n : Nat) (kind : String) : AddrMode → String
  | .Offset (.gpr b) o => s!"{b.toNat},,{o.toNat},{n},{kind}"
  | .RegOffset (.gpr b) (.gpr i) _ _ => s!"{b.toNat},{i.toNat},0,{n},{kind}"
  | _ => "?"

def bytes : MemWidth → Nat
  | .B8 => 1 | .H16 => 2 | .W32 => 4 | .X64 => 8

def reads : Arm64.Instr → Option Reads
  | .addSubImm _ _ _ n _ _ | .bitfield _ _ _ n _ _ => some { x := num n }
  | .addSubShift _ _ _ n m _ _ | .logicalShift _ _ _ n m _ _ | .dataProc2 _ _ _ n m
  | .condSelect _ _ _ n m _ => some { x := num n ++ num m }
  | .dataProc3 _ _ _ n m a => some { x := num n ++ num m ++ num a }
  | .moveWide _ _ d _ _ => some { x := num d }
  | .ldr _ sz _ _ a => some { mem := access (bytes sz) "L" a }
  | .str sz t a => some { x := num t, mem := access (bytes sz) "S" a }
  | .ldrSimd _ _ a => some { mem := access 16 "L" a }
  | .strSimd _ t a => some { v := [t.toNat], mem := access 16 "S" a }
  | .fmovGprVec _ _ _ op n d =>
    some (if op = 7 then { x := if n = 31 then [] else [n.toNat], v := [d.toNat] } else { v := [n.toNat] })
  | .simdInsDup _ _ _ j n _ => some (if j = 1 then { x := if n = 31 then [] else [n.toNat] } else { v := [n.toNat] })
  -- these read their target too: `XTN2` and `UADALP`, `BSL`, `BIT`, `BIF` and `MLA`, `UMLAL`, `SHRN2`
  | .simdTwoRegMisc true _ _ 0x12 n d | .simdTwoRegMisc _ _ _ 0x06 n d | .simdImmShift true false _ _ 0x10 n d =>
    some { v := [n.toNat, d.toNat] }
  | .simdThreeSame _ true _ m 3 n d | .simdThreeSame _ false _ m 0x12 n d | .simdThreeDiff _ _ _ m 8 n d =>
    some { v := [n.toNat, m.toNat, d.toNat] }
  | .simdThreeDiff _ _ _ m _ n _ => some { v := [n.toNat, m.toNat] }
  | .ldpSimd _ _ _ a => some { mem := access 32 "L" a }
  | .stpSimd _ t u a => some { v := [t.toNat, u.toNat], mem := access 32 "S" a }
  | .simdTwoRegMisc _ _ _ _ n _ | .simdAcrossLanes _ _ _ _ n _ => some { v := [n.toNat] }
  | .simdThreeSame _ _ _ m _ n _ | .simdExt _ m _ n _ | .simdPermute _ _ m _ n _ => some { v := [n.toNat, m.toNat] }
  | .simdImmShift _ _ _ _ _ n _ => some { v := [n.toNat] }
  | .sve (.ptrue ..) => some {}
  | .sve (.intCmpImm _ _ p n _ _) => some { v := [n.toNat], p := [p.toNat] }
  | .sve (.intCmpVec _ _ p n m _) => some { v := [n.toNat, m.toNat], p := [p.toNat] }
  | .sve (.intBinPred _ _ p m d) => some { v := [d.toNat, m.toNat], p := [p.toNat] }
  | .sve (.sve2MulUnpred _ _ n m _) => some { v := [n.toNat, m.toNat] }
  | .sve (.cntp _ g n _) => some { p := [g.toNat, n.toNat] }
  | .sve (.compact _ p n _) => some { v := [n.toNat], p := [p.toNat] }
  | _ => none

/-- The constant of an instruction. -/
def constOf : Arm64.Instr → Option Nat
  | .addSubImm _ _ _ _ c _ => some c.toNat
  | .moveWide _ _ _ c _ => some c.toNat
  | .bitfield _ _ _ _ r _ => some r
  | .simdExt _ _ i _ _ => some i.toNat
  | .simdImmShift _ _ h b _ _ _ => some ((if h.toNat < 8 then 64 else 128) - (8 * h.toNat + b.toNat))
  | .ldr _ sz _ _ (.Offset _ o) | .str sz _ (.Offset _ o) => some (o.toNat / bytes sz)
  | .ldrSimd _ _ (.Offset _ o) | .strSimd _ _ (.Offset _ o) => some (o.toNat / 16)
  | .ldpSimd _ _ _ (.Offset _ o) | .stpSimd _ _ _ (.Offset _ o) => some (o.toNat / 16 % 128)
  | _ => none

/-- The constants that a form must be tested with: both ends, and all values for shifts and `EXT`. -/
def needed (f : Arm64.Instr) : List Nat :=
  match f with
  | .addSubImm .. => [0, 1, 4095]
  | .moveWide _ .MOVK _ _ _ => [1, 0xffff]
  | .moveWide .. => [0, 1, 0xffff]
  | .bitfield _ _ _ _ 1 63 => List.range 64
  | .bitfield _ _ _ _ 63 62 => (List.range 64).drop 1
  | .simdExt .. => List.range 16
  | .simdImmShift _ _ _ _ 0x10 _ _ => (List.range 33).drop 1
  | .ldpSimd .. | .stpSimd .. => [0, 1, 63, 64, 127]  -- 64 is the offset -1024
  | .simdImmShift _ _ h _ _ _ _ => (List.range (if h.toNat < 8 then 32 else 64)).drop 1
  | .ldr _ _ _ _ (.Offset ..) | .str _ _ (.Offset ..) | .ldrSimd _ _ (.Offset ..) | .strSimd _ _ (.Offset ..) => [0, 1, 4095]
  | _ => []

/-! ## Snippets -/

structure Snippet where
  name : String
  code : List (BitVec 32)
  reads : Reads
  /-- The two registers whose comparison sets the flags. -/
  flags : List Nat := []

def hex (w : BitVec 32) : String := String.join ((bytesOf w).map fun b => b.toHex)
def words (l : Arm) : Option (List (BitVec 32)) := l.mapM encode
def commas (l : List Nat) : String := ",".intercalate (l.map toString)

def Snippet.line (s : Snippet) : String := "|".intercalate
  [s.name, String.join (s.code.map hex), commas s.reads.x, commas s.reads.v, commas s.reads.p, s.reads.mem, commas s.flags]

def key (i : Arm64.Instr) : Option (BitVec 32) := encode (form i)

def getWords (l : Arm) : G (List (BitVec 32)) := match words l with
  | some w => pure w
  | none => throw (IO.userError "an emitted instruction has no encoding")

/-- Whole programs for branches; the loop body makes the condition false. -/
def branches : G (List Snippet) := do
  let mut r := []
  for op in Forms.cmpOps do
    for t in [0:6] do
      let a ← below 16
      let b := (a + 1 + (← below 15)) % 16
      let others := (List.range 16).filter fun k => k != a && k != b
      let set : G (Code Nat) := return .ins (.set (← pick others 0) (.opd (.imm (BitVec.ofNat 64 (1 + (← below 60000))))))
      let mut long := Code.skip
      for _ in [0:if t = 5 then 500 else t] do long := .seq long (← set)
      let c : Cond Nat := ⟨op, .reg a, .reg b⟩
      let (x, y) := match op with | .eq => (1, 0) | .ne => (0, 0) | _ => (1, 0)
      let stop : Code Nat := .seq (.ins (.set a (.opd (.imm x)))) (.ins (.set b (.opd (.imm y))))
      for (n, p) in [("if", Code.ite c (.seq long (← set)) .skip), ("else", .ite c (← set) (.seq long (← set))),
          ("loop", .loop (← set) c (.seq long stop))] do
        unless fit p do throw (IO.userError "a program is not accepted")
        r := { name := s!"{n} {((toString (repr op)).splitOn ".").getLast!}.{t}", code := ← getWords (emit p), reads := {}, flags := [a, b] : Snippet } :: r
  return r.reverse

def oneLine (i : Arm64.Instr) : String :=
  let s := " ".intercalate (((toString (repr i)).split Char.isWhitespace).toList.map toString |>.filter (· ≠ ""))
  ["Arm64.", "AsmCore.", "Sve.", "SveInstr.", "Instr.", "Reg.", "RegWidth.", "ShiftType."].foldl (·.replace · "") s

def make (list : Array Arm64.Instr) (old out table seed drop : String) : IO UInt32 := do
  let mut index : Std.HashMap (BitVec 32) Nat := {}
  for h : n in [0:list.size] do
    let some w := encode list[n] | throw (IO.userError s!"form {n} has no encoding")
    if index.contains w then throw (IO.userError s!"form {n}: two forms with one encoding")
    index := index.insert w n
  -- many instructions of each form, from `emit` on varied examples
  let mut pool : Array (Array Arm64.Instr) := Array.replicate list.size #[]
  let mut g := mkStdGen seed.toNat!
  for t in [0:64] do
    for i in Forms.instrs do
      let (i, g') ← (vary t i).run g
      g := g'
      unless okI i do throw (IO.userError "an operation is not accepted")
      for a in ins i do
        let some n := (key a).bind (index[·]?) | throw (IO.userError s!"not in the list: {oneLine a}")
        if pool[n]!.size < 4000 then pool := pool.modify n (·.push a)
  for t in [0:512] do
    let (l, g') ← (extra t).run g
    g := g'
    for a in l do
      let some n := (key a).bind (index[·]?) | throw (IO.userError s!"not in the list: {oneLine a}")
      pool := pool.modify n (·.push a)
  -- per form: each constant that it needs, then others up to 12
  let mut snippets : Array Snippet := #[]
  let mut missing := 0
  for h : n in [0:list.size] do
    let mut chosen : Array Arm64.Instr := #[]
    for k in needed list[n] do
      match pool[n]!.find? (constOf · == some k) with
      | some i => chosen := chosen.push i
      | none => IO.eprintln s!"form {n} has no snippet with constant {k}: {oneLine list[n]}"; missing := missing + 1
    let (start, g') ← (below (max 1 pool[n]!.size)).run g
    g := g'
    for j in [0:pool[n]!.size] do
      if chosen.size ≥ 12 then break
      let i := pool[n]![(start + 17 * j) % pool[n]!.size]!
      unless chosen.contains i do chosen := chosen.push i
    for h : j in [0:chosen.size] do
      let i := chosen[j]
      if let some r := reads i then
        -- a comparison sets the flags for an instruction that reads them
        if let .condSelect .. := i then
          let ((a, b), g') ← (do let a ← below 16; return (a, (a + 1 + (← below 15)) % 16) : G (Nat × Nat)).run g
          g := g'
          let some code := words (cmp ⟨.eq, .reg a, .reg b⟩ ++ [i]) | throw (IO.userError "no encoding")
          snippets := snippets.push { name := s!"{n}.{j}", code, reads := r, flags := [a, b] }
        else
          let some code := words [i] | throw (IO.userError "no encoding")
          snippets := snippets.push { name := s!"{n}.{j}", code, reads := r }
  let (bs, _) ← (branches).run g
  snippets := snippets ++ bs.toArray
  -- `ret` needs a call before it; the word is `bl` over two instructions
  let some call := words [.addSubImm .W64 .ADD (x 3) (x 3) 1 false, .b 12,
    .addSubImm .W64 .ADD (x 4) (x 4) 1 false, .ret (x 30)] | throw (IO.userError "no encoding")
  snippets := snippets.push { name := "return", code := 0x94000003#32 :: call, reads := {} }
  let group (s : String) := (s.splitOn ".").head!
  snippets := snippets.filter (group ·.name != drop)
  IO.FS.writeFile out (String.join (snippets.toList.map (·.line ++ "\n")))
  -- coverage, from the code words of all snippets
  let mut cover : Array (List String × List String) := Array.replicate list.size ([], [])
  for s in snippets do
    for w in s.code do
      let some n := ((decode w).bind key).bind (index[·]?) | if s.name == "return" then continue else
        throw (IO.userError s!"{s.name}: {w.toHex} has no form")
      cover := cover.modify n fun (a, b) => (a, if b.head? = some s.name then b else s.name :: b)
  for l in ← IO.FS.lines old do
    let [name, code] := l.splitOn "|" | throw (IO.userError "malformed old snippet")
    for j in [0:code.length / 8] do
      let digits := ((code.drop (8 * j)).take 8).toString.toList.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
      let byte (k : Nat) := digits.getD (2 * k) 0 * 16 + digits.getD (2 * k + 1) 0
      let w := BitVec.ofNat 32 (byte 0 + 256 * byte 1 + 65536 * byte 2 + 16777216 * byte 3)
      if let some n := ((decode w).bind key).bind (index[·]?) then
        cover := cover.modify n fun (a, b) => (if a.contains name then a else name :: a, b)
  let mut rows := "number\tword\tform\tconstants\tsnippets of cases.py\tnew snippets\n"
  for h : n in [0:list.size] do
    let (a, b) := cover[n]!
    if b.isEmpty then IO.eprintln s!"form {n} has no snippet: {oneLine list[n]}"; missing := missing + 1
    let ks := match needed list[n] with
      | [] => "" | l => if l.length > 3 then "all" else commas l
    rows := rows ++ "\t".intercalate [toString n, ((encode list[n]).getD 0).toHex, oneLine list[n], ks,
      "; ".intercalate a.reverse, "; ".intercalate ((b.reverse.map group).eraseDups.map fun g => s!"{g} ({(b.filter (group · == g)).length})")] ++ "\n"
  IO.FS.writeFile table rows
  IO.println s!"{list.size} forms, {(cover.filter (! ·.1.isEmpty)).size} of them in cases.py, {snippets.size} new snippets, {missing} missing"
  return if missing = 0 then 0 else 1

def main : List String → IO UInt32
  | [old, out, table, seed] => make (Forms.tested encode).toArray old out table seed ""
  | [old, out, table, seed, drop] => make (Forms.tested encode).toArray old out table seed drop
  | _ => throw (IO.userError "usage: Snippets.lean OLD SNIPPETS TABLE SEED [DROP]")
