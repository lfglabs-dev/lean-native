import X86Lower.FlagsProof
import Kernels.WideHost
import X86.Chip.Claim

/-! Cases for `test/hardware.c`: for each form of `X86Lower.forms` a start state, the bytes of the model's encoder and
the state that the CPU model computes. `lake env lean --run test/Hardware.lean SEED COUNT [wrong]` writes them to
standard output. `HARDWARE.md` says what is compared. -/

open X86 X86.User X86.Insn Kernels X86Lower LeanNative.Backend.TargetIR

deriving instance Inhabited for Gpr

/-! ## One instruction in the model -/

/-- 192 bytes of memory from `at_`; the harness checks that nothing else changes. -/
structure Window where
  at_ : Nat
  bytes : ByteArray

/-- How to answer what the model leaves open: whether a choice is taken if the manual admits it, and numbers. -/
structure Wishes where
  choice : Bool
  number : Nat → Nat

inductive End
  | done (r : Regs) (w : Window)
  | divide (w : Window)

def Window.load (w : Window) (loc : Loc) : Except String (List Byte) :=
  loc.mapM fun a =>
    if w.at_ ≤ a ∧ a < w.at_ + w.bytes.size then .ok (w.bytes.get! (a - w.at_)).toBitVec
    else .error s!"load outside the window: {a}"

def Window.store (w : Window) (bs : Bytes) : Except String Window :=
  bs.foldlM (init := w) fun w (a, b) =>
    if w.at_ ≤ a ∧ a < w.at_ + w.bytes.size then .ok { w with bytes := w.bytes.set! (a - w.at_) (.ofBitVec b) }
    else .error s!"store outside the window: {a}"

def ofBytes (n : Nat) (bs : List Byte) : BitVec n := .ofNat n (bs.foldr (fun b x => x * 256 + b.toNat) 0)

partial def go (cpu : CpuModel) (x : Wishes) (w : Window) : Prog Regs → Except String End
  | .ret r => .ok (.done r w)
  | .exit (.raise e) => match e.vector.toNat with
    | 0 => .ok (.divide w)
    | n => .error s!"exception {n}"
  | .exit _ => .error "outside the model"
  | .ask q k => match q, k with
    | .any bound, k => go cpu x w (k (min bound (x.number bound)))
    | .choice d, k => go cpu x w (k ((cpu.profile .manual d).pick x.choice))
    | .translate la _, k =>
      if la.toNat < 2 ^ 47 then go cpu x w (k (.ok la.toNat)) else .error "address not canonical"
    | .load loc, k => do go cpu x w (k (ofBytes _ (← w.load loc)))
    | .store _ bs, k => do go cpu x (← w.store bs) (k ())
    | .fence _, k => go cpu x w (k ())
    | _, _ => .error "a request that no listed form should make"

def cpu : CpuModel := wideCpu 0

/-- As `cpu`, with the undefined flags that the model has recorded for Zen 5. -/
def zen : CpuModel :=
  { cpu with result := fun f n x => ((Evidence.measured .zen5).knownResult f n x).getD 0#n }

def system : SystemRegs := (wideHost 0).config.systemRegs 1

/-! ## Start states -/

structure Start where
  gpr : Array UInt64
  rip : UInt64
  flags : Nat
  mask : Array UInt64
  /-- 32 registers of eight words, the lowest word first. -/
  vec : Array UInt64

def statusBits : Nat := 0x8D5

def Start.regs (s : Start) : Regs :=
  let word (i : Nat) := (s.vec[i]!).toBitVec
  let user : UserRegs :=
    { gpr := (List.range 16).foldl (fun t i => t.set (.ofNumber i) (s.gpr[i]!).toBitVec) (.const 0#64)
      rip := s.rip.toBitVec, flags := .ofBits (.ofNat 64 s.flags), systemFlags := .ofBits 0x202#64
      es := .null ring3, cs := .flatCode64 (.ofBits 0x33#16) ring3, ss := .flatData (.ofBits 0x2B#16) ring3
      ds := .null ring3, fs := .null ring3, gs := .null ring3
      vec := (List.range 32).foldl (fun t i => t.set (.ofNat 5 i) (word (8 * i + 7) ++ word (8 * i + 6) ++
        word (8 * i + 5) ++ word (8 * i + 4) ++ word (8 * i + 3) ++ word (8 * i + 2) ++ word (8 * i + 1) ++
        word (8 * i))) (.const 0#512)
      mask := (List.range 8).foldl (fun t i => t.set ⟨.ofNat 3 i⟩ (s.mask[i]!).toBitVec) (.const 0#64)
      x87 := .initial, mxcsr := .initial, tiles := .initial, pkru := 0#32, ssp := 0#64 }
  { user, system, hidden := .initial }

/-! ## Random values, with the edges -/

abbrev Gen := StateM UInt64

def next : Gen UInt64 := do
  let s := (← get) + 0x9E3779B97F4A7C15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)

def below (n : Nat) : Gen Nat := do return (← next).toNat % n

def pick {α : Type} [Inhabited α] (xs : Array α) : Gen α := do return xs[← below xs.size]!

def edges : Array UInt64 :=
  #[0, 1, 2, 3, 0x7F, 0x80, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000,
    0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0x8000000000000001, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFE,
    0xFFFFFFFF80000000, 0xFFFFFFFF7FFFFFFF, 0xFFFFFFFF00000000, 0x7FFFFFFF80000000, 0x8000000080000000,
    0x5555555555555555, 0xAAAAAAAAAAAAAAAA]

def value : Gen UInt64 := do
  match ← below 8 with
  | 0 | 1 | 2 => pick edges
  | 3 => return 1 <<< (← next) % 64
  | 4 => return (← next) >>> (← next) % 64
  | _ => next

/-- Constants that a sign-extended 32-bit field holds. -/
def small32 : Gen UInt64 := do
  let v ← match ← below 3 with
    | 0 => pick #[0, 1, 0xFFFFFFFF, 0x7F, 0x80, 0x81, 0xFFFFFF80, 0xFFFFFF7F, 0x7FFFFFFF, 0x80000000, 0x80000001]
    | 1 => pure ((← next) % 256 + 0xFFFFFF80)
    | _ => next
  return .ofBitVec ((v.toBitVec.setWidth 32).signExtend 64)

def many {α : Type} (n : Nat) (m : Gen α) : Gen (Array α) := do
  let mut xs := #[]
  for _ in [0:n] do xs := xs.push (← m)
  return xs

/-! ## Cases -/

structure Case where
  form : Nat
  code : List Byte
  start : Start
  window : Window

def dataLow : Nat := 0x20000000
def dataHigh : Nat := 0x600000000000
def codeAt : Nat := 0x500000000000

/-- An address in one of the two data areas of four pages, often at the end of a page or of a cache line. -/
def target : Gen Nat := do
  let area ← pick #[dataLow, dataHigh]
  let page := 4096 * (1 + (← below 2))
  let place ← match ← below 4 with
    | 0 => pure (page - (← below 65))
    | 1 => pure (page + 64 * (← below 60) + 64 - (← below 65))
    | 2 => pure (page + 64 * (← below 60))
    | _ => pure (page + (← below 4000))
  return area + place

/-- Operands number `i` of a form: first all pairs of registers, all counts, all lane counts. -/
def operands (f : Form) (i : Nat) : Gen Ops := do
  let ws := words.toArray
  let d ← if i < 225 then pure ws[i / 15]! else pick ws
  let a ← if i < 225 then pure ws[i % 15]! else pick ws
  let b ← pick ws
  let v ← match f with
    | .movI32 | .movI64 => value
    | _ => small32
  let lanes := match f with | .valign L => L.bits / 32 | .vshift _ _ k => k | _ => 64
  let reg : Gen VReg := do return .ofNat 5 (16 + (← below 16))
  let low : Gen VReg := do return .ofNat 5 (← below 6)
  let (x, y, z) := (← match f with | .save | .restore => low | _ => reg, ← reg, ← reg)
  let z ← if (← below 8) == 0 then pure y else pure z
  let x ← match f with
    | .save | .restore => pure x
    | _ => if (← below 8) == 0 then pick #[y, z] else pure x
  return { d, a, b, v := v.toBitVec, n := .ofNat 8 (i % lanes), x, y, z }

/-- The scale of the index, for forms with an address. -/
def usesMemory : Form → Option (Option Insn.Scale)
  | .load _ ix | .store _ ix | .vload _ ix | .vstore _ ix => some ix
  | _ => none

/-- The byte that `hardware.c` keeps at an address of a data area outside the window (`blank` there). -/
def background (address : Nat) : UInt8 :=
  let i := address - (if address < dataHigh then dataLow else dataHigh)
  .ofNat (i * 167 + i / 256 * 59 + 13)

def mkCase (index : Nat) (f : Form) (i : Nat) : Gen (Except String Case) := do
  let mut o ← operands f i
  let at_ ← target
  let disp : UInt64 := .ofBitVec o.v
  -- base and index in one register, with scale 1: the address without displacement is even
  let at_ := match usesMemory f with
    | some (some .x1) => if o.a == o.b && (UInt64.ofNat at_ - disp) % 2 == 1 then at_ - 1 else at_
    | _ => at_
  let mut gpr : Array UInt64 ← many 16 value
  if (← below 4) == 0 then gpr := gpr.set! o.a.number gpr[o.d.number]!
  if (← below 8) == 0 then gpr := gpr.set! o.a.number (gpr[o.d.number]! + 1 - 2 * ((← next) % 2))
  match usesMemory f with
  | some (some scale) =>
    let rest := UInt64.ofNat at_ - disp
    if o.a == o.b then
      -- divided by 2, 3, 5 or 9 modulo 2 ^ 64
      let half := (← below 2) == 0
      let g := match scale with
        | .x1 => rest / 2 + (if half then 0 else 0x8000000000000000)
        | .x2 => rest * 0xAAAAAAAAAAAAAAAB
        | .x4 => rest * 0xCCCCCCCCCCCCCCCD
        | .x8 => rest * 0x8E38E38E38E38E39
      gpr := gpr.set! o.b.number g
    else gpr := gpr.set! o.b.number (rest - gpr[o.a.number]! <<< .ofNat scale.shift)
  | some none => gpr := gpr.set! o.b.number (.ofNat at_ - disp)
  | none => pure ()
  match f with
  | .div =>
    -- without this almost every case would fault
    let r ← below 16
    if r < 8 then gpr := gpr.set! 2 0
    else if r < 14 ∧ gpr[1]! ≠ 0 then gpr := gpr.set! 2 (gpr[2]! % gpr[1]!)
  | .ret => gpr := gpr.set! 4 (.ofNat at_)
  | _ => pure ()
  let mut bytes : Array UInt64 ← many 24 value
  if let .ret := f then
    -- a return address below 2 ^ 47
    let to := (← value) &&& 0x7FFFFFFFFFFF
    bytes := bytes.set! 8 to
  let mut window : ByteArray := .empty
  for w in bytes do
    for j in [0:8] do window := window.push (w >>> (8 * .ofNat j)).toUInt8
  let status := i ^^^ (i / 64)
  let flags : Nat := [(0, 0), (1, 2), (2, 4), (3, 6), (4, 7), (5, 11), (6, 10)].foldl (init := 0) fun x (j, bit) =>
    if status.testBit j then x ||| 1 <<< bit else x
  let mut vec : Array UInt64 ← many 256 value
  -- lanes of the two operands are often equal
  for j in [0:8] do
    match ← below 6 with
    | 0 | 1 => vec := vec.set! (8 * o.z.toNat + j) vec[8 * o.y.toNat + j]!
    | 2 =>
      let u := vec[8 * o.y.toNat + j]!
      vec := vec.set! (8 * o.z.toNat + j) (u ^^^ (← pick #[0xFFFFFFFF, 0xFFFFFFFF00000000, 1, 0x8000000080000000]))
    | _ => pure ()
  let mask ← many 8 value
  let item := enc f.need (f.insn o)
  let start : Start := { gpr, rip := .ofNat (codeAt + 4096 - (← below 40)), flags, mask, vec }
  if !f.ok o then return .error "operands outside the list"
  if item.bytes.isEmpty then return .error "no encoding"
  return .ok { form := index, code := item.bytes, start, window := ⟨at_ - 64, window⟩ }

/-! ## The flags that the manuals leave undefined

Written down from the instruction pages (Intel SDM volume 2, AMD APM volume 3), apart from the model. CF 1, PF 4, AF 0x10,
ZF 0x40, SF 0x80, OF 0x800. -/

def undefinedFlags (o : Ops) (rcx : Nat) : Form → Nat
  | .alu op _ => match op with
    | .and | .or | .xor => 0x10
    | _ => 0
  | .test => 0x10
  | .imul => 0xD4
  | .div => 0x8D5
  | .sh _ cl =>
    let count := (if cl then rcx else o.n.toNat) % 64
    if count = 0 then 0 else if count = 1 then 0x10 else 0x810
  | _ => 0

/-! ## Output -/

def put64 (b : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut b := b
  for j in [0:8] do b := b.push (x >>> (8 * .ofNat j)).toUInt8
  return b

def putRegs (b : ByteArray) (gpr : Array UInt64) (rip flags : UInt64) (mask vec : Array UInt64) : ByteArray :=
  let b := gpr.foldl put64 b
  vec.foldl put64 (mask.foldl put64 (put64 (put64 b rip) flags))

structure Finish where
  gpr : Array UInt64
  rip : UInt64
  flags : Nat
  mask : Array UInt64
  vec : Array UInt64
  window : ByteArray
  divide : Bool
  deriving BEq

instance : BEq ByteArray := ⟨fun a b => a.data == b.data⟩

def finish (c : Case) : End → Finish
  | .divide w =>
    { gpr := c.start.gpr, rip := c.start.rip, flags := c.start.flags, mask := c.start.mask, vec := c.start.vec,
      window := w.bytes, divide := true }
  | .done r w =>
    { gpr := Array.ofFn fun i : Fin 16 => .ofBitVec (r.gpr.get (.ofNumber i)), rip := .ofBitVec r.rip
      flags := r.flags.toBits.toNat, mask := Array.ofFn fun i : Fin 8 => .ofBitVec (r.mask.get ⟨.ofNat 3 i⟩)
      vec := (Array.range 256).map fun i =>
        .ofBitVec ((r.vec.get (.ofNat 5 (i / 8))).extractLsb' (64 * (i % 8)) 64)
      window := w.bytes, divide := false }

def wishes : List Wishes :=
  [⟨false, fun _ => 0⟩, ⟨true, fun _ => 0⟩, ⟨true, id⟩, ⟨false, id⟩]

def run (cpu : CpuModel) (x : Wishes) (c : Case) (i : X86.Instr) : Except String Finish := do
  let r := c.start.regs
  let r := { r with rip := r.rip + .ofNat 64 c.code.length }
  return finish c (← go cpu x c.window (Sem.run i.dispatch cpu r))

/-- What a wrong case changes; the harness has to report each. In a wrong case of a memory form the window is
elsewhere. -/
def spoil (kind : Nat) (x : Finish) : Finish :=
  match kind with
  | 0 => { x with gpr := x.gpr.modify 13 (· ^^^ 0x100000000) }
  | 1 => { x with gpr := x.gpr.modify 4 (· + 8) }
  | 2 => { x with rip := x.rip + 1 }
  | 3 => { x with flags := x.flags ^^^ 1 }
  | 4 => { x with flags := x.flags ^^^ 0x400 }
  | 5 => { x with mask := x.mask.modify 7 (· ^^^ 0x8000000000000000) }
  | 6 => { x with vec := x.vec.modify 1 (· ^^^ 1) }
  | 7 => { x with vec := x.vec.modify 3 (· ^^^ 1) }
  | 8 => { x with vec := x.vec.modify 7 (· ^^^ 1) }
  | 9 => { x with vec := x.vec.modify 255 (· ^^^ 0x8000000000000000) }
  | 10 => { x with window := x.window.set! 0 (x.window.get! 0 ^^^ 1) }
  | _ => { x with divide := !x.divide }

def aluName : AluOp → String
  | .add => "ADD" | .sub => "SUB" | .and => "AND" | .or => "OR" | .xor => "XOR"
def condName : Insn.Cond → String
  | .equal => "E" | .notEqual => "NE" | .below => "B" | .aboveOrEqual => "AE" | .belowOrEqual => "BE" | .above => "A"
  | .less => "L" | .greaterOrEqual => "GE" | .lessOrEqual => "LE" | .greater => "G" | _ => "?"
def packedName : PackedOp → String
  | .padd => "VPADD" | .psub => "VPSUB" | .pmull => "VPMULL" | .pand => "VPAND" | .pandn => "VPANDN" | .por => "VPOR" | .pxor => "VPXOR"
  | .pmin .unsigned => "VPMINU" | .pmax .unsigned => "VPMAXU" | .pmin .signed => "VPMINS" | .pmax .signed => "VPMAXS"
  | _ => "?"
def predName : IntPredicate → String
  | .equal => "VPCMPEQ" | .notEqual => "VPCMPNEQ" | .below => "VPCMPLTU" | .belowOrEqual => "VPCMPLEU"
  | .less => "VPCMPLT" | .lessOrEqual => "VPCMPLE" | .overlap => "VPTESTM" | .disjoint => "VPTESTNM" | _ => "?"

def place : Option Insn.Scale → String
  | none => "b+disp"
  | some s => s!"b+{2 ^ s.shift}*i+disp"

def name : Form → String
  | .movRR => "MOV r64, r64" | .movI32 => "MOV r32, imm32" | .movI64 => "MOV r64, imm64" | .mov32 => "MOV r32, r32"
  | .alu op imm => s!"{aluName op} r64, {if imm then "imm" else "r64"}"
  | .imul => "IMUL r64, r64" | .div => "DIV RCX" | .popcnt => "POPCNT r64, r64"
  | .sh op cl => s!"{match op with | .shl => "SHL" | .shr => "SHR" | _ => "SAR"} r64, {if cl then "CL" else "imm8"}"
  | .test => "TEST RCX, RCX" | .cmp imm => s!"CMP r64, {if imm then "imm" else "r64"}"
  | .cmov c => s!"CMOV{condName c} r64, r64" | .jcc c => s!"J{condName c} rel" | .jmp => "JMP rel" | .ret => "RET"
  | .load w ix => s!"load{w.bits} [{place ix}]"
  | .store w ix => s!"store{w.bits} [{place ix}]"
  | .save => "MOVQ xmm, r64" | .restore => "MOVQ r64, xmm"
  | .vmov L => s!"VMOVDQU32 {L.bits}" | .vsplat L k => s!"VPBROADCAST{k} {L.bits}, r"
  | .vbin L op k => s!"{packedName op}{k} {L.bits}" | .vbinm L op k => s!"{packedName op}{k} {L.bits}, mask k1"
  | .vcmp L p k => s!"{predName p}{k} {L.bits}"
  | .vshift L op k => s!"{match op with | .shl => "VPSLL" | .shr => "VPSRL" | _ => "VPSRA"}{k} {L.bits}, imm8"
  | .vblend L k => s!"VPBLENDM{k} {L.bits}"
  | .vfill L k => s!"VPMOVM2{k} {L.bits}" | .valign L => s!"VALIGND {L.bits}"
  | .vcompress L k => s!"VPCOMPRESS{k} {L.bits}" | .vlow k => s!"VMOV{k} r, xmm" | .kmov => "KMOVW r32, k1"
  | .vload L ix => s!"VMOVDQU32 {L.bits}, [{place ix}]"
  | .vstore L ix => s!"VMOVDQU32 [{place ix}], {L.bits}"

def main (args : List String) : IO Unit := do
  let seed := (args.getD 0 "1").toNat!
  let count := (args.getD 1 "256").toNat!
  let wrong := args.getD 2 "" == "wrong"
  let out ← IO.getStdout
  let mut head := put64 (put64 "X86FORM2".toUTF8 (.ofNat forms.length)) (if wrong then 1 else 0)
  for f in forms do
    let n := (name f).toUTF8
    if n.size > 31 || (name f).contains '?' then throw (.userError s!"name of a form: {name f}")
    head := head ++ n ++ ⟨Array.replicate (32 - n.size) 0⟩
  out.write head
  let mut index := 0
  for f in forms do
    let mut state : UInt64 := .ofNat (seed * 1000003 + index * 7919)
    let mut buffer : ByteArray := .empty
    for i in [0:if wrong then 1 else count] do
      -- the same generator state gives the operands again
      let (o, _) := (operands f i).run state
      let (c, s) := (mkCase index f i).run state
      state := s
      let fail (m : String) : IO Unit := throw (.userError s!"{name f}, case {i}: {m}")
      match c with
      | .error m => fail m
      | .ok c =>
        let kind := if (usesMemory f).isSome then 12 else index % 12
        -- a wrong memory case differs for every seed: the first byte is not the one that `hardware.c` has at the real place
        let c := if wrong && kind == 12 then
            { c with window := { c.window with bytes := c.window.bytes.set! 64 (background (c.window.at_ + 64) ^^^ 0x55) } }
          else c
        let insn := f.insn o
        match wishes.mapM (run cpu · c insn), run zen ⟨false, fun _ => 0⟩ c insn with
        | .ok (x :: xs), .ok z =>
          let opened := xs.foldl (fun m y => m ||| (x.flags ^^^ y.flags)) 0
          for y in z :: xs do
            if !({ y with flags := 0 } == { x with flags := 0 }) then fail "more than flags is left open"
          let manual := if x.divide then 0 else undefinedFlags o (c.start.gpr[1]!).toNat f
          if opened ≠ manual then fail s!"the model leaves {opened} open, the manuals {manual}"
          if (z.flags ^^^ x.flags) &&& (0xFFF - manual) ≠ 0 then fail "defined flags differ"
          let x := if wrong && kind < 12 then spoil kind x else x
          let base := if wrong && kind == 12 then c.window.at_ + 1024 else c.window.at_
          let undef := if wrong then 0 else manual
          buffer := put64 (put64 buffer (.ofNat (index + (if x.divide then 1 <<< 16 else 0) + (c.code.length <<< 24)
            + (undef <<< 32)))) (.ofNat z.flags)
          buffer := buffer ++ ⟨(c.code.map UInt8.ofBitVec).toArray⟩ ++ ⟨Array.replicate (16 - c.code.length) 0⟩
          buffer := putRegs buffer c.start.gpr c.start.rip (.ofNat c.start.flags) c.start.mask c.start.vec
          buffer := putRegs buffer x.gpr x.rip (.ofNat x.flags) x.mask x.vec
          buffer := put64 buffer (.ofNat base) ++ c.window.bytes ++ x.window
        | .error m, _ | _, .error m => fail m
        | _, _ => fail "no run"
      if buffer.size > 1000000 then
        out.write buffer
        buffer := .empty
    out.write buffer
    index := index + 1
  out.flush
