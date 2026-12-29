import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# `LNIR0` Values, Reference-Counted Heap & Primitive Operators (`LeanNative.Semantics.HeapAndPrim`)

Operational value domain (`Val`, `HeapObj`, `Heap`), Perceus reference counting (`heapAlloc`,
`heapRcInc`, `heapRcDec`, `heapReuse`), pure scalar/projection evaluation (`evalLit`, `evalPrimOp`),
read-only pre-mutation guard evaluation (`evalGuard`), and LCNF `cases` pattern matching (`matchCases`).
-/

namespace LeanNative.Semantics

open LeanNative.IR
open LeanNative.IR.LNIR0

inductive Val where
  | word (ty : ScalarTy) (bits : BitVec 64)
  | imm  (tag : Nat)
  | ptr  (addr : Addr)
  | unit
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A heap cell. `pers` marks a persistent object, one with `m_rc == 0` in `lean.h`: `lean_inc_ref_n` and
    `lean_dec_ref` write nothing, so it is never freed, and `lean_is_exclusive` is false, so it is never
    updated in place. The `rc` of a marked cell is a dummy: no operation changes it or counts with it. -/
structure HeapObj where
  rc      : Nat
  tag     : Nat
  objs    : List Val
  scalars : List (ScalarTy × BitVec 64)
  pers    : Bool := false
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The least `rc` of a live cell. A marked cell needs 2, so `rc = 1` on a live cell always means exclusive. -/
def HeapObj.minRc (o : HeapObj) : Nat := if o.pers then 2 else 1

@[simp] theorem HeapObj.minRc_mk (rc tag : Nat) (objs : List Val) (scalars : List (ScalarTy × BitVec 64))
    (pers : Bool) : HeapObj.minRc ⟨rc, tag, objs, scalars, pers⟩ = if pers then 2 else 1 := rfl

@[simp high] theorem HeapObj.minRc_with (o : HeapObj) (rc tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : HeapObj.minRc ⟨rc, tag, objs, scalars, o.pers⟩ = o.minRc := rfl

/-- A new cell is live. -/
theorem HeapObj.minRc_new {tag : Nat} {objs : List Val} {scalars : List (ScalarTy × BitVec 64)} :
    HeapObj.minRc ⟨1, tag, objs, scalars, false⟩ ≤ HeapObj.rc ⟨1, tag, objs, scalars, false⟩ := Nat.le_refl 1

structure Heap where
  cells    : List (Addr × HeapObj) := []
  nextAddr : Addr := 0
  deriving Repr, DecidableEq, Inhabited, BEq

abbrev VarEnv := List (VarId × Val)

/-- Lexically scoped join-point closure capturing both its variable environment `capEnv` and
    its enclosing join-point environment `capJps` (so jumps inside `body` see `self` + `capJps`,
    never dynamically inner join points declared later in `k`). -/
inductive JPEntry where
  | mk (id : JoinPointId) (params : List Param) (capEnv : VarEnv) (capJps : List JPEntry) (body : Code)
  deriving Repr

def JPEntry.id : JPEntry → JoinPointId
  | .mk i _ _ _ _ => i

abbrev JPEnv := List JPEntry

def VarEnv.lookup? (env : VarEnv) (x : VarId) : Option Val :=
  (env.find? (·.1 == x)).map (·.2)

def VarEnv.bind (env : VarEnv) (x : VarId) (v : Val) : VarEnv :=
  (x, v) :: env.filter (·.1 != x)

def bindParamList : List Param → List Val → VarEnv → Option VarEnv
  | [], [], env => some env
  | p :: ps, v :: vs, env => bindParamList ps vs (env.bind p.id v)
  | _, _, _ => none

def Heap.lookup? (h : Heap) (a : Addr) : Option HeapObj :=
  match h.cells.find? (·.1 == a) with
  | some (_, o) => if o.rc ≥ o.minRc then some o else none
  | none => none

theorem Heap.lookup?_minRc {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    o.minRc ≤ o.rc := by
  unfold Heap.lookup? at hl
  split at hl
  · split at hl
    · cases hl; assumption
    · cases hl
  · cases hl

theorem Heap.lookup?_pos {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) : 1 ≤ o.rc := by
  have := Heap.lookup?_minRc hl
  unfold HeapObj.minRc at this
  split at this <;> omega

/-- A live cell with count 1 is not marked persistent: count 1 means exclusive. -/
theorem Heap.lookup?_one {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) (h1 : o.rc = 1) :
    o.pers = false := by
  have := Heap.lookup?_minRc hl
  cases hp : o.pers
  · rfl
  · simp [HeapObj.minRc, hp, h1] at this

def Heap.isLive (h : Heap) (a : Addr) : Bool := (h.lookup? a).isSome

def Heap.writeCell (h : Heap) (a : Addr) (o : HeapObj) : Heap :=
  { h with cells := (a, o) :: h.cells.filter (·.1 != a) }

def Heap.eraseCell (h : Heap) (a : Addr) : Heap :=
  { h with cells := h.cells.filter (·.1 != a) }

def valWellFormed (h : Heap) : Val → Bool
  | .ptr a => h.isLive a
  | .word _ _ | .imm _ | .unit => true

/-! ### The scalar area of a constructor cell

On the machine the area is bytes: `lean_ctor_set_uint16/32/64` store little-endian at a byte offset and no
width is recorded. A cell built by `OmniEval.alloc`/`reuse` therefore stores `layoutScalars` of its fields:
every 2/4/8-byte field becomes that many `.i8` slots, low byte first. `.usize` slots (`lean_ctor_set_usize`,
always in front) and one-byte slots stay as they are. -/

/-- The low `n` bytes of `bv` as `.i8` slots, low byte first. -/
def byteSlots : Nat → BitVec 64 → List (ScalarTy × BitVec 64)
  | 0, _ => []
  | n + 1, bv => (.i8, ScalarTy.i8.clamp bv) :: byteSlots n (bv >>> 8)

/-- The slots one stored field occupies. -/
def slotBytes : ScalarTy × BitVec 64 → List (ScalarTy × BitVec 64)
  | (.i16, bv) => byteSlots 2 bv
  | (.i32, bv) => byteSlots 4 bv
  | (.i64, bv) => byteSlots 8 bv
  | p => [p]

/-- The scalar area of a constructor cell with fields `l`. -/
def layoutScalars (l : List (ScalarTy × BitVec 64)) : List (ScalarTy × BitVec 64) :=
  l.flatMap slotBytes

/-- The little-endian word in the first `n` slots, which must all be bytes. -/
def readLE? : Nat → List (ScalarTy × BitVec 64) → Option (BitVec 64)
  | 0, _ => some 0#64
  | n + 1, (.i8, b) :: rest => (readLE? n rest).map fun hi : BitVec 64 => ScalarTy.i8.clamp b ||| hi <<< 8
  | _ + 1, _ => none

def heapAlloc (h : Heap) (tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option (Val × Heap) :=
  if !objs.all (valWellFormed h) then none
  else
    let a := h.nextAddr
    let cell : HeapObj := { rc := 1, tag := tag, objs := objs, scalars := scalars }
    some (.ptr a, { (h.writeCell a cell) with nextAddr := a + 1 })

def heapRcInc (h : Heap) (v : Val) (n : Nat) : Option Heap :=
  if n == 0 then
    if valWellFormed h v then some h else none
  else match v with
    | .word _ _ | .imm _ | .unit => some h
    | .ptr a =>
      match h.lookup? a with
      | none => none
      | some o => if o.pers then some h else some (h.writeCell a { o with rc := o.rc + n })

mutual
/-- Fuel is consumed ONLY when a cell's `rc` drops to `0` and is erased (`h.cells.length` strictly shrinks).
    A marked cell is left as it is, whatever `n` is. -/
def heapRcDecAux : Nat → Heap → Val → Nat → Option Heap
  | _, h, v, 0 => if valWellFormed h v then some h else none
  | _, h, .word _ _, _ | _, h, .imm _, _ | _, h, .unit, _ => some h
  | fuel, h, .ptr a, n => do
    let o ← h.lookup? a
    if o.pers then some h
    else if o.rc < n then none
    else if n < o.rc then some (h.writeCell a { o with rc := o.rc - n })
    else
      match fuel with
      | 0 => none
      | fuel' + 1 => heapRcDecList fuel' (h.eraseCell a) o.objs

def heapRcDecList : Nat → Heap → List Val → Option Heap
  | _, h, [] => some h
  | fuel, h, v :: vs => do
    let h1 ← heapRcDecAux fuel h v 1
    heapRcDecList fuel h1 vs
end

def heapRcDec (h : Heap) (v : Val) (n : Nat) : Option Heap :=
  heapRcDecAux h.cells.length h v n

/-- Perceus `rc == 1` conditional in-place reuse: drops `o.objs` before checking new `objs` liveness
    (catching dangling un-incremented children and self-cycles) and checks that both scalar areas have the
    same layout in bytes. -/
def heapReuse (h : Heap) (slotVal : Val) (tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option (Val × Heap) :=
  match slotVal with
  | .imm _ => heapAlloc h tag objs scalars
  | .ptr a => do
    let o ← h.lookup? a
    if o.rc == 1 then
      let hDropped ← heapRcDecList h.cells.length (h.eraseCell a) o.objs
      if !objs.all (valWellFormed hDropped) then none
      else if o.objs.length == objs.length && (layoutScalars o.scalars).map Prod.fst == (layoutScalars scalars).map Prod.fst then
        let cell : HeapObj := { rc := 1, tag := tag, objs := objs, scalars := scalars }
        some (.ptr a, hDropped.writeCell a cell)
      else
        heapAlloc hDropped tag objs scalars
    else
      let hDec ← heapRcDec h (.ptr a) 1
      heapAlloc hDec tag objs scalars
  | _ => none

/-- Read a scalar of type `s` at byte offset `off` of a scalar area: a slot of type `s` there, or else
    `s.byteSize` consecutive byte slots, little-endian. Stuck past the end, inside a wider slot, and
    where the slots at `off` are neither. -/
def lookupScalarAtByte? : Nat → ScalarTy → List (ScalarTy × BitVec 64) → Option (BitVec 64)
  | _, _, [] => none
  | 0, s, (sStored, bv) :: rest =>
    if sStored == s then some (s.clamp bv)
    else if s == .i1 then none
    else (readLE? s.byteSize ((sStored, bv) :: rest)).map s.clamp
  | off, s, (sStored, _) :: rest =>
    let w := sStored.byteSize
    if off < w then none else lookupScalarAtByte? (off - w) s rest

/-- The scalar area after its first `n` bytes; stuck past the end and inside a slot. -/
def dropBytes? : Nat → List (ScalarTy × BitVec 64) → Option (List (ScalarTy × BitVec 64))
  | 0, l => some l
  | _ + 1, [] => none
  | n + 1, (s, _) :: rest => if n + 1 < s.byteSize then none else dropBytes? (n + 1 - s.byteSize) rest

/-- The values of consecutive scalar fields of types `ss`, which must use up the whole area. -/
def scalarFields? : List ScalarTy → List (ScalarTy × BitVec 64) → Option (List Val)
  | [], [] => some []
  | [], _ :: _ => none
  | s :: ss, l => do
    let bv ← lookupScalarAtByte? 0 s l
    let rest ← dropBytes? s.byteSize l
    let vs ← scalarFields? ss rest
    some (.word s bv :: vs)

def evalLit : Lit → Val
  | .word ty bits => .word ty (ty.clamp bits)
  | .imm tag => .imm tag
  | .unit => .unit

/-- Deterministic code-pointer tag of C symbol `sym` (`PrimOp.fnAddr`): a fold over its characters,
    below `2 ^ 62` so it fits a 64-bit closure header word and a tagged immediate. -/
def fnSymTag (sym : String) : Nat :=
  (sym.toList.foldl (fun acc c => acc * 131 + c.toNat) 0) % 2 ^ 62

theorem fnSymTag_lt (sym : String) : fnSymTag sym < 2 ^ 62 :=
  Nat.mod_lt _ (by decide)

def evalPrimOp (op : PrimOp) (args : List Val) (h : Heap) : Option Val :=
  let bVal (c : Bool) (ty : ScalarTy) : Val := .word ty (if c then 1#64 else 0#64)
  match op, args with
  | .copy, [v] => if valWellFormed h v then some v else none
  | .add s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a + b))) else none
  | .sub s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a - b))) else none
  | .mul s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a * b))) else none
  | .udiv s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      some (.word s (if cb == 0#64 then 0#64 else s.clamp (ca / cb)))
    else none
  | .urem s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      some (.word s (if cb == 0#64 then ca else s.clamp (ca % cb)))
    else none
  | .sdiv s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      if cb == 0#64 then some (.word s 0#64)
      else if ca == s.intMin64 && cb == s.mask64 then some (.word s s.intMin64)
      else some (.word s (s.clamp (BitVec.sdiv (s.signExtendTo64 ca) (s.signExtendTo64 cb))))
    else none
  | .srem s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      let ca := s.clamp a; let cb := s.clamp b
      if cb == 0#64 then some (.word s ca)
      else if ca == s.intMin64 && cb == s.mask64 then some (.word s 0#64)
      else some (.word s (s.clamp (BitVec.srem (s.signExtendTo64 ca) (s.signExtendTo64 cb))))
    else none
  | .band s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a &&& b))) else none
  | .bor s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a ||| b))) else none
  | .bxor s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word s (s.clamp (a ^^^ b))) else none
  | .shl s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then some (.word s (s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64)))) else none
  | .lshr s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then some (.word s (s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64)))) else none
  | .ashr s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      some (.word s (s.clamp ((s.signExtendTo64 a).sshiftRight' (b &&& s.shiftMask64))))
    else none
  | .eq s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal (s.clamp a == s.clamp b) .i1) else none
  | .ne s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal (s.clamp a != s.clamp b) .i1) else none
  | .ult s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal ((s.clamp a).ult (s.clamp b)) .i1) else none
  | .ule s, [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (bVal ((s.clamp a).ule (s.clamp b)) .i1) else none
  | .slt s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      some (bVal ((s.signExtendTo64 a).slt (s.signExtendTo64 b)) .i1)
    else none
  | .sle s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then
      some (bVal ((s.signExtendTo64 a).sle (s.signExtendTo64 b)) .i1)
    else none
  | .not s, [.word s1 a] => if s == s1 then some (.word s (s.clamp (~~~a))) else none
  | .neg s, [.word s1 a] => if s == s1 then some (.word s (s.clamp (-a))) else none
  | .zext s1 s2, [.word sa a] => if s1 == sa && s1.bits ≤ s2.bits then some (.word s2 (s2.clamp (s1.clamp a))) else none
  | .sext s1 s2, [.word sa a] => if s1 == sa && s1.bits ≤ s2.bits then some (.word s2 (s2.clamp (s1.signExtendTo64 a))) else none
  | .trunc s1 s2, [.word sa a] => if s1 == sa && s2.bits ≤ s1.bits then some (.word s2 (s2.clamp a)) else none
  | .select s, [.word sc c, .word s1 t, .word s2 e] =>
    if s == s1 && s == s2 then some (.word s (if sc.clamp c != 0#64 then s.clamp t else s.clamp e)) else none
  | .box s, [.word s1 a] =>
    if s == s1 && s.bits ≤ 32 then some (.imm (s.clamp a).toNat) else none
  | .unbox s, [.imm n] =>
    if s.bits ≤ 32 then some (.word s (s.clamp (BitVec.ofNat 64 n))) else none
  | .projObj idx, [.ptr a] => (h.lookup? a).bind (·.objs[idx]?)
  | .projScalar byteOff s, [.ptr a] => do
    let o ← h.lookup? a
    let objBytes := o.objs.length * 8
    if byteOff < objBytes then none
    else
      let bv ← lookupScalarAtByte? (byteOff - objBytes) s o.scalars
      some (.word s bv)
  | .ctorTag, [.ptr a] => (h.lookup? a).map fun o => .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 o.tag))
  | .ctorTag, [.imm tag] => some (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 tag)))
  | .isShared, [.ptr a] => (h.lookup? a).map fun o => bVal (o.rc != 1) .i8
  | .isShared, [.imm _] => some (bVal true .i8)
  | .fnAddr sym, [] => some (.imm (fnSymTag sym))
  | _, _ => none

def evalGuard (cond : GuardCond) (env : VarEnv) (h : Heap) : Option Bool :=
  match cond with
  | .constBool b => some b
  | .varTrue v => do
    match ← env.lookup? v with
    | .word s bits => some (s.clamp bits != 0#64)
    | _ => none
  | .wordEq s a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .word s1 va, .word s2 vb => if s == s1 && s == s2 then some (s.clamp va == s.clamp vb) else none
    | _, _ => none
  | .wordUlt s a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .word s1 va, .word s2 vb => if s == s1 && s == s2 then some ((s.clamp va).ult (s.clamp vb)) else none
    | _, _ => none
  | .nonZero s v => do
    match ← env.lookup? v with
    | .word s1 va => if s == s1 then some (s.clamp va != 0#64) else none
    | _ => none
  | .hasTag v tag => do
    match ← env.lookup? v with
    | .imm t => some (t == tag)
    | .ptr a => (h.lookup? a).map (·.tag == tag)
    | _ => none
  | .isUniqueObj v => do
    match ← env.lookup? v with
    | .ptr a => (h.lookup? a).map (·.rc == 1)
    | .imm _ => some false
    | _ => none
  | .ptrDisjoint a b => do
    match ← env.lookup? a, ← env.lookup? b with
    | .ptr pa, .ptr pb => if h.isLive pa && h.isLive pb then some (pa != pb) else none
    | _, _ => none
  | .conj g1 g2 => do
    let b1 ← evalGuard g1 env h
    let b2 ← evalGuard g2 env h
    some (b1 && b2)

/-- The first alternative that fits. Scalar fields are read from their bytes by `scalarFields?`, at any offset: like
    `lookupScalarAtByte?` it does not ask for the alignment that the C getters need. Ingestion binds no fields here, and
    `rtCode` refuses an alternative that does. -/
def matchCases (scrut : Val) (h : Heap) (env : VarEnv) :
    List (Alt Code) → Option Code → Option (VarEnv × Code)
  | [], def? => def?.map (env, ·)
  | .litAlt l body :: rest, def? =>
    if evalLit l.normalized == scrut then some (env, body)
    else matchCases scrut h env rest def?
  | .ctorAlt tag ob sb body :: rest, def? =>
    match scrut with
    | .imm t =>
      if t == tag && ob.isEmpty && sb.isEmpty then some (env, body)
      else matchCases scrut h env rest def?
    | .ptr a =>
      match h.lookup? a with
      | none => none
      | some o =>
        if o.tag == tag then
          if ob.isEmpty && sb.isEmpty then some (env, body)
          else if ob.length == o.objs.length then
            match scalarFields? (sb.map Prod.snd) o.scalars with
            | some scVals =>
              let env1 := (ob.zip o.objs).foldl (fun e (x, v) => e.bind x v) env
              let env2 := ((sb.map Prod.fst).zip scVals).foldl (fun e (x, v) => e.bind x v) env1
              some (env2, body)
            | none => none
          else none
        else matchCases scrut h env rest def?
    | _ => none

end LeanNative.Semantics
