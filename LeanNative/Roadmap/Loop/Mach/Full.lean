import LeanNative.Roadmap.Loop.Mach.StmtProof

/-!
# Programs that write all of the caller's buffer

`Out.into` gives a program a buffer that starts zeroed, so `comp` clears it first. That is work for nothing if the program
writes every byte of it and reads none. `fills` is a check for that. It follows the statements and keeps two lists: what the
word variables are (`Defs`), and which bytes have been written for sure (`Fact`: from one place to another, places being
`a * e + b`). A loop that writes `a` times its step in each round, one round after the other, has written all from its lower
to its upper bound. At the end the written parts must cover the buffer.

`fills_sound`: the result of such a program does not depend on what was in the buffer.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

deriving instance DecidableEq for Exp

namespace Mach

namespace Full

/-! ## The checker -/

/-- The place `a * e + b`, without wrapping. -/
structure Pt where
  a : Nat
  e : Exp .i64
  b : Nat

def Pt.val (p : Pt) (env : Env) : Nat := p.a * (p.e.eval env).toNat + p.b

/-- `n` bytes further. -/
def Pt.add (p : Pt) (n : Nat) : Pt := ⟨p.a, p.e, p.b + n⟩

/-- All bytes from the first place on and before the second are written. -/
abbrev Fact := Pt × Pt

/-- Word variables of 64 bits, each with an expression that has the same value. -/
abbrev Defs := List (Nat × Exp .i64)

/-- A word variable. -/
abbrev Word := IntWidth × Nat

/-- The word variables of an expression. -/
def uses : {w : IntWidth} → Exp w → List Word
  | _, .lit _ => []
  | w, .var i => [(w, i)]
  | _, .bin _ a b | _, .cmp _ a b => uses a ++ uses b
  | _, .sel c a b => uses c ++ (uses a ++ uses b)
  | _, .conv _ _ a | _, .popcount a => uses a

/-- The word variables that a statement changes. A loop puts its counter back. -/
def mods : Stmt → List Word
  | .set w x _ | .load w x _ _ | .lane _ w x _ _ => [(w, x)]
  | .count _ _ x _ => [(.i64, x)]
  | .seq a b | .ite _ a b => mods a ++ mods b
  | .for_ _ _ _ _ s | .while_ _ _ s | .alloc _ _ s => mods s
  | _ => []

/-- Variables `ms` do not occur. -/
def free (ms : List Word) {w : IntWidth} (e : Exp w) : Bool := (uses e).all fun x => decide (x ∉ ms)

/-- Forget what depends on the variables `ms`. -/
def Defs.kill (ms : List Word) (D : Defs) : Defs := D.filter fun d => decide ((.i64, d.1) ∉ ms) && free ms d.2

def Defs.subst (D : Defs) : {w : IntWidth} → Exp w → Exp w
  | _, .lit v => .lit v
  | .i64, .var x => (D.lookup x).getD (.var x)
  | _, .var x => .var x
  | _, .bin op a b => .bin op (D.subst a) (D.subst b)
  | _, .cmp op a b => .cmp op (D.subst a) (D.subst b)
  | _, .sel c a b => .sel (D.subst c) (D.subst a) (D.subst b)
  | _, .conv s w a => .conv s w (D.subst a)
  | _, .popcount a => .popcount (D.subst a)

/-- `a * e + b`: a constant is added to `b`, and `p & -2^c` is `2^c * (p >> c)`. -/
def place (a : Nat) (e : Exp .i64) (b : Nat) : Pt :=
  match e with
  | .lit (w := .i64) v => ⟨0, .lit 0, a * BitVec.toNat v + b⟩
  | .bin (w := .i64) .and_ p (.lit m) =>
    let c := (BitVec.toNat (-m)).log2
    if c < 64 ∧ BitVec.toNat m = 2 ^ 64 - 2 ^ c then ⟨a * 2 ^ c, .bin .lshr p (.lit (BitVec.ofNat 64 c)), b⟩ else ⟨a, e, b⟩
  | e => ⟨a, e, b⟩

/-- The place of an offset, up to multiples of `2^64`. -/
def lin : {w : IntWidth} → Exp w → Pt
  | .i64, .bin .add p (.lit v) | .i64, .bin .add (.lit v) p => (lin p).add (BitVec.toNat v)
  | .i64, .bin .shl p (.lit v) =>
    let q := lin p; let n := 2 ^ (BitVec.toNat v % 64)
    ⟨q.a * n, q.e, q.b * n⟩
  | .i64, .bin .mul p (.lit v) | .i64, .bin .mul (.lit v) p =>
    let q := lin p; let n := BitVec.toNat v
    ⟨q.a * n, q.e, q.b * n⟩
  | .i64, e => place 1 e 0
  | _, _ => ⟨0, .lit 0, 0⟩

/-- Is `p` before or at `q`, whatever the variables are? -/
def Pt.le (p q : Pt) : Bool := decide (p.b ≤ q.b) && (p.a == 0 || p.a == q.a && decide (p.e = q.e))

/-- Do the parts `F` cover all from `p` to `q`, with at most `n` of them? -/
def tiles (F : List Fact) (q : Pt) : Nat → Pt → Bool
  | 0, p => q.le p
  | n + 1, p => q.le p || match F.find? fun f => f.1.le p && !f.2.le p with
    | some f => tiles F q n f.2
    | none => false

def covers (F : List Fact) (f : Fact) : Bool := tiles F f.2 F.length f.1

/-- What is known after a statement; `none` if it could depend on what is in a buffer. -/
def scan : Defs → Stmt → Option (Defs × List Fact)
  | D, .skip | D, .vset .. | D, .vload _ _ _ (.inp _) _ => some (D, [])
  | D, .set w x e =>
    let K := D.kill [(w, x)]
    match w, D.subst e with
    | .i64, e => some (if free [(.i64, x)] e then (x, e) :: K else K, [])
    | _, _ => some (K, [])
  | D, .load w x (.inp _) _ | D, .lane _ w x _ _ => some (D.kill [(w, x)], [])
  | D, .count _ _ x _ => some (D.kill [(.i64, x)], [])
  | D, .store w 0 o _ => let p := lin (D.subst o); some (D, [(p, p.add w.byteSize)])
  | D, .vstore n w 0 o _ => let p := lin (D.subst o); some (D, [(p, p.add (n * w.byteSize))])
  | D, .seq a b => do
    let (D, F) ← scan D a
    let (D, G) ← scan D b
    return (D, (F.filter fun f => free (mods b) f.1.e && free (mods b) f.2.e) ++ G)
  | D, .ite _ a b => do
    let (_, F) ← scan D a
    let (_, G) ← scan D b
    return (D.kill (mods a ++ mods b), F.filter (covers G) ++ G.filter (covers F))
  | D, .for_ x lo hi d s => do
    let m := mods s
    let (_, F) ← scan (D.kill ((.i64, x) :: m)) s
    let round (f : Fact) : Option Fact :=
      let p := f.1
      match D.subst d with
      | .lit (w := .i64) n =>
        let l := place p.a (D.subst lo) p.b
        let h := place p.a (D.subst hi) p.b
        if p.e = .var x ∧ covers F (p, p.add (p.a * BitVec.toNat n)) = true ∧ free m l.e = true ∧ free m h.e = true then some (l, h)
        else none
      | _ => none
    return (D.kill m, if (.i64, x) ∈ m then [] else F.filterMap round)
  | D, .while_ _ _ s => do
    let m := mods s
    let _ ← scan (D.kill m) s
    return (D.kill m, [])
  | _, _ => none

end Full

open Full in
/-- Does the program write every byte of the caller's buffer, and read none? -/
def fills (k : K) : Bool :=
  match k.out with
  | .into size => match scan [] k.body with
    | some (_, F) => free (mods k.body) size &&
      (covers F (⟨0, .lit 0, 0⟩, ⟨1, size, 0⟩) || covers F (⟨0, .lit 0, 0⟩, lin size))
    | none => false
  | _ => false

/-- For the arguments `xs`, what the caller's buffer holds at the start has no influence on the result. -/
def AnyStart (k : K) (xs : List Arg) : Prop :=
  ∀ B, B.size = ((k.start xs).bufs.get 0).size →
    let t := k.body.exec (inputBuf xs) { k.start xs with bufs := Bufs.put #[] 0 B }
    t.ok = true ∧ t.bufs.get 0 = (k.run xs).bufs.get 0

end Mach

end LeanNative.Loop
