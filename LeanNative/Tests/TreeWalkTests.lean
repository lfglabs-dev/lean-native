import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.TreeWalk`: which rounds over a tree become one walk, and which look like it but must stay -/

namespace LeanNative.Tests.TreeWalk
open Lean LeanNative.Driver SourceRewrite

def trees : String := "
inductive T where
  | leaf (v : UInt32)
  | node (l r : T)
  | mark (k : Nat) (t : T) (b : Bool)
deriving Repr
def T.build : Nat → UInt32 → T
  | 0, i => .leaf (i * 7)
  | n + 1, i => if n % 3 == 1 then .mark n (T.build n (i + 1)) (i % 2 == 0) else .node (T.build n (2 * i)) (T.build n (2 * i + 1))
inductive L (α : Type) where
  | nil
  | cons (x : α) (t : L α)
deriving Repr
def L.of {α : Type} : List α → L α
  | [] => .nil
  | x :: l => .cons x (.of l)
"

/-- Rounds over a tree, written in different ways. -/
def forms : String := "
def pass : T → T
  | .leaf v => .leaf (v * 3 + 1)
  | .node l r => .node (pass r) (pass l)
  | .mark k t b => .mark (k + 1) (pass t) (!b)
def add (k : UInt32) : T → T
  | .leaf v => .leaf (v + k)
  | .node l r => .node (add k l) (add k r)
  | .mark n t b => .mark n (add k t) b
def turn : T → T
  | .leaf v => if v % 2 == 0 then .leaf (v / 2) else .mark 0 (.leaf v) true
  | .node l r => .node (turn r) (turn l)
  | .mark k t b => .mark k (turn t) b
def T.map (f : UInt32 → UInt32) : T → T
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
  | .mark n t b => .mark n (t.map f) b
def L.up {α : Type} (f : α → α) : L α → L α
  | .nil => .nil
  | .cons x t => .cons (f x) (t.up f)
def step (t : T) : T := pass t
@[noinline] def y1 (t : T) : T := Nat.fold 8 (fun _ _ t => pass t) t
@[noinline] def y2 (t : T) (n : Nat) (k : UInt32) : T := n.fold (fun _ _ t => add k t) t
@[noinline] def y3 (t : T) : T := (List.range 5).foldl (fun t _ => turn t) t
@[noinline] def y4 (t : T) (n : Nat) : T := (Array.range (n * 2)).foldl (fun t _ => t.map (fun x => x ^^^ 5)) t
@[noinline] def y5 (t : T) : T := Nat.repeat pass 7 t
@[noinline] def y6 (t : T) : T := (Nat.fold 3 (fun _ _ => step) t)
@[noinline] def y7 (l : L Nat) (n : Nat) : L Nat := n.fold (fun _ _ l => l.up (· * 2 + 1)) l
"

/-- Programs of nearly the same form for which one walk is wrong, can be seen, or is no gain. -/
def lookalikes : String := "
def grow : T → T
  | .leaf v => .node (.leaf v) (.leaf v)
  | .node l r => .node (grow l) (grow r)
  | .mark k t b => .mark k t b
def twice : T → T
  | .leaf v => .leaf v
  | .node l r => .node (add 1 (twice l)) (twice r)
  | .mark k t b => .mark k (twice t) b
def dup : T → T
  | .leaf v => .leaf (v + 1)
  | .node l _ => .mark 1 (dup l) true
  | .mark k t b => .mark k (dup t) b
def mix : T → T
  | .leaf v => .leaf v
  | .node l r => .node (mix l) (mix r)
  | .mark k t b => .mark (if b then k + 1 else k) (mix t) (k % 2 == 0)
def size : T → Nat
  | .leaf _ => 1
  | .node l r => size l + size r
  | .mark _ t _ => size t
def weigh : T → T
  | .leaf v => .leaf v
  | .node l r => .node (weigh l) (weigh r)
  | .mark k t b => .mark (k + size t) (weigh t) b
def loud : T → T
  | .leaf v => .leaf (dbgTrace \"leaf\" fun _ => v + 1)
  | .node l r => .node (loud l) (loud r)
  | .mark k t b => .mark k (loud t) b
@[noinline] def heavy (t : T) : UInt32 := (size t).toUInt32
@[noinline] def n1 (t : T) : T := Nat.fold 3 (fun _ _ t => grow t) t
@[noinline] def n2 (t : T) : T := Nat.fold 2 (fun _ _ t => twice t) t
@[noinline] def n3 (t : T) : T := Nat.fold 2 (fun _ _ t => dup t) t
@[noinline] def n4 (t : T) : T := Nat.fold 3 (fun _ _ t => mix t) t
@[noinline] def n5 (t : T) : T := Nat.fold 3 (fun _ _ t => weigh t) t
@[noinline] def n6 (t : T) : T := Nat.fold 2 (fun _ _ t => loud t) t
@[noinline] def n7 (t : T) (n : Nat) : T := n.fold (fun _ _ t => pass t) t
@[noinline] def n8 (t : T) (n : Nat) : T := n.fold (fun i _ t => add i.toUInt32 t) t
@[noinline] def n9 (t : T) (n : Nat) : T := n.fold (fun _ _ t => add (heavy t) t) t
@[noinline] def n10 (t u : T) (n : Nat) : T := n.fold (fun _ _ t => add (heavy u) t) t
@[noinline] def n11 (t : T) : T := Nat.fold 1 (fun _ _ t => pass t) t
@[noinline] def n12 (f : UInt32 → UInt32) (t : T) : T := Nat.fold 3 (fun _ _ t => t.map f) t
@[noinline] def y8 (t : T) (n : Nat) : T := (Array.range (n * 2)).foldl (fun t _ => t.map (fun x => x ^^^ 5)) (add 3 t)
class Offset where
  offset : UInt32
@[instance_reducible] def mkOffset (n : Nat) : Offset := ⟨((List.range n).foldl (· + ·) 0).toUInt32⟩
def addBy (o : Offset) : T → T
  | .leaf v => .leaf (v + o.offset)
  | .node l r => .node (addBy o l) (addBy o r)
  | .mark n t b => .mark n (addBy o t) b
@[noinline] def roundBy (o : Offset) (t : T) : T := addBy o t
@[noinline] def n14 (t : T) (n : Nat) : T := let o := mkOffset n; Nat.fold 8 (fun _ _ t => roundBy o t) t
"

/-- A walk with more work than the rounds had, which dropped calls in a fold hide from the count. -/
def hidden : String := "
inductive U where
  | leaf (v : Nat)
  | box (a b : Nat) (t : U)
  | node (l r : U)
def U.build : Nat → U
  | 0 => .leaf 1
  | n + 1 => .node (.box n 2 (U.build n)) (U.build n)
def U.sum : U → Nat
  | .leaf v => v
  | .box a b t => a + 3 * b + t.sum
  | .node l r => l.sum + 2 * r.sum
@[noinline] def long (x : Nat) : Nat := (List.range x).foldl (· + ·) 0
@[noinline] def eight (x : Nat) : Nat × Nat := (long x, 8)
def up : U → U
  | .leaf v => .leaf (v + 1)
  | .box a b t => let t' := up t; let c := b * 3; .box (a + 1) (c + c / 5) t'
  | .node l r => let l' := up l; let r' := up r; .node r' l'
def skip : U → U
  | .leaf v => .leaf (v + 1)
  | .box a b t => .box a b (skip t)
  | .node l _ => .node (skip l) (skip l)
def share (u v : Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => let w := u * v; .box (a + w) (b + w) (share u v t)
  | .node l r => .node (share u v l) (share u v r)
def share2 (u v : Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => .box (a + u * v) (b ^^^ Nat.mul u v) (share2 u v t)
  | .node l r => .node (share2 u v l) (share2 u v r)
def share3 (u v : Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => let u1 := u; let w := u1 * v; .box (a + w) (b + w) (share3 u v t)
  | .node l r => .node (share3 u v l) (share3 u v r)
def U.map (g : Nat → Nat) : U → U
  | .leaf x => .leaf (g x)
  | .box a b t => .box (a * a) b (t.map g)
  | .node l r => .node (l.map g) (r.map g)
def inner (u v : Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => let w := (List.range 1).foldl (fun _ i => (u + i) * v) 0; .box (a + w) (b + w) (inner u v t)
  | .node l r => .node (inner u v l) (inner u v r)
def less (u v : Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => .box (a + (u - v)) (b ^^^ (u - v)) (less u v t)
  | .node l r => .node (less u v l) (less u v r)
def apart (k : Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => .box (a + long k) (b + long (k + 1)) (apart k t)
  | .node l r => .node (apart k l) (apart k r)
def more (k : Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => .box (a + long k) b (more k t)
  | .node l r => .node (more k l) (more k r)
@[noinline] def y1 (t : U) : U := Nat.fold 5 (fun _ _ t => up t) t
@[noinline] def y2 (k : Nat) (t : U) : U := Nat.fold 5 (fun _ _ t => more k t) t
@[noinline] def y3 (x : Nat) (t : U) : Nat × U :=
  ((eight x).1, Nat.fold (eight x).2 (fun _ _ t => up t) t)
@[noinline] def n1 (t : U) : U := Nat.fold 3 (fun _ _ t => skip t) t
@[noinline] def n2 (u v : Nat) (t : U) : U := Nat.fold 3 (fun _ _ t => share u v t) t
@[noinline] def n3 (u v : Nat) (t : U) : U := Nat.fold 3 (fun _ _ t => share2 u v t) t
@[noinline] def y5 (zs : Array Nat) (k : Nat) (t : U) : Nat × U :=
  (((zs.map fun z => (long z, z)).map fun z => z.2).foldl (· + ·) 0, Nat.fold 3 (fun _ _ t => apart k t) t)
@[noinline] def n5 (zs : Array U) (t : U) : Nat × U × U :=
  let u := up t
  (((zs.map up).map fun _ => 1).foldl (· + ·) 0, Nat.fold 8 (fun _ _ t => up t) u, u)
@[noinline] def n6 (u v : Nat) (t : U) : U := Nat.fold 3 (fun _ _ t => share3 u v t) t
@[noinline] def n7 (flag : Option Bool) (b c : Nat) (t : U) : U × Nat :=
  match flag with
  | some false => (Nat.fold 8 (fun _ _ t => t.map fun v => let q := b * c; match flag with | none => q | some false => v + 1 | some true => v + q) t, b)
  | some true => (t, c)
  | none => (t, c)
@[noinline] def y4 (b c : Nat) (t : U) : U × Nat :=
  let flag := some false
  let k := 0
  (Nat.fold 8 (fun _ _ t => t.map fun v => let q := b * c; match flag with | none => q | some false => v + 1 + long v * k | some true => v + q) t, b + c)
@[noinline] def n4 (zs : Array Nat) (u : Nat) (t : U) : Nat × U :=
  let z := id 0
  (((zs.map fun z => (long z, z)).map fun z => z.2).foldl (· + ·) 0, Nat.fold 8 (fun _ _ t => t.map fun v => v + (u + v) * u * z) t)
@[noinline] def n8 (u : Nat) (t : U) : U × Nat := let p := (0, u); (Nat.fold 8 (fun _ _ t => t.map fun v => v + (u + v) * u * p.1) t, p.2)
@[noinline] def n9 (u : Nat) (t : U) : U := Nat.fold 8 (fun _ _ t => inner u 3 t) t
@[noinline] def n10 (u v : Nat) (t : U) : U := Nat.fold 8 (fun _ _ t => less u v t) t
@[noinline] def y6 (u k n : Nat) (t : U) : U := n.fold (fun _ _ t => t.map fun v => v + (u + v) * u * k) t
@[specialize] def both (g : Nat → Nat) : U → U
  | .leaf x => .leaf x
  | .box a b t => .box (a + g a) (b ^^^ g b) (both g t)
  | .node l r => .node (both g l) (both g r)
@[noinline] def n11 (u v : Nat) (t : U) : U := Nat.fold 3 (fun _ _ t => both (fun _ => u * v) t) t
@[noinline] def n12 (flag : Bool) (n k : Nat) (t : U) : U :=
  match flag with
  | true => t
  | false => n.fold (fun _ _ t => t.map fun v => let q := long k; match flag with | true => q | false => if v == 0 then v + q else v + 1) t
@[noinline] def n13 (flag : Bool) (k : Nat) (t : U) : U :=
  match flag with
  | true => t
  | false => Nat.fold 8 (fun _ _ t => t.map fun v => let q := long k; match flag with | true => q | false => if v == 0 then v + q else v + 1) t
@[noinline] def y8 (n k : Nat) (t : U) : U := n.fold (fun _ _ t => t.map fun v => if v == 0 then v + long k else v + 1) t
@[noinline] def y9 (u v : Nat) (t : U) : U := Nat.fold 3 (fun _ _ t => both (fun x => x + u * v) t) t
def leafy (g : Nat → Nat) (u v : Nat) : U → U
  | .leaf _ => .leaf (g 0)
  | .box a b t => .box (a + u * v) (b ^^^ u * v) (leafy g u v t)
  | .node l r => .node (leafy g u v l) (leafy g u v r)
inductive V | leaf (v : Nat) | box (a b c : Nat) (t : V)
def V.sum : V → Nat | .leaf v => v | .box a b c t => a + 3 * b + 5 * c + t.sum
def third (g : Nat → Nat) (u v : Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + u * v) (b ^^^ u * v) (c + g 0) (third g u v t)
def twins (g h : Nat → Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + g 1) (b ^^^ g 1) (c + g 0 + h 0) (twins g h t)
def pairs (k j u v : Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + u * v) (b ^^^ u * v) (c * k + c * j) (pairs k j u v t)
@[noinline] def n18 (u v : Nat) (t : V) : V :=
  Nat.fold 3 (fun _ _ t => twins (fun x => if x == 0 then 0 else u * v) (fun x => if x == 0 then 0 else u * v) t) t
@[noinline] def n19 (n u v : Nat) (t : V) : V := n.fold (fun _ _ t => pairs 2 2 u v t) t
@[noinline] def n20 (k u v : Nat) (t : V) : V := Nat.fold 3 (fun _ _ t => pairs k k u v t) t
class Step where
  step : Nat
@[instance_reducible] def none' : Step := ⟨0⟩
@[instance_reducible] def two : Step := ⟨2⟩
@[nospecialize] def stepped (k : Step) (u v : Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + u * v) (b ^^^ u * v) (c * k.step) (stepped k u v t)
@[specialize] def both2 (k j : Step) (v : Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + k.step * v) (b ^^^ j.step * v) c (both2 k j v t)
@[specialize] def both3 (g h : Nat → Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + g 1) (b ^^^ h 1) c (both3 g h t)
@[noinline] def n22 (u v : Nat) (t : V) : V := let w : Step := ⟨u⟩; Nat.fold 3 (fun _ _ t => both2 w w v t) t
@[noinline] def n23 (n u v : Nat) (t : V) : V := let w := fun x => x + u * v; n.fold (fun _ _ t => both3 w w t) t
def Other := Step
@[noinline] def n26 (u v : Nat) (t : V) : V := let w : Other := ⟨u⟩; Nat.fold 3 (fun _ _ t => both2 w w v t) t
@[noinline] def n27 (n u v : Nat) (t : V) : V := let w : Other := ⟨u⟩; n.fold (fun _ _ t => both2 w w v t) t
@[nospecialize] class Extra where
  val : Nat
@[instance_reducible] def nil' : Extra := ⟨0⟩
@[specialize] def mixed (k j : Step) (z : Extra) (v : Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + k.step * v) (b ^^^ j.step * v) (c * z.val) (mixed k j z v t)
@[noinline] def n28 (u v : Nat) (t : V) : V := let w : Step := ⟨u⟩; Nat.fold 3 (fun _ _ t => mixed w w nil' v t) t
@[noinline] def n29 (n u v : Nat) (t : V) : V := let w : Step := ⟨u⟩; n.fold (fun _ _ t => mixed w w nil' v t) t
def V.up [Step] : V → V
  | .leaf x => .leaf (x + Step.step)
  | .box a b c t => .box (a + Step.step) b (c * 3) t.up
@[noinline] def n21 (u v : Nat) (t : V) : V := Nat.fold 3 (fun _ _ t => stepped none' u v t) t
@[noinline] def y11 (n : Nat) (t : V) : V := n.fold (fun _ _ t => @V.up two t) t
def times (k u v : Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + u * v) (b ^^^ u * v) (c * k) (times k u v t)
@[specialize k] def chosen (k u v : Nat) : V → V
  | .leaf x => .leaf x
  | .box a b c t => .box (a + (u * v) * k) b (c + 1) (chosen k u v t)
@[noinline] def n24 (u v : Nat) (t : V) : V × Nat := (Nat.fold 3 (fun _ _ t => chosen 0 u v t) t, u + v)
@[noinline] def n25 (n u v : Nat) (t : V) : V × Nat := (n.fold (fun _ _ t => chosen 0 u v t) t, u + v)
@[noinline] def n14 (n u v : Nat) (t : U) : U := n.fold (fun _ _ t => leafy (fun x => x * 2) u v t) t
@[noinline] def n15 (u v : Nat) (t : V) : V := Nat.fold 3 (fun _ _ t => third (fun x => x * 2) u v t) t
@[noinline] def n16 (u v : Nat) (t : V) : V := Nat.fold 3 (fun _ _ t => times 0 u v t) t
inductive X | leaf (a b : Nat) | node (l r : X)
def X.build : Nat → X | 0 => .leaf 3 4 | n + 1 => .node (X.build n) (X.build n)
def X.sum : X → Nat | .leaf a b => a + 3 * b | .node l r => l.sum + r.sum
def flagged (flag : Bool) (u v : Nat) : X → X
  | .leaf a b => match flag with | true => .leaf (a + u * v) (b ^^^ u * v) | false => .leaf a b
  | .node l r => .node (flagged flag u v l) (flagged flag u v r)
@[noinline] def y10 (u v : Nat) (t : X) : X := Nat.fold 3 (fun _ _ t => flagged true u v t) t
@[noinline] def odd (k : Nat) : Bool := long k % 2 == 1
inductive W | leaf (v : Bool) | node (l r : W)
def W.map (g : Bool → Bool) : W → W
  | .leaf v => .leaf (g v)
  | .node l r => .node (l.map g) (r.map g)
def W.count : W → Nat | .leaf v => v.toNat | .node l r => l.count + r.count
@[noinline] def n17 (b c : Bool) (k : Nat) (t : W) : W :=
  match b with
  | true => t
  | false => match c with
    | true => t
    | false => Nat.fold 8 (fun _ _ t => t.map fun v => match b with
      | true => v
      | false => let q := odd k; match v with | false => q | true => match c with | true => q | false => v) t
@[noinline] def y7 (n k : Nat) (t : U) : Nat := (n.fold (fun _ _ t => more k t) t).sum
#eval show IO Unit from do
  for d in [0:5] do
    let t := U.build d
    IO.println s!\"{(n6 d 7 t).sum} {(n7 (some false) d 7 t).1.sum} {(n7 none d 7 t).1.sum} {(y4 d 7 t).1.sum}\"
    IO.println s!\"{(n4 #[d, 3] d t).1} {(n4 #[d, 3] d t).2.sum} {(n8 d t).1.sum} {(n9 d t).sum} {(n10 7 d t).sum} {(y6 d 2 d t).sum} {y7 d 3 t}\"
    IO.println s!\"{(n11 d 7 t).sum} {(n12 false d 7 t).sum} {(n13 false d t).sum} {(y8 d 7 t).sum} {(y9 d 7 t).sum} {(n14 2 d 7 t).sum} {(y10 d 7 (.build d)).sum} {(n17 false false d (.node (.leaf true) (.leaf false))).count} {(n15 d 7 (.box d 2 3 (.leaf d))).sum} {(n16 d 7 (.box d 2 3 (.leaf d))).sum} {(n21 d 7 (.box d 2 3 (.leaf d))).sum} {(n22 d 7 (.box d 2 3 (.leaf d))).sum} {(n23 d 3 7 (.box d 2 3 (.leaf d))).sum} {(y11 d (.box d 2 3 (.leaf d))).sum} {(n18 d 7 (.box d 2 3 (.leaf d))).sum} {(n19 d 3 7 (.box d 2 3 (.leaf d))).sum} {(n20 d 3 7 (.box d 2 3 (.leaf d))).sum} {(n24 d 7 (.box d 2 3 (.leaf d))).1.sum} {(n25 d 3 7 (.box d 2 3 (.leaf d))).1.sum} {(n26 d 7 (.box d 2 3 (.leaf d))).sum} {(n27 d 3 7 (.box d 2 3 (.leaf d))).sum} {(n28 d 7 (.box d 2 3 (.leaf d))).sum} {(n29 d 3 7 (.box d 2 3 (.leaf d))).sum}\"
    let s := #[(y1 t).sum, (y2 d t).sum, (y3 d t).2.sum, (y3 d t).1, (n1 t).sum, (n2 d 7 t).sum, (n3 d 7 t).sum]
    IO.println s!\"{s} {(y5 #[d] d t).1} {(y5 #[d] d t).2.sum} {(n5 #[t, t] t).1} {(n5 #[] t).2.1.sum} {(n5 #[] t).2.2.sum}\"
"

/-- Run everything on trees of six depths. -/
def runs : String := "
#eval show IO Unit from do
  for d in [0:6] do
    let t := T.build d 1
    IO.println (repr (y1 t, y2 t d 9, y3 t, y4 t d, y5 t, y6 t, y7 (.of (List.range d)) (d - 1)))
    IO.println (repr (n1 t, n2 t, n3 t, n4 t, n5 t, n6 (T.build (d % 3) 2), n7 t d, n8 t d, n9 t d, n10 t t d, n11 t, n12 (· + 3) t, y8 t d, n14 t d))
"

def reasons : List (String × String) := [("n1", "does not call itself on each subterm"), ("n2", "does not call itself on each subterm"),
  ("n3", "does not keep the constructor"), ("n4", "depend on each other"), ("n5", "depend on each other"), ("n6", "dbgTrace"),
  ("n7", "not a small constant"), ("n10", "once per round"), ("n12", "from the caller")]

/-- `y1`, `y2` and so on become one walk, the `n` stay, those in `reasons` for this reason, and those in `joined` get their folds joined
without it. -/
def check (src : String) (walks : Nat) (reasons : List (String × String)) (joined : List String := []) : CoreM Unit := do
  let (entries, _, new) ← build src
  let (_, _, old) ← build src (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  let rules (e : Json) := ((e.getObjValAs? (List Json) "rules").toOption.getD []).map (text · "rule")
  for i in List.range walks do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "tree-walk" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e != joined.contains (text e "function") then throwError "{e}"
    if (text e "function").startsWith "n" && (rules e).contains "tree-walk" then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (toString e) why do
      throwError "{f}: not refused because of {why}: {entries.filter (text · "function" == f)}"

run_cmd Elab.Command.liftCoreM do check (trees ++ forms ++ lookalikes ++ runs) 8 reasons
run_cmd Elab.Command.liftCoreM do check hidden 11 [("n1", "does not call itself on each subterm"), ("n2", "more calls of Nat.mul"),
  ("n3", "more calls of Nat.mul"), ("n4", "Lean knows more"), ("n5", "two places"), ("n6", "more calls of Nat.mul"), ("n7", "Lean knows more"),
  ("n8", "Lean knows more"), ("n9", "more calls of Nat"), ("n10", "more calls of Nat.sub"),
  ("n11", "more calls of Nat.mul"), ("n12", "Lean knows more"), ("n13", "Lean knows more"),
  ("n14", "more calls of Nat.mul"), ("n15", "more calls of Nat.mul"), ("n16", "more calls of Nat.mul"), ("n17", "Lean knows more"), ("n18", "in the walk"),
  ("n19", "more calls of Nat.mul"), ("n20", "more calls of Nat.mul"), ("n21", "more calls of Nat.mul"),
  ("n22", "more calls of Nat.mul"), ("n23", "comes from the caller"),
  ("n24", "names arguments to specialize"), ("n25", "names arguments to specialize"),
  ("n26", "more calls of Nat.mul"), ("n27", "more calls of Nat.mul"), ("n28", "more calls of Nat.mul"), ("n29", "more calls of Nat.mul")] ["n4"]

/-- The refuted mutant: a walk that forgets that an odd number of rounds turns the tree around. -/
inductive T | leaf (v : Nat) | node (l r : T)
  deriving DecidableEq
def flip : T → T
  | .leaf v => .leaf (v + 1)
  | .node l r => .node (flip r) (flip l)
def wrong : T → T
  | .leaf v => .leaf (v + 3)
  | .node l r => .node (wrong l) (wrong r)
def right (t : T) : T := Nat.fold 3 (fun _ _ t => flip t) t
#guard wrong (.node (.leaf 0) (.leaf 1)) != right (.node (.leaf 0) (.leaf 1))

/-- A source sees nothing of the carried theorems, and a walk of its own is no walk of the rule. -/
def names : String := "
inductive T | leaf (v : Nat) | node (l r : T)
def T.up (k : Nat) : T → T | .leaf v => .leaf (v + k) | .node l r => .node (l.up k) (r.up k)
def T.sum : T → Nat | .leaf v => v | .node l r => l.sum + r.sum
@[noinline] def f (t : T) : T := Nat.fold 3 (fun _ _ t => t.up 2) t
def seen : Nat := by first | (have _h := @LeanNative.Driver.WalkLaws.walk; exact 1) | (open LeanNative.Driver.WalkLaws in exact 2) | exact 0
def LeanNative.Driver.WalkLaws.array : Nat := 7
def LeanNative.Driver.WalkLaws.walk : Nat := 8
@[noinline] def g (t : T) : T := Nat.fold 4 (fun _ _ t => t.up 5) t
#eval IO.println s!\"{(f (.node (.leaf 1) (.leaf 2))).sum} {(g (.node (.leaf 1) (.leaf 2))).sum} {seen} {LeanNative.Driver.WalkLaws.array}\"
"

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build names
  let (_, _, old) ← build names (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  for f in ["f", "g"] do
    unless entries.any fun e => (e.getObjValAs? String "function").toOption == some f && installed e do throwError "{entries}"

end LeanNative.Tests.TreeWalk
