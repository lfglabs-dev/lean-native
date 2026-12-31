import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.BucketTable`: which pairs of loops become one pass over a table, and which look like one but must stay -/

namespace LeanNative.Tests.BucketTable
open Lean LeanNative.Driver SourceRewrite

/-- The same table, written in different ways. -/
def forms : String := "
def countB (a : ByteArray) (b : UInt8) : UInt32 := a.size.fold (fun i _ c => if a[i] == b then c + 1 else c) 0
@[noinline] def y1 (a : ByteArray) : Array UInt32 := (Array.range 256).map fun b => countB a b.toUInt8
@[noinline] def y2 (a : Array UInt8) : Array Nat := (Array.range 256).map fun b => (a.filter (· == b.toUInt8)).foldl (fun c _ => c + 1) 0
@[noinline] def y3 (a : Array UInt16) : Array Nat := Array.ofFn (n := 300) fun b => a.foldl (fun c x => if x = b.val.toUInt16 then c + 1 else c) 0
@[noinline] def y4 (l : List Nat) : List Nat := (List.range 200).map fun b => l.foldl (fun c x => if b = x % 200 then c + x else c) 7
@[noinline] def y5 (a : Array UInt32) : Array (List UInt32) := (Array.range 128).map fun b => let k := b.toUInt32; a.foldl (fun s x => if x % 128 == k then x :: s else s) []
@[noinline] def y6 (a : Array (Nat × Nat)) : Array Nat := (Array.range 1000).map fun b => a.foldl (fun s p => if p.1 == b then max s p.2 else s) b
def sel (x : UInt8) (b : Nat) : Bool := x == b.toUInt8
@[noinline] def y7 (a : Array UInt8) (w : Nat) : Array Nat := (Array.range 256).map fun b => a.foldl (fun s x => if sel x b then s * 3 + w else s) 1
def nb := 256
@[noinline] def y8 (a : Array UInt8) : Array Nat := (Array.range nb).map fun b => a.foldl (fun s x => let y := x + 1; if y == b.toUInt8 then s + y.toNat else s) 0
@[noinline] def y9 (a : Array UInt8) : Array Nat := (Array.range 256).map fun b => ((a.map (· * 3)).filter (· == b.toUInt8)).foldl (fun s x => s + x.toNat) 0
@[noinline] def y10 (n : Nat) : Array Nat := (Array.range 128).map fun b => n.fold (fun i _ s => if i % 128 = b then s + i else s) 0
@[noinline] def y11 (a : Array Nat) : Nat := let t := (Array.range 130).map fun b => a.foldl (fun s x => if x == b then s + 1 else s) 0; t.foldl max 0
"

/-- Programs of nearly the same form for which one pass is wrong, can be seen, or can be slower. -/
def lookalikes : String := "
@[noinline] def n1 (a : Array UInt8) : Array Nat := (Array.range 300).map fun b => a.foldl (fun c x => if x == b.toUInt8 then c + 1 else c) 0
@[noinline] def n2 (a : Array UInt8) : Array Nat := (Array.range 256).map fun b => a.foldl (fun c x => if x == b.toUInt8 then c + b else c) 0
@[noinline] def n3 (a : Array UInt8) : Array Nat := (Array.range 256).map fun b => a.foldl (fun c x => if x == b.toUInt8 then c + 1 else c + 2) 0
@[noinline] def n4 (a : Array UInt8) : Array Nat := (Array.range 16).map fun b => a.foldl (fun c x => if x == b.toUInt8 then c + 1 else c) 0
@[noinline] def n5 (a : Array Nat) (m : Nat) : Array Nat := (Array.range m).map fun b => a.foldl (fun c x => if x == b then c + 1 else c) 0
@[noinline] def n6 (a : Array Nat) : Array Nat := (Array.range 256).map fun b => a.foldl (fun c x => if (x + c) % 256 == b then c + 1 else c) 0
@[noinline] def n7 (a : Array Nat) : Array Nat := (Array.range 256).map fun b => a.foldl (fun c x => if x ≤ b then c + 1 else c) 0
@[noinline] def n8 (a : Array Nat) : Array Nat := (Array.range 256).map fun b => a.foldl (fun c x => if a[x % 9]! == b then c + 1 else c) 0
@[noinline] def n9 (a : Array Nat) : Array Nat := (Array.range 256).map fun b => a.foldl (fun c x => if x == b then dbgTrace \"x\" fun _ => c + 1 else c) 0
@[noinline] def heavy (a : Array Nat) : Nat := a.foldl Nat.add 0
def bump (k b s x : Nat) : Nat := if x = b then s + k else s
@[noinline] def n10 (a : Array Nat) : Array Nat := (Array.range 256).map fun b => a.foldl (bump (heavy a) b) 0
@[noinline] def n11 (g : Nat → Nat) (a : Array Nat) : Array Nat := (Array.range 256).map fun b => a.foldl (fun s x => if x = b then g s else s) 0
"

/-- Run everything on three inputs. -/
def runs : String := "
#eval show IO Unit from do
  for k in [0:3] do
    let n := k * 90
    let u8 := (Array.range n).map fun i => (i * i * 7 + k).toUInt8
    let nat := (Array.range n).map fun i => (i * i * 7 + k) % 257
    IO.println s!\"{y1 ⟨u8⟩} {y2 u8} {y3 (nat.map (·.toUInt16))} {y4 nat.toList} {y5 (nat.map (·.toUInt32))}\"
    IO.println s!\"{y6 (nat.map fun x => (x * 5, x))} {y7 u8 k} {y8 u8} {y9 u8} {y10 n} {y11 nat}\"
    IO.println s!\"{n1 u8} {n2 u8} {n3 u8} {n4 u8} {n5 nat 200} {n6 nat} {n7 nat} {n8 nat} {n9 (nat.extract 0 3)} {n10 nat} {n11 (· + 2) nat}\"
"

def reasons : List (String × String) := [("n1", "not compared with the number"), ("n2", "needs the number of the bucket"), ("n3", "other buckets"), ("n4", "for 16 buckets"), ("n5", "not a constant"), ("n6", "depends on the state"), ("n8", "Array.get!Internal"), ("n9", "dbgTrace"), ("n11", "from the caller")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 11 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "bucket-table" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do throwError "{f}: not refused because of {why}"

/-- The refuted mutant: a table for a key that two buckets share. -/
def wrong (a : Array UInt8) : Array Nat := a.foldl (fun t x => t.modify x.toNat (· + 1)) ((Array.range 300).map fun _ => 0)
def right (a : Array UInt8) : Array Nat := (Array.range 300).map fun b => a.foldl (fun c x => if x == b.toUInt8 then c + 1 else c) 0
#guard wrong #[1] != right #[1]

/-- A source sees nothing of the carried theorems: it can not name them, and can use their names in this library itself. -/
def names : String := "
@[noinline] def f (a : Array Nat) : Array Nat := (Array.range 128).map fun b => a.foldl (fun s x => if x == b then s + 1 else s) 0
def seen : Nat := by first | (have _h := @LeanNative.Driver.BucketLaws.uint64; exact 1) | (open LeanNative.Driver.BucketLaws in exact 2) | exact 0
def LeanNative.Driver.BucketLaws.uint64 : Nat := 7
def LeanNative.Driver.BucketLaws.array : Nat := 8
@[noinline] def g (a : List Nat) : List Nat := (List.range 128).map fun b => a.foldl (fun s x => if x == b then s + 1 else s) 0
#eval IO.println s!\"{f #[3, 5, 3]} {g [3, 5, 3]} {seen} {LeanNative.Driver.BucketLaws.uint64}\"
"

/-- `c1` and `c2`: Lean shares the two conversions of `big` in the new function as in the old one. `c3`: there would be two for one, beside a
table that makes a list. `c4`: Lean knows `ord`, so no function goes through `big`. -/
def conversions : String := "
def pick (t : Nat) (a : Array Nat) : Array Nat := a.map fun x => if t == 0 then x else x + 1
def first (big : Array Nat) : Nat := match big.toList with | [] => 0 | x :: _ => x
@[noinline] def c1 (big a : Array Nat) : Nat := let t := match big.toList with | [] => 0 | x :: _ => x; (pick t (a.map (· * 2))).foldl (fun s x => s + x) (match big.toList with | [] => 0 | x :: _ => x)
@[noinline] def c2 (big a : Array Nat) : List Nat × Nat := let t := match big.toList with | [] => 0 | x :: _ => x; ((List.range 128).map fun b => a.foldl (fun s x => if x == b then s + 1 else s) 0, (pick t (a.map (· * 2))).foldl (fun s x => s + x) (match big.toList with | [] => 0 | x :: _ => x))
@[noinline] def c3 (a b : Array Nat) : List Nat × Nat := ((List.range 128).map fun b => a.foldl (fun s x => if x == b then s + 1 else s) 0, (b.map fun x => (Array.range x).toList.length).foldl Nat.add 0 + (b.map fun x => (Array.range x).toList.length).foldl Nat.max 0)
@[noinline] def c4 (a : Array Nat) (big : List Nat) : Nat × List Nat := let t := Array.ofFn (n := 128) fun b => (a.filter (· == b.val)).foldl (fun s x => s + x + 1) 0; let ord := Ordering.lt; (t.size + (a.map (· + 1)).foldl (· + ·) (let q := big.foldl (fun s u => big.foldl (fun s v => s + (u ^^^ v)) s) 0; match ord with | .lt => 0 | .eq => q | .gt => q + 1), big)
@[noinline] def d1 (a : Array Nat) : List Nat × List Nat := ((List.range 128).map fun b => a.foldl (fun s x => if x == b then s + 1 else s) 0, (List.range 200).map fun b => a.foldl (fun s x => if x == b then s + x else s) 0)
#eval IO.println s!\"{c1 #[1, 2] #[3, 4]} {c2 #[1, 2] #[3, 4]} {d1 #[3, 5, 3]} {c3 #[3, 5, 3] #[4, 5]} {c4 #[3, 5, 3] [1, 2]}\"
"

/-- Work that Lean does once per bucket, before the loop over the elements: in the new function it would do it once per element. `e3` does it in
a loop of its own too, and `e4` does no such work. -/
def perBucket : String := "
@[noinline] def stepWith {p : Prop} (d : Decidable p) (b s x : Nat) : Nat := if x == b then (if @decide p d then s + 1 else s) else s
@[noinline] def bucket {p : Prop} (d : Decidable p) (b : Nat) (a : Array Nat) : Nat := a.foldl (stepWith d b) 0
@[noinline] def e1 (l k : List Nat) (a : Array Nat) : Array Nat := let d : Decidable (l = k) := inferInstance; (Array.range 128).map fun b => bucket d b a
class Offset where
  offset : Nat
@[noinline] def costly (n : Nat) : Nat := (List.range n).foldl (· + ·) 0
@[instance_reducible] def mkOffset (n : Nat) : Offset := ⟨costly n⟩
@[noinline] def stepBy (o : Offset) (b s x : Nat) : Nat := if x == b then s + o.offset else s
@[noinline] def bucketBy (o : Offset) (b : Nat) (a : Array Nat) : Nat := a.foldl (stepBy o b) 0
@[noinline] def e2 (n : Nat) (a : Array Nat) : Array Nat := let o := mkOffset n; (Array.range 128).map fun b => bucketBy o b a
@[noinline] def e3 (n : Nat) (a : Array Nat) : Array Nat × Array Nat := let o := mkOffset n; ((Array.range 128).map fun b => bucketBy o b a, a.map fun x => costly n + x)
@[noinline] def e4 (n : Nat) (a : Array Nat) : Array Nat := (Array.range 128).map fun b => a.foldl (fun s x => if x == b then s + n else s) 0
#eval IO.println s!\"{e1 [1, 2] [1, 2] #[3, 5, 3]} {e2 9 #[3, 5, 3]} {e3 9 #[3, 5, 3]} {e4 9 #[3, 5, 3]}\"
"

/-- The test decides without the key, which takes work: by an instance of the program for the equation (`k1`) or for `==` (`k2`), or by one that
is handed on (`k3`). `k4` compares the key itself, and `k5` needs work only for an element that has a bucket. -/
def noKey : String := "
@[noinline] def costly (x : Nat) := (List.replicate x 1).length
theorem costly_eq (x : Nat) : costly x = x := by simp [costly]
def test (x b : Nat) : Decidable (costly x = b) := by rw [costly_eq]; exact inferInstance
@[noinline] def k1 (a : Array Nat) := (Array.range 128).map fun b => a.foldl (fun s x => @ite Nat (costly x = b) (test x b) (s + costly x) s) 0
def quick : DecidableEq Nat := fun x b => Nat.decEq x b
@[noinline] def k2 (a : Array Nat) := (Array.range 128).map fun b => a.foldl (fun s x => if @BEq.beq Nat (@instBEqOfDecidableEq Nat quick) (costly x) b then s + costly x else s) 0
@[noinline] def k3 (a : Array Nat) := (Array.range 128).map fun b => a.foldl (fun s x => @ite Nat (costly x = b) ((fun (_ y : Nat) (h : Decidable (costly y = b)) => h) (costly x) x (test x b)) (s + costly x) s) 0
@[noinline] def k4 (a : Array Nat) := (Array.range 128).map fun b => a.foldl (fun s x => @ite Nat (costly x = b) (Nat.decEq (costly x) b) (s + costly x) s) 0
@[noinline] def k5 (a : Array Nat) := (Array.range 128).map fun b => a.foldl (fun s x => let y := costly x; if x = b then s + y else s) 0
#eval IO.println s!\"{k1 #[3, 5, 3, 900]} {k2 #[3, 5, 3, 900]} {k3 #[3, 5, 3, 900]} {k4 #[3, 5, 3, 900]} {k5 #[3, 5, 3, 900]}\"
"

/-- Lean leaves out the test, because both branches are the same after a step or two, and with it the key. In `m1` and `m2` other calls of
`costly` go away, so the count does not show the new ones. `m3` keeps the test. The others still get their folds joined. -/
def noTest : String := "
@[noinline] def costly (x : Nat) := (List.replicate x 1).length
@[noinline] def m1 (a : Array Nat) := (Array.range 128).map fun b => ((a.map fun x => (costly (x % 2), x)).map (·.2)).foldl (fun s x => if costly x == b then s + 0 else s) b
@[noinline] def m2 (a : Array Nat) := ((List.range 128).map fun b => a.foldl (fun s x => if b = costly x then s else s) b, ((a.map fun x => (costly (x % 2), x)).map (·.2)).foldl (· + ·) 0)
@[noinline] def m3 (a : Array Nat) := (Array.range 128).map fun b => ((a.map fun x => (costly (x % 2), x)).map (·.2)).foldl (fun s x => if costly x == b then s + 1 else s) b
#eval IO.println s!\"{m1 #[3, 5, 3, 900]} {m2 #[3, 5, 3, 900]} {m3 #[3, 5, 3, 900]}\"
"

#guard Silent.ofTable == [``BucketLaws.started, ``BucketLaws.listed].map Carried.here

run_cmd Elab.Command.liftCoreM do
  for (source, yes, no) in [(names, ["f", "g"], []), (conversions, ["c1", "c2", "c4", "d1"], ["c3"]), (perBucket, ["e4"], ["e1", "e2", "e3"]),
      (noKey, ["k4", "k5"], ["k1", "k2", "k3"]), (noTest, ["m3"], ["m1", "m2"])] do
    let (entries, _, new) ← build source
    let (_, _, old) ← build source (rewrite := false)
    unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
    let on f := entries.any fun e => (e.getObjValAs? String "function").toOption == some f && installed e && !contains (toString e) "without bucket-table"
    unless yes.all on && !no.any on do throwError "{entries}"

end LeanNative.Tests.BucketTable
