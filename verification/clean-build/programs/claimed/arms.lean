/-! Functions from words to a word: which are claimed, and for the others the first constant that the list does not have. -/

-- claimed: a loop, a helper that is recursive, a class and a proposition of the file, an instance of the toolchain, a name that needs «»
def loop (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 31 + i.toUInt64) 7
def down : Nat → UInt64 → UInt64 | 0, a => a | k + 1, a => down k (a ^^^ 5)
def helper (n m : UInt64) : UInt64 := down n.toNat m
class Seed (α : Type) where seed : α
instance : Seed UInt64 := ⟨11⟩
def byClass (n : UInt64) : UInt64 := n + Seed.seed
inductive Small (n : UInt64) : Prop | intro (h : n = n)
def guarded (n : UInt64) (_ : Small n) : UInt64 := n + 1
def byProof (n : UInt64) : UInt64 := guarded n ⟨rfl⟩
def even (n : UInt64) : UInt64 := if n % 2 == 0 then 1 else 0
abbrev Word := UInt64
def byAbbrev (n : Word) : Word := loop n
def «two words» (n : UInt64) : UInt64 := n

-- not from words to a word: no line
def constant : UInt64 := 5
def sum (a : Array UInt64) : UInt64 := a.foldl (· + ·) 0
def narrow (n : UInt64) : UInt32 := n.toUInt32

-- not claimed
def state (n : UInt64) : UInt64 := runST fun σ => do let r : ST.Ref σ UInt64 ← ST.mkRef n; r.modify (· + 1); r.get
def viaState (n : UInt64) : UInt64 := state n
def asAction (n : UInt64) : UInt64 := (fun (_ : IO Unit) => n) (pure ())
def asTask (n : UInt64) : UInt64 := (Task.spawn fun _ => n).get
def asThunk (n : UInt64) : UInt64 := (Thunk.mk fun _ => n).get
def sleeps (n : UInt64) : UInt64 := dbgSleep 0 fun _ => n
def pointer (n : UInt64) : UInt64 := if withPtrEq n n (fun _ => true) (fun _ => rfl) then n else 0
def panics (n : UInt64) : UInt64 := if n == 0 then panic! "zero" else n
def list (n : UInt64) : UInt64 := [n].length.toUInt64
structure Pair where (a b : UInt64)
def pair (n : UInt64) : UInt64 := (Pair.mk n n).a
opaque hidden : UInt64 → UInt64
def useHidden (n : UInt64) : UInt64 := hidden n
def slow (n : UInt64) : UInt64 := n + 1
def fast (n : UInt64) : UInt64 := dbgSleep 0 fun _ => n + 1
@[csimp] theorem slow_eq_fast : @slow = @fast := rfl
def replaced (n : UInt64) : UInt64 := slow n

def main : IO Unit := do
  IO.println s!"{loop 3} {helper 3 4} {byClass 1} {byProof 1} {even 4} {byAbbrev 2} {«two words» 1} {constant} {sum #[1, 2]} {narrow 5}"
  IO.println s!"{viaState 1} {asAction 1} {asTask 1} {asThunk 1} {sleeps 1} {pointer 1} {panics 1} {list 1} {pair 1} {useHidden 1} {replaced 1}"
