import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.SortedSearch`: which proof-carrying sorted linear scans become `O(log n)` binary searches, and which stay linear -/

namespace LeanNative.Tests.SortedSearch
open Lean LeanNative.Driver SourceRewrite

def forms : String := "
structure SortedU32 where
  keys : Array UInt32
  queries : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

def firstGE32 (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE32 keys q (i + 1)
  else keys.size

def firstGT32 (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] > q then i else firstGT32 keys q (i + 1)
  else keys.size

@[noinline] def y1 (x : SortedU32) : Array UInt32 :=
  x.queries.map fun q => (firstGE32 x.keys q 0).toUInt32

@[noinline] def y2 (x : SortedU32) : Array UInt32 :=
  x.queries.map fun q => (firstGT32 x.keys q 0).toUInt32

def firstGEInt (a : Array Int) (q : Int) (i : Nat) : Nat :=
  if h : i < a.size then
    if q ≤ a[i] then i else firstGEInt a q (1 + i)
  else a.size

@[noinline] def y3 (a : Array Int) (qs : Array Int)
    (_hsorted : ∀ i, (h : i + 1 < a.size) → a[i] ≤ a[i + 1]) : Array Nat :=
  qs.map fun q => firstGEInt a q 0

-- Recursive helper ending in `?` called from a command containing no `map`/`fold` loopWord (Astra P2b):
def scanGE? (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else scanGE? keys q (i + 1)
  else keys.size

def runTwo (f : UInt32 → Nat) (q : UInt32) : Nat := f q + f (q + 1)

@[noinline] def y4 (x : SortedU32) (q : UInt32) : Nat :=
  runTwo (fun v => scanGE? x.keys v 0) q
"

def lookalikes : String := "
-- Unsorted array (no sortedness proof in scope -> silently left untouched!):
@[noinline] def u1 (keys : Array UInt32) (qs : Array UInt32) : Array UInt32 :=
  qs.map fun q => (firstGE32 keys q 0).toUInt32

-- Non-atomic array expression `keys.push q` (skipped before proof search, Astra P2a):
@[noinline] def u2 (keys : Array UInt32) (q : UInt32) : Nat :=
  firstGE32 (keys.push q) q 0

-- Wrong base case (`0` instead of `keys.size`):
def badBase (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else badBase keys q (i + 1)
  else 0
@[noinline] def n1 (x : SortedU32) : Array UInt32 :=
  x.queries.map fun q => (badBase x.keys q 0).toUInt32

-- Anti-monotone direction (`keys[i] ≤ q` on ascending array is NOT monotone true!):
def badDir (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≤ q then i else badDir keys q (i + 1)
  else keys.size
@[noinline] def n2 (x : SortedU32) : Array UInt32 :=
  x.queries.map fun q => (badDir x.keys q 0).toUInt32

-- Side effect (`dbgTrace`) inside worker:
def loudGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if (dbgTrace \"srch\" fun _ => keys[i]) ≥ q then i else loudGE keys q (i + 1)
  else keys.size
@[noinline] def n3 (x : SortedU32) : Array UInt32 :=
  x.queries.map fun q => (loudGE x.keys q 0).toUInt32
"

def runs : String := "
theorem sortedDup6 : ∀ i, (h : i + 1 < (#[10, 20, 20, 20, 35, 50] : Array UInt32).size) →
    (#[10, 20, 20, 20, 35, 50] : Array UInt32)[i] ≤ (#[10, 20, 20, 20, 35, 50] : Array UInt32)[i + 1]
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => by decide +revert
  | _ + 5, h => by simp at h; omega

theorem sortedInt6 : ∀ i, (h : i + 1 < (#[-10, -3, -3, 0, 7, 12] : Array Int).size) →
    (#[-10, -3, -3, 0, 7, 12] : Array Int)[i] ≤ (#[-10, -3, -3, 0, 7, 12] : Array Int)[i + 1]
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => by decide +revert
  | _ + 5, h => by simp at h; omega

theorem sortedOne5 : ∀ i, (h : i + 1 < (#[5] : Array UInt32).size) →
    (#[5] : Array UInt32)[i] ≤ (#[5] : Array UInt32)[i + 1] :=
  fun _ h => by simp at h

#eval show IO Unit from do
  let sEmpty : SortedU32 := SortedU32.mk #[] #[0, 5] (fun _ h => absurd h (Nat.not_lt_zero _))
  let sDup : SortedU32 := SortedU32.mk #[10, 20, 20, 20, 35, 50] #[0, 10, 15, 20, 21, 35, 50, 99] sortedDup6
  let sOne : SortedU32 := SortedU32.mk #[5] #[5] sortedOne5
  IO.println s!\"y1: {y1 sEmpty} {y1 sDup}\"
  IO.println s!\"y2: {y2 sEmpty} {y2 sDup}\"
  IO.println s!\"y3: {y3 #[-10, -3, -3, 0, 7, 12] #[-20, -10, -3, -2, 0, 12, 13] sortedInt6}\"
  IO.println s!\"y4: {y4 sEmpty 5} {y4 sDup 20} {y4 sDup 21}\"
  IO.println s!\"u1: {u1 #[30, 10, 20] #[15, 25]} u2: {u2 #[10, 20] 15}\"
  IO.println s!\"n1: {n1 sDup} n2: {n2 sDup}\"
  IO.println s!\"n3: {n3 sOne}\"
"

def reasons : List (String × String) := [
  ("n1", "base branch"),
  ("n2", "threshold test"),
  ("n3", "dbgTrace")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 4 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "sorted-search" do throwError "{e}"
  if entries.any (text · "function" == "u1") then throwError "unsorted u1 should be silently skipped"
  if entries.any (text · "function" == "u2") then throwError "non-atomic u2 should be silently skipped"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do
      throwError "{f}: not refused because of '{why}' in {entries}"

-- Standalone recursive sorted-search file containing ZERO `loopWords` / `"map"` substrings (Astra R2 P2b):
def standaloneScanSrc : String := "
structure SortedBox where
  keys : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

def scanGE? (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else scanGE? keys q (i + 1)
  else keys.size

def pairQuery (f : UInt32 → Nat) (q : UInt32) : Nat := f q + f (q + 1)

@[noinline] def standaloneQuery (x : SortedBox) (q : UInt32) : Nat :=
  pairQuery (fun v => scanGE? x.keys v 0) q

theorem sortedBox4 : ∀ i, (h : i + 1 < (#[10, 20, 20, 40] : Array UInt32).size) →
    (#[10, 20, 20, 40] : Array UInt32)[i] ≤ (#[10, 20, 20, 40] : Array UInt32)[i + 1]
  | 0, _ | 1, _ | 2, _ => by decide +revert
  | _ + 3, h => by simp at h; omega

#eval show IO Unit from do
  let b : SortedBox := SortedBox.mk #[10, 20, 20, 40] sortedBox4
  IO.println (standaloneQuery b 20)
"

#guard !(SourceRewrite.loopWords ++ ["map"]).any (SourceRewrite.mentions standaloneScanSrc)

run_cmd Elab.Command.liftCoreM do
  unless ← SourceRewrite.wanted standaloneScanSrc do
    throwError "standaloneScanSrc should be accepted by SourceRewrite.wanted without any loopWords"
  let (sEntries, _, sNew) ← build standaloneScanSrc
  let (_, _, sOld) ← build standaloneScanSrc (rewrite := false)
  unless sNew == sOld && sNew.trimAscii.toString == "4" do
    throwError "standaloneScanSrc output mismatch: {sNew} vs {sOld}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  let some se := sEntries.find? (text · "function" == "standaloneQuery")
    | throwError "standaloneQuery was not rewritten: {sEntries}"
  unless installed se && contains (toString se) "sorted-search" do
    throwError "standaloneQuery unexpected receipt: {se}"

/-- Two-sided regression witness (unsorted input mutant): applying `fastFirst` without the `MonoElem` sortedness invariant
    disagrees with `slowFirst` on an unsorted array `#[30, 10, 20]`, whereas on sorted `#[10, 20, 30]` they agree! -/
def unsortedSample : Array UInt32 := #[30, 10, 20]
def sortedSample : Array UInt32 := #[10, 20, 30]

#guard SortedSearchLaws.fastFirst unsortedSample.size (fun i hi => unsortedSample[i]'hi) (fun x => decide (15 ≤ x)) !=
       SortedSearchLaws.slowFirst unsortedSample.size (fun i hi => unsortedSample[i]'hi) (fun x => decide (15 ≤ x))
#guard SortedSearchLaws.fastFirst sortedSample.size (fun i hi => sortedSample[i]'hi) (fun x => decide (15 ≤ x)) ==
       SortedSearchLaws.slowFirst sortedSample.size (fun i hi => sortedSample[i]'hi) (fun x => decide (15 ≤ x))

end LeanNative.Tests.SortedSearch
