import LeanNative.Driver.FuseLoops
import LeanNative.Transform.SafeLoops
import LeanNative.Tests.StockCodegenPrograms

/-! Programs whose loops `Driver/FuseLoops.lean` joins print what stock Lean prints, with 0, 1, 2,
15, 16, 17 and 100 elements. Where both loops can print or panic, and where the array between them
has another reader, they are left alone; the messages then keep their order. -/
namespace LeanNative.Tests.FuseLoops
open LeanNative.Tests.StockCodegen

/-- Each of these gets a fused twin. -/
def joined : List String := ["chain", "zipped", "ranged", "listed", "someHalf", "structs", "viaLet",
  "branch", "bigNat", "twoMaps", "quietSum", "strings", "Inner.hidden", "capture",
  "sized", "after",
  "c1", "c2", "c3", "c4", "c5", "c6", "c7", "c8", "c9", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8", "d9",
  "e3", "e4", "e5", "e6", "forLoudBody", "loudKept", "anyLoudTest", "rowSum", "countLoudTest",
  "h1", "h2", "h3", "h4", "h5", "h7"]
/-- None of these does. -/
def apart : List String := ["loud", "bothPanic", "twice", "keepsOwner", "part", "again", "swapped",
  "generic", "bothUnknown", "rowSizes",
  "e1", "e2", "stateOwnsRows", "rowsInState", "writesKept", "forLoudMap", "loudGone", "anyLoudMap", "sumLoud", "twice2", "twice3", "twice4",
  "countLoudMap", "countLoudRange",
  "n1", "n2", "n3", "n4", "n6", "h6"]

def programs : List String := [r##"def chain (a : Array UInt32) : UInt64 :=
  (((a.map (· * 3)).filter (· % 5 != 0)).map (fun (x : UInt32) => x ^^^ (x >>> 3))).foldl (fun s x => s * 7 + x.toUInt64) 1
def zipped (a : Array UInt32) (b : Array Nat) : Nat := (a.zip b).foldl (fun s p => 3 * s + p.1.toNat * p.2) 1
def ranged (n : Nat) : UInt64 := ((Array.range n).map (·.toUInt64 * 3)).foldl (fun s x => s * 5 + x) 0
def listed (n : Nat) : Nat := (((List.range n).filter (· % 3 != 1)).map (· + 2)).foldl (fun s x => s * 2 + x) 0
def someHalf (a : Array Nat) : Nat :=
  (a.filterMap fun x => if x % 2 == 0 then some (x / 2) else none).foldl (fun s x => s * 3 + x) 0
def generic {α : Type u} (f : α → Nat) (a : Array α) : Nat := (a.map f).foldl (fun s x => 2 * s + x) 0
structure Line where
  count : Nat
  cents : Nat
  paid : Bool
def structs (a : Array Line) : Nat := ((a.filter (!·.paid)).map (fun l => l.count * l.cents)).foldl (· + ·) 0
def bothUnknown (f : Nat → Nat) (g : Nat → Nat → Nat) (a : Array Nat) : Nat := (a.map f).foldl g 0
def rowSizes (a : Array (Array Nat)) : Nat := (a.map (·.set! 0 7)).foldl (fun s r => s * 3 + r.size) 0
def viaLet (a : Array UInt32) (k : UInt32) : UInt32 :=
  let xs : Array UInt32 := a.map (· * k)
  let ys := xs.filter (· % 2 == 1)
  ys.foldl (fun s x => s * 3 + x) k
def branch (a : Array UInt32) (k : UInt32) : UInt32 :=
  let xs := a.map (· + k)
  if k == 3 then 0 else xs.foldl (· * 3 + ·) 0
def bigNat (a : Array Nat) : Nat := (a.map (· + 2 ^ 70)).foldl (fun s x => s * 3 + x) 0
def twoMaps (a : Array Nat) : Array Nat := (a.map (· + 1)).map (· * 3)
def quietSum (a b : Array Nat) : Nat := (a.map (fun i => b[i]!)).foldl (fun s x => 3 * s + x) 0
def strings (a : Array Nat) : String := (a.map (fun x => x * x)).foldl (fun s x => s ++ s!"{x},") ""
namespace Inner
private def hidden (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0
def callScoped (a : Array Nat) : Nat := hidden a
end Inner
def capture (a b : Array Nat) : Nat :=
  let k := b.size
  (a.map (fun a => a + k)).foldl (fun k a => k * 3 + a + b.size) k
def sized (a : Array Nat) : Nat := let b := a.map (· * 3); b.foldl (fun s x => 3 * s + x) 1 % (a.size + 5)
def after (a : Array Nat) : Nat :=
  let m := a.foldl (· + ·) 1
  let d := a.map fun x => x * m
  d.foldl (fun s x => 3 * s + x) 0 / a.size
def loud (a : Array Nat) : Nat :=
  (a.map (fun x => dbgTrace s!"m{x}" fun _ => x + 1)).foldl (fun s x => dbgTrace s!"f{x}" fun _ => 3 * s + x) 0
def bothPanic (a b : Array Nat) : Nat := (a.map (fun i => b[i]!)).foldl (fun s x => 3 * s + b[x + 9]!) 0
def twice (a : Array Nat) : Nat := let b := a.map (· * 3); b.foldl (fun s x => 3 * s + x) b.size
def twice2 (a : Array Nat) : Nat := (a.map (· * 3)).foldl (fun s x => 3 * s + x) (a.map (· * 3)).size
def twice3 (a : Array Nat) : Nat := let b := a.filter (· > 3); b.foldr (fun x s => 3 * s + x) b.size
def twice4 (a : Array Nat) : Nat := let b := a.map (· + 3); b.foldl (fun s x => 3 * s + x) 0 (b.size / 2)
def keepsOwner (a : Array Nat) : Array Nat × Nat :=
  let b := a.map (· * 3)
  let c := a.push 1
  (c, b.foldl (fun s x => 3 * s + x) 0)
def part (a : Array Nat) : Nat := (a.map (· * 3)).foldl (fun s x => 3 * s + x) 0 1 5
def again (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (a.map (· + n)).foldl (· + ·) (again a n)
def slowSwap (a : Array Nat) : Nat := a.size
@[implemented_by slowSwap] def swapped (a : Array Nat) : Nat := (a.map fun _ => 1).foldl (· + ·) 0
def main (args : List String) : IO Unit := do
  let k := args.length
  for n in [0, 1, 2, 15, 16, 17, 100] do
    let ns := (Array.range n).map (· * 7 + k)
    let ws := ns.map (·.toUInt32)
    IO.println s!"{chain ws} {zipped ws ns} {zipped ws #[1, 2, 3]} {zipped #[5] ns} {ranged n} {listed n} {someHalf ns}"
    IO.println s!"{generic (·.toNat) ws} {viaLet ws 5} {branch ws 3} {branch ws 4} {bigNat ns} {twoMaps ns} {strings ns}"
    IO.println s!"{quietSum ns ns} {Inner.callScoped ns} {capture ns ns} {twice ns} {twice2 ns} {twice3 ns} {twice4 ns} {(keepsOwner ns).1} {(keepsOwner ns).2}"
    IO.println s!"{part ns} {again ns 4} {swapped ns} {loud (ns.extract 0 3)} {bothPanic (ns.extract 0 3) ns} {sized ns} {after ns} {ns}"
    let f := fun x => dbgTrace s!"f{x}" fun _ => x + 1
    let g := fun s x => dbgTrace s!"g{x}" fun _ => s * 3 + x
    IO.println s!"{bothUnknown f g (ns.extract 0 3)} {rowSizes (ns.map (Array.range ·))} {structs (ns.map fun x => ⟨x, x % 5, x % 3 == 0⟩)}"
"##,
r##"def c1 (a : Array UInt32) : UInt64 := (a.map (· * 3)).foldl (fun s x => s * 7 + x.toUInt64) 1
def c2 (a : Array UInt32) : UInt32 := (a.filter (· % 3 == 0)).foldl (· + ·) 0
def c3 (a : Array UInt32) : Array UInt32 := (a.map (· * 5)).filter (· % 3 == 0)
def c4 (a : Array UInt32) : Nat := (a.filter (· % 3 == 0)).size
def c5 (n : Nat) : UInt64 := (Array.range n).map (·.toUInt64 * 3) |>.foldl (· + ·) 0
def c6 (a : Array UInt32) : UInt32 := Id.run do
  let mut s := 0
  for x in (a.map (· * 3)).filter (· > 2) do
    if x == 7 then break
    s := s + x
  return s
def c7 (a : Array UInt32) : UInt32 := Id.run do
  let mut s := 0
  for x in a.map (· * 3) do s := s ^^^ x
  return s
def c8 (n : Nat) : Nat := Id.run do
  let mut s := 0
  for x in (Array.range n).filter (· % 3 == 1) do s := 3 * s + x
  return s
def c9 (a b : Array UInt32) : UInt32 := Id.run do
  let mut s := 0
  for (x, y) in a.zip b do s := s + x * y
  return s
def d1 (a : Array Nat) : IO Unit := do
  for x in (a.map (· * 3)).filter (· > 2) do IO.println x
def d2 (a : Array Nat) : StateM Nat Unit := do
  for x in a.filter (· > 2) do modify (· + x)
def d3 (a : Array Nat) : Bool := (a.map (· * 3)).any (· == 21)
def d4 (a : Array Nat) : Nat := (a.map (· * 3)).sum
def d5 (a : Array Nat) : Array Nat := (a.filter (· % 2 == 0)).map (· * 3)
def d6 (n : Nat) : Array Nat := (Array.range n).map (· * 3)
def d7 (a : Array Nat) : Bool := ((a.map (· * 3)).filter (· % 2 == 0)).all (· > 4)
def d8 (a b : Array Nat) : Array Nat := (a.zip b).map fun (x, y) => x * y
def d9 (a : List Nat) : IO Unit := do for x in a.map (· * 3) do IO.println x
def e1 (a : Array Nat) : Nat := (a.filter (· > 3)).size + (a.filter (· > 3)).foldl (· + ·) 0
def e2 (a : Array Nat) : Nat := let b := a.filter (· > 3); b.size + b.foldl (· + ·) 0
def e3 (a : Array Nat) : Nat := let b := a.filter (· > 3); b.size
def e4 {m} [Monad m] (a : Array Nat) (f : Nat → m Unit) : m Unit := do for x in a.filter (· > 3) do f x
def e5 (a : Array Nat) : ExceptT String (StateM Nat) Nat := do
  let ys := (a.map (· + 1)).filterMap fun x => if x % 2 == 0 then some (x, x + 1) else none
  for (x, y) in ys do
    if x == 12 then throw "twelve"
    modify (· * 3 + x + y)
  get
def e6 (a : Array Nat) : Nat := ((a.filter (· > 3)).filter (· < 90)).countP (· % 2 == 0)
def main (args : List String) : IO Unit := do
  let k := args.length
  for n in [0, 1, 2, 15, 16, 17, 100] do
    let ns := (Array.range n).map (· * 7 + k)
    let ws := ns.map (·.toUInt32)
    IO.println s!"{c1 ws} {c2 ws} {c3 ws} {c4 ws} {c5 n} {c6 ws} {c7 ws} {c8 n} {c9 ws ws}"
    d1 ns; IO.println ((d2 ns).run 5).2; d9 ns.toList
    IO.println s!"{d3 ns} {d4 ns} {d5 ns} {d6 n} {d7 ns} {d8 ns ns} {e1 ns} {e2 ns} {e3 ns}"
    e4 ns fun x => IO.println s!"e4 {x}"
    IO.println s!"{repr ((e5 ns).run.run 1).1.toOption} {((e5 ns).run.run 1).2} {e6 ns}"
"##,
r##"-- What a fused loop holds on to while it runs: `dbgTraceIfShared` prints if a write would copy.
def stateOwnsRows (a : Array (Array Nat)) : Array (Array Nat) := (a.map (·.size)).foldl
  (fun s k => s.modify (k % s.size) fun r => (dbgTraceIfShared "row" r).push k) a
def rowsInState : StateM (Array (Array Nat)) Unit := do
  for k in (← get).map (·.size) do
    modify fun s => s.modify (k % s.size) fun r => (dbgTraceIfShared "state" r).push k
def writesKept (a : Array (Array Nat)) : Array (Array Nat) :=
  (a.filter (·.size % 2 == 1)).map fun r => (dbgTraceIfShared "kept" r).push 1
def rowSum (a : Array (Array Nat)) : Nat := (a.map (·.size)).foldl (· + ·) 0
-- Loops that stop early, run backwards or drop calls.
def forLoudBody (a : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in a.map (· + 1) do
    if x > 20 then break
    s := dbgTrace s!"body {x}" fun _ => s + x
  return s
def forLoudMap (a : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in a.map (fun x => dbgTrace s!"map {x}" fun _ => x + 1) do
    if x > 9 then break
    s := s + x
  return s
def loudKept (a : Array Nat) : Nat := (a.filter fun x => dbgTrace s!"p{x}" fun _ => x > 9).size
def countLoudTest (a : Array Nat) : Nat := (a.map (· + 1)).countP fun x => dbgTrace s!"t{x}" fun _ => x > 9
def countLoudMap (a : Array Nat) : Nat := (a.map fun x => dbgTrace s!"cm{x}" fun _ => x + 1).countP (· > 9)
def countLoudRange (n : Nat) : Nat := (Array.range n).countP fun x => dbgTrace s!"r{x}" fun _ => x > 9
def loudGone (a : Array Nat) : Nat := (a.map fun x => dbgTrace s!"gone{x}" fun _ => x > 9).size
def anyLoudTest (a : Array Nat) : Bool := (a.map (· + 1)).any fun x => dbgTrace s!"q{x}" fun _ => x > 9
def anyLoudMap (a : Array Nat) : Bool := (a.map fun x => dbgTrace s!"m{x}" fun _ => x + 1).any (· > 9)
def sumLoud (a : Array Nat) : Nat := (a.map fun x => dbgTrace s!"sum{x}" fun _ => x + 1).sum
-- Loops in functions of their own.
def compact (a : Array UInt32) : Array UInt32 := a.filter fun x => x % 3 == 0
def scale (k : UInt32) (a : Array UInt32) : Array UInt32 := a.map (· * k)
@[noinline] def stays (a : Array UInt32) : Array UInt32 := a.filter fun x => x % 3 == 0
def total (a : Array UInt32) : UInt64 := a.foldl (fun h x => h * 31 + x.toUInt64) 7
def withSize (a : Array UInt32) : UInt64 := a.foldl (fun h x => h * 31 + x.toUInt64) a.size.toUInt64
def noisy (a : Array Nat) : Nat := (a.map fun x => dbgTrace s!"o{x}" fun _ => x).foldl (fun s x => dbgTrace s!"i{x}" fun _ => s + x) 0
def spoken (a : Array Nat) : Array Nat := a.map fun x => dbgTrace s!"y{x}" fun _ => x + 1
def h1 (a : Array UInt32) : UInt64 := (compact a).foldl (fun h x => h * 31 + x.toUInt64) 7
def h2 (a : Array UInt32) : UInt64 := total (compact (scale 7 a))
def h3 (a : Array UInt32) : UInt64 := let b := compact a; let c := scale 3 b; total c
def h4 (a : Array UInt32) : UInt64 := Id.run do
  let mut s := 0
  for x in compact a do s := s * 3 + x.toUInt64
  return s
def h5 (a : Array UInt32) : Nat := (compact a).size
def n1 (a : Array UInt32) : UInt64 := total (stays a)
def n2 (a : Array UInt32) : UInt64 := withSize (compact a)
def n3 (a : Array UInt32) : UInt64 := total (scale (total a).toUInt32 a)
def n4 (a : Array UInt32) : UInt64 := let b := compact a; total b + b.size.toUInt64
def n5 (a : Array Nat) : Nat := noisy (a.map (· + 1))
def n6 (a : Array Nat) : Nat := (spoken a).foldl (fun s x => dbgTrace s!"n{x}" fun _ => s + x) 0
def h6 (a : Array Nat) : Nat := let b := spoken a; let c := b.size; c + 1
def h7 (a : Array Nat) : Nat := (spoken a).foldl (· + ·) 0
def main (args : List String) : IO Unit := do
  let k := args.length
  for n in [0, 1, 2, 15, 16, 17, 100] do
    let ns := (Array.range n).map (· * 7 + k)
    let ws := ns.map (·.toUInt32)
    IO.println s!"{h1 ws} {h2 ws} {h3 ws} {h4 ws} {h5 ws} {n1 ws} {n2 ws} {n3 ws} {n4 ws}"
    IO.println s!"{n5 ns} {n6 ns} {h6 ns} {h7 ns}"
    let rows := fun (_ : Unit) => (Array.range (n % 20)).map (Array.replicate · k)
    IO.println s!"{stateOwnsRows (rows ())} {(rowsInState.run (rows ())).2} {writesKept (rows ())} {rowSum (rows ())}"
    IO.println s!"{forLoudBody ns} {forLoudMap ns} {loudKept ns} {countLoudTest ns} {countLoudMap ns} {countLoudRange n} {loudGone ns} {anyLoudTest ns} {anyLoudMap ns} {sumLoud ns}"
"##]

/-- Each program prints what stock Lean prints, on both streams; exactly the functions in `joined`
get a twin. -/
def check (programs joined apart : List String) : Lean.Elab.Command.CommandElabM Unit :=
    withHarness fun h => do
  let mut found := []
  for program in programs do
    IO.FS.writeFile (h.path "Fuse.lean") program
    let c ← IO.Process.output {
      cmd := h.lean, cwd := some h.dir, args := #["-c", "Fuse.c", "Fuse.lean"] }
    unless c.exitCode == 0 do throw <| IO.userError s!"stock: {c.stdout}{c.stderr}"
    let leanc := ((System.FilePath.mk h.lean).withFileName "leanc").toString
    let l ← IO.Process.output { cmd := leanc, args := #["-O2", "-o", h.path "stock", h.path "Fuse.c"] }
    unless l.exitCode == 0 do throw <| IO.userError s!"leanc: {l.stderr}"
    let want ← IO.Process.output { cmd := h.path "stock", args := #["5"], env := #[("LEAN_BACKTRACE", some "0")] }
    unless want.exitCode == 0 && want.stdout.length > 1000 do throw <| IO.userError "stock run"
    let r ← h.build [h.path "Fuse.lean"] "Fuse" (dataflow := false)
    if r.exitCode != 0 then h.fail s!"build failed: {r.stderr.take 600}"
    else
      let got ← IO.Process.output { cmd := h.path "Fuse", args := #["5"], env := #[("LEAN_BACKTRACE", some "0")] }
      unless got.stdout == want.stdout do h.fail "stdout differs from stock"
      unless got.stderr == want.stderr do h.fail s!"messages differ from stock: {got.stderr.take 600}"
    let some dir ← LeanNative.Driver.BuildExe.safeLoopsDir? | throw <| IO.userError "no loops module"
    found := found ++ (← LeanNative.Driver.BuildExe.withElaboratedFile (h.path "Fuse.lean")
      (loops? := some dir) (act := do
      let env ← Lean.getEnv
      let has (n : String) (suffix : Lean.Name) :=
        let n := n.toName
        env.contains (n ++ suffix) || env.contains (Lean.mkPrivateName env n ++ suffix)
      return (joined ++ apart).filterMap fun n =>
        if has n .anonymous then some (n, has n `_fused_eq) else none))
  -- Each name once, fused if and only if it is in `joined`.
  let wrong := (joined ++ apart).filter fun n =>
    found.filter (·.1 == n) != [(n, joined.contains n)]
  unless wrong.isEmpty do h.fail s!"not fused, or fused in error: {wrong}"

run_cmd check programs joined apart

/-- `f` is replaced and `main` calls its twin. `g` and its string go with `f`; `both` stays for the
twin, `kept` (named by that string only) because it is exported, and the boxed `f` goes as nothing uses it. -/
def cText : String := "// Module: Main
#include <lean/lean.h>
#ifdef __cplusplus
extern \"C\" {
#endif
LEAN_EXPORT uint8_t l_f(uint8_t);
static const lean_string_object l_g___closed__0_value = {.m_data = \"l_kept {;\"};
#define l_g___closed__0 ((lean_object*)&l_g___closed__0_value)
LEAN_EXPORT uint8_t l_both(uint8_t x){
_start:
{
return x;
}
}
LEAN_EXPORT uint8_t l_g(uint8_t x){
{
return l_both(l_g___closed__0);
}
}
LEAN_EXPORT uint8_t l_f(uint8_t x){
return l_g(x);
}
LEAN_EXPORT uint8_t l_f___boxed(uint8_t x){
return l_f(x);
}
LEAN_EXPORT uint8_t l_kept(uint8_t x){
return x;
}
LEAN_EXPORT uint8_t l_f___fused(uint8_t x){
return l_both(x);
}
int main(int argc, char ** argv) {
return l_f___fused(1);
}
#ifdef __cplusplus
}
#endif
"

open LeanNative.Driver.BuildExe in
run_cmd do
  let defines (c n : String) : Bool := (c.splitOn s!"{n}(uint8_t x)\{").length == 2
  unless String.intercalate "\n" ((cPieces cText).map (·.text)).toList == cText do throwError "pieces"
  unless (dropReplaced cText [] ["l_f___boxed"] []).1 == cText do throwError "nothing is replaced"
  let (c, gone) := dropReplaced cText ["l_f"] ["l_f___boxed", "l_g", "l_both"] ["l_kept"]
  for n in ["l_f", "l_g", "l_f___boxed"] do
    unless gone.contains n && defines cText n && !defines c n do throwError "{n} stays"
  for n in ["l_both", "l_f___fused", "l_kept"] do
    if gone.contains n || !defines c n then throwError "{n} is gone"
  -- With a caller outside, `f` and all it uses stay.
  let called := cText ++ "LEAN_EXPORT uint8_t l_h(uint8_t x){\nreturn l_f(x);\n}\n"
  for n in ["l_f", "l_g", "l_both"] do
    unless defines (dropReplaced called ["l_f"] ["l_f___boxed"] []).1 n do throwError "{n} has a caller"

end LeanNative.Tests.FuseLoops
