import LeanNative.Driver.FuseLoops
import LeanNative.Tests.StockCodegenPrograms

/-! Programs whose loops `Driver/FuseLoops.lean` joins print what stock Lean prints, with 0, 1, 2,
15, 16, 17 and 100 elements. Where both loops can print or panic, and where the array between them
has another reader, they are left alone; the messages then keep their order. -/
namespace LeanNative.Tests.FuseLoops
open LeanNative.Tests.StockCodegen

/-- Each of these gets a fused twin. -/
def joined : List String := ["chain", "zipped", "ranged", "listed", "someHalf", "structs", "viaLet",
  "branch", "bigNat", "twoMaps", "quietSum", "strings", "Inner.hidden", "capture",
  "sized", "after"]
/-- None of these does. -/
def apart : List String := ["loud", "bothPanic", "twice", "keepsOwner", "part", "again", "swapped",
  "generic", "bothUnknown", "rowSizes"]

def program : String := r##"def chain (a : Array UInt32) : UInt64 :=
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
    IO.println s!"{quietSum ns ns} {Inner.callScoped ns} {capture ns ns} {twice ns} {(keepsOwner ns).1} {(keepsOwner ns).2}"
    IO.println s!"{part ns} {again ns 4} {swapped ns} {loud (ns.extract 0 3)} {bothPanic (ns.extract 0 3) ns} {sized ns} {after ns} {ns}"
    let f := fun x => dbgTrace s!"f{x}" fun _ => x + 1
    let g := fun s x => dbgTrace s!"g{x}" fun _ => s * 3 + x
    IO.println s!"{bothUnknown f g (ns.extract 0 3)} {rowSizes (ns.map (Array.range ·))} {structs (ns.map fun x => ⟨x, x % 5, x % 3 == 0⟩)}"
"##

run_cmd withHarness fun h => do
  IO.FS.writeFile (h.path "Fuse.lean") program
  let c ← IO.Process.output {
    cmd := h.lean, cwd := some h.dir, args := #["-c", "Fuse.c", "Fuse.lean"] }
  unless c.exitCode == 0 do throw <| IO.userError s!"stock: {c.stdout}{c.stderr}"
  let leanc := ((System.FilePath.mk h.lean).withFileName "leanc").toString
  let l ← IO.Process.output { cmd := leanc, args := #["-O2", "-o", h.path "stock", h.path "Fuse.c"] }
  unless l.exitCode == 0 do throw <| IO.userError s!"leanc: {l.stderr}"
  let want ← IO.Process.output { cmd := h.path "stock", args := #["5"], env := #[("LEAN_BACKTRACE", some "0")] }
  unless want.exitCode == 0 && want.stdout.length > 1000 && want.stderr.length > 100 do
    throw <| IO.userError "stock run"
  let r ← h.build [h.path "Fuse.lean"] "Fuse" (dataflow := false)
  if r.exitCode != 0 then h.fail s!"build failed: {r.stderr.take 600}"
  else
    let got ← IO.Process.output { cmd := h.path "Fuse", args := #["5"], env := #[("LEAN_BACKTRACE", some "0")] }
    unless got.stdout == want.stdout do h.fail "stdout differs from stock"
    unless got.stderr == want.stderr do h.fail s!"messages differ from stock: {got.stderr.take 600}"
  let some dir ← LeanNative.Driver.BuildExe.safeLoopsDir? | throw <| IO.userError "no loops module"
  let twins ← LeanNative.Driver.BuildExe.withElaboratedFile (h.path "Fuse.lean")
    (loops? := some dir) (act := do
    let env ← Lean.getEnv
    let has (n : String) :=
      let n := n.toName
      env.contains (n ++ `_fused_eq) || env.contains (Lean.mkPrivateName env n ++ `_fused_eq)
    return (joined.filter (!has ·), apart.filter has))
  unless twins == ([], []) do h.fail s!"not fused, or fused in error: {twins}"

end LeanNative.Tests.FuseLoops
