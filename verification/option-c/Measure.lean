import Lean.Replay
import Lean.Util.FoldConsts

/-! Measures what a kernel run on a theorem costs. For the study only; it decides nothing.

`measure closure MODULE THEOREM`: modules, bytes and constants that `THEOREM` needs, by root.
`measure replay MODULE THEOREM all|closure`: the kernel checks every constant outside `Init` and `Std`, or only those the theorem needs,
on top of `Init` and `Std` (trust level 0). -/

open Lean

def isStock (n : Name) : Bool := [`Init, `Std].contains n.getRoot

def used (c : ConstantInfo) : Array Name :=
  let v := match c with
    | .thmInfo t => t.value.getUsedConstants
    | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo o => o.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray ++ i.all.toArray ++ #[.str i.name "rec"]
    | .ctorInfo i => #[i.induct]
    | .recInfo r => r.all.toArray ++ r.rules.toArray.flatMap (·.rhs.getUsedConstants)
    | _ => #[]
  c.type.getUsedConstants ++ v

partial def reach (env : Environment) (stop : Name → Bool) (todo : List Name) (seen : Std.HashSet Name) : Std.HashSet Name :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || stop n then reach env stop rest seen else
    match env.find? n with
    | none => reach env stop rest seen
    | some c => reach env stop ((used c).toList ++ rest) (seen.insert n)

def timed {α : Type} (what : String) (act : IO α) : IO α := do
  let t ← IO.monoMsNow
  let r ← act
  IO.println s!"{what}: {(← IO.monoMsNow) - t} ms"
  return r

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mode :: mod :: thm :: rest := args | return 2
  let env ← timed "import of everything" (importModules #[{ module := mod.toName }] {} (trustLevel := 0) (loadExts := false))
  let names := env.header.moduleNames
  let mut sizes : Std.TreeMap String (Nat × Nat × Nat × Nat) := {}
  for n in names, d in env.header.moduleData do
    let mut b := 0
    let base ← findOLean n
    for p in [base, base.addExtension "server", base.addExtension "private"] do
      if ← p.pathExists then b := b + (← p.metadata).byteSize.toNat
    let (m, s, c, k) := sizes.getD (toString n.getRoot) (0, 0, 0, 0)
    sizes := sizes.insert (toString n.getRoot) (m + 1, s + b, c + d.constNames.size, k + if d.isModule then 1 else 0)
  IO.println "root: modules, bytes, constants, modules of the module system"
  for (r, m, s, c, k) in sizes do IO.println s!"  {r}: {m}, {s}, {c}, {k}"
  let foreign (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => isStock names[i.toNat]!
    | none => true
  let need ← timed "closure" do
    let r := reach env foreign [thm.toName] {}
    if r.isEmpty then throw (.userError "no theorem")
    return r
  let mut perRoot : Std.TreeMap String (Nat × NameSet) := {}
  for n in need do
    let some i := env.getModuleIdxFor? n | continue
    let m := names[i.toNat]!
    let (k, s) := perRoot.getD (toString m.getRoot) (0, {})
    perRoot := perRoot.insert (toString m.getRoot) (k + 1, s.insert m)
  IO.println "needed by the theorem, outside Init and Std: constants, modules"
  for (r, k, s) in perRoot do IO.println s!"  {r}: {k}, {s.size}"
  if mode == "closure" then return 0
  let base ← importModules #[{ module := `Init }, { module := `Std }] {} (trustLevel := 0) (loadExts := false)
  let mut todo : Std.HashMap Name ConstantInfo := {}
  for n in names, d in env.header.moduleData do
    if isStock n then continue
    for c in d.constants do
      if rest == ["all"] || need.contains c.name then
        -- a theorem that two modules have both made
        unless base.contains c.name do todo := todo.insert c.name ((env.find? c.name).getD c)
  IO.println s!"constants for the kernel: {todo.size}"
  let _ ← timed "kernel" (base.toKernelEnv.replay todo)
  IO.println "accepted"
  return 0
