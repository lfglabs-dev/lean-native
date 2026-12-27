import Lean.Data.Json
import LeanNative.Transform.Decision.Pipeline
import LeanNative.Driver.BackendMode
import LeanNative.Driver.ArtifactCache

/-!
# `build-exe --opt-facts FILE` (`LeanNative.Driver.OptFacts`)

Writes the decision records of the default passes as JSON, and which declarations fell back to stock. The file comes last:
a build that fails before that leaves it as it was.
-/

namespace LeanNative.Driver.OptFacts
open Lean (Json toJson)
open LeanNative.Transform.Decision

def flag := "--opt-facts"

/-- The file named by the flag, `""` without the flag. A flag without a file is an error. -/
def outputOf (args : List String) : Except String String :=
  let rec values : List String → List String
    | [] => []
    | tok :: rest =>
      if tok.startsWith (flag ++ "=") then (tok.drop (flag.length + 1)).toString :: values rest
      else if tok == flag then
        match rest with
        | file :: rest => (if file.startsWith "-" then "" else file) :: values rest
        | [] => [""]
      else values rest
  match values args with
  | [] => .ok ""
  | [""] => .error s!"[lean-native] {flag} needs a file"
  | [file] => .ok file
  | _ => .error s!"[lean-native] {flag} given more than once"

/-- How a site ended. The three cases exclude each other, so they add up to the sites considered. -/
def outcome (r : Record) : String :=
  match r.why? with
  | none => "applied"
  | some (_, true, _) => "refused"
  | some (_, false, _) => "not-eligible"

def recordJson (r : Record) : Json :=
  .mkObj <| [("decl", .str r.decl), ("kind", .str r.kind.code), ("site", toJson r.site), ("outcome", .str (outcome r))] ++
    match r.why? with
    | none => []
    | some (code, _, numbers) => ("reason", .str code) ::
        if numbers.isEmpty then [] else [("numbers", .mkObj (numbers.map fun (k, n) => (k, toJson n)))]

/-- One stage. `reasons` lists all there are, also those without a site. -/
def stageJson (i : Nat) (s : Stage) : Json :=
  let count (o : String) := s.sites.countP (outcome · == o)
  .mkObj [("stage", toJson i), ("pass", .str s.pass), ("considered", toJson s.sites.length),
    ("applied", toJson (count "applied")), ("refused", toJson (count "refused")),
    ("not_eligible", toJson (count "not-eligible")),
    ("reasons", .arr <| s.reasons.toArray.map fun (code, refusal) =>
      .mkObj [("reason", .str code), ("outcome", .str (if refusal then "refused" else "not-eligible")),
        ("sites", toJson (s.sites.countP fun r => r.why?.any (·.1 == code)))]),
    ("decisions", .arr (s.sites.toArray.map recordJson))]

def fallbackJson (name reason : String) : Json := .mkObj [("decl", .str name), ("reason", .str reason)]

/-- The callees of `d` that nothing provides: no runtime shim, no signature, no native declaration. They are the cause
when `d` is dropped after the passes; without one it is an entry point or a constant. -/
def unresolved (final : IR.LNIR0.Module) (native : List String) (d : String) : List String :=
  match final.findDecl? d with
  | none => []
  | some d => (d.body.callees.filter fun c =>
      !(c.startsWith "lean_native_rt_" && (Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) &&
      !native.contains c && !final.externSigs.any (·.1 == c)).eraseDups

/-- `final` is the module after the passes. `unreached` never got to a pass; the other fallbacks of the receipt were
optimized first. -/
def render (source : String) (final : IR.LNIR0.Module) (stages : List Stage) (unreached : List (String × String))
    (backend : List BackendDeclSummary) : Json :=
  let native := backend.filterMap fun d => if d.fallbackReason?.isNone then some d.name else none
  let later := backend.filterMap fun d => do
    let why ← d.fallbackReason?
    if unreached.any (·.1 == d.name) then none
    else some ((fallbackJson d.name why).setObjVal! "unresolved" (toJson (unresolved final native d.name)))
  .mkObj [("schema", .str "lean-native-opt-facts/1"), ("source", .str source),
    ("stages", .arr (stages.zipIdx.map fun (s, i) => stageJson i s).toArray),
    ("never_reached_a_pass", .arr (unreached.map fun (n, why) => fallbackJson n why).toArray),
    ("fell_back_after_the_passes", .arr later.toArray)]

/-- The file of the records. They are held in `text` until the build is over: a build that fails leaves no new file. -/
structure Sink where
  file : String
  text : IO.Ref String

/-- `path` without links and `..`, also if its last parts do not exist yet. -/
def resolve (path : String) : IO System.FilePath := do
  ((← IO.currentDir) / path).components.foldlM (init := "/") fun done part => do
    if part.isEmpty || part == "." then return done
    if part == ".." then return done.parent.getD done
    let next := done / part
    if ← next.pathExists then IO.FS.realPath next else return next

/-- The sink the flag asks for. `others` are the input and the other outputs, `""` for one that is not there. The file must
be none of them, no directory and no Lean source or `.olean`, which may be an import. -/
def Sink.ofArgs (args : List String) (others : List String) : IO (Option Sink) := do
  let file ← IO.ofExcept (outputOf args)
  if file.isEmpty then return none
  let refuse (why : String) : IO Unit := throw <| IO.userError s!"[lean-native] {flag}: {file} {why}"
  if file.endsWith ".lean" || file.endsWith ".olean" then refuse "is a Lean file"
  let path ← resolve file
  if ← path.isDir then refuse "is a directory"
  for other in others do
    if !other.isEmpty && (← resolve other) == path then refuse "is also the input or another output"
  return some { file, text := ← IO.mkRef "" }

/-- Writes the file, after all other outputs. An error of the file system is an error of the build. -/
def publish (sink? : Option Sink) : IO Unit := do
  let some sink := sink? | return
  try ArtifactCache.writeFileAtomic sink.file (← sink.text.get)
  catch e => throw <| IO.userError s!"[lean-native] {flag}: cannot write {sink.file}: {e}"

end LeanNative.Driver.OptFacts
