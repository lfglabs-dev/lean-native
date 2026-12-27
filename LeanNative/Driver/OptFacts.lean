import Lean.Data.Json
import LeanNative.Transform.Decision.Pipeline
import LeanNative.Driver.BackendMode

/-!
# `build-exe --opt-facts FILE` (`LeanNative.Driver.OptFacts`)

Writes the decision records of the default passes as JSON, and which declarations fell back to stock. The file is new:
a name that exists is refused, also when it holds earlier records. It is created last, so a build that fails before
that leaves none.
-/

namespace LeanNative.Driver.OptFacts
open Lean (Json toJson)
open LeanNative.Transform.Decision

def flag := "--opt-facts"

/-- The file named by the flag, `""` without the flag. A flag without a file is an error. -/
def outputOf (args : List String) (flag : String := flag) : Except String String :=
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

/-- How a site ended. -/
def outcome (r : Record) : String := if r.why?.isNone then "applied" else "not-applied"

/-- The instruction where the pass stopped. A join and a jump name a join point, the others a variable. -/
def placeJson (p : Place) : Json :=
  let key := if p.instruction == "join" || p.instruction == "jump" then "join" else "var"
  .mkObj <| ("instruction", .str p.instruction) ::
    ((p.target?.map fun n => (key, toJson n)).toList ++ (p.callee?.map fun f => ("callee", .str f)).toList)

def recordJson (r : Record) : Json :=
  .mkObj <| [("decl", .str r.decl), ("kind", .str r.kind.code), ("site", toJson r.site), ("outcome", .str (outcome r))] ++
    match r.why? with
    | none => []
    | some (code, at?) => ("reason", .str code) :: (at?.map fun p => ("at", placeJson p)).toList

/-- The two outcomes add up to the sites considered: no site is lost and none counts twice. -/
theorem considered_eq (rs : List Record) :
    rs.length = rs.countP (·.why?.isNone) + rs.countP (·.why?.isSome) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : r.why? <;> simp [h, ih] <;> omega

/-- One stage. `reasons` lists all there are, also those without a site. -/
def stageJson (i : Nat) (s : Stage) : Json :=
  .mkObj [("stage", toJson i), ("pass", .str s.pass), ("considered", toJson s.sites.length),
    ("applied", toJson (s.sites.countP (·.why?.isNone))), ("not_applied", toJson (s.sites.countP (·.why?.isSome))),
    ("reasons", .arr <| s.reasons.toArray.map fun code =>
      .mkObj [("reason", .str code), ("sites", toJson (s.sites.countP fun r => r.why?.any (·.1 == code)))]),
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
  .mkObj [("source", .str source),
    ("stages", .arr (stages.zipIdx.map fun (s, i) => stageJson i s).toArray),
    ("once_more", .arr ((onceMore final).map fun (pass, decls) =>
      .mkObj [("pass", .str pass), ("declarations", toJson decls)]).toArray),
    ("never_reached_a_pass", .arr (unreached.map fun (n, why) => fallbackJson n why).toArray),
    ("fell_back_after_the_passes", .arr later.toArray)]

/-- The text of the file. -/
def text (json : Json) : String := (json.setObjVal! "schema" "lean-native-opt-facts/4").compress ++ "\n"

/-- The file of the records. They are held in `text` until the build is over: a build that fails leaves no new file. -/
structure Sink where
  file : String
  text : IO.Ref String
  flag : String := OptFacts.flag

/-- Refuses a name that is taken: by a file, a directory or a link, also one that leads nowhere. This is the early check,
before the build starts; `publish` alone decides. -/
def refuseTaken (file : System.FilePath) (flag : String := flag) : IO Unit := do
  let taken ← try let _ ← file.symlinkMetadata; pure true
    catch
      | .noFileOrDirectory .. => pure false
      | e => throw e
  if taken then throw <| IO.userError s!"[lean-native] {flag}: {file} exists; it stays as it is"

/-- Follows `names` from `dir`, which has no link. `realPath` answers for all that exists. Only a link that leads to nothing,
or in a circle, is read here (`readlink`; the library has no call for it), and `links` bounds how many: the system's limit is
40 too. A name that is not there yet is kept as it is written. -/
def follow (links : Nat) (dir : System.FilePath) (names : List String) : IO System.FilePath := do
  match names with
  | [] => return dir
  | name :: rest =>
    if name.isEmpty || name == "." then follow links dir rest
    else if name == ".." then follow links (dir.parent.getD dir) rest
    else
      let here := dir / name
      let some there ← (try some <$> IO.FS.realPath here catch _ => pure none) | do
        let link ← try pure ((← here.symlinkMetadata).type matches .symlink) catch _ => pure false
        unless link do return ← follow links here rest
        match links with
        | 0 => throw <| IO.userError s!"[lean-native] too many links: {here}"
        | links + 1 =>
          let target : System.FilePath := ((← IO.Process.run { cmd := "readlink", args := #[here.toString] }).dropEnd 1).toString
          follow links (if target.isAbsolute then "/" else dir) (target.components ++ rest)
      follow links there rest
termination_by (links, names.length)

/-- Where a write to `file` ends up: links are followed, also the last name and one to a file that is not there yet, and `.`,
`..` and `//` go away. A circle of links is an error. -/
def place (file : System.FilePath) : IO System.FilePath := do
  follow 40 (← IO.FS.realPath (if file.isAbsolute then "/" else ".")) file.normalize.components

/-- Two places are one file: the same path, or two names (hard links) of a file that is there. -/
def sameFile (a b : System.FilePath) : IO Bool := do
  if a == b then return true
  let linked (file : System.FilePath) : IO Bool := do
    try let m ← file.metadata; pure (m.type matches .file && m.numLinks > 1) catch _ => pure false
  unless (← linked a) && (← linked b) do return false
  return (← IO.Process.output { cmd := "test", args := #[a.toString, "-ef", b.toString] }).exitCode == 0

/-- Refuses two outputs of one command that are the same file, however their paths are written. `outputs` has the option
and the file; one without a file is skipped. -/
def refuseShared (outputs : List (String × String)) : IO Unit := do
  let mut seen : List (System.FilePath × String) := []
  for (option, file) in outputs do
    unless file.isEmpty do
      let at_ ← place file
      if let some (_, other) ← seen.findM? (sameFile ·.1 at_) then
        throw <| IO.userError s!"[lean-native] {other} and {option} name the same file: {file}"
      seen := (at_, option) :: seen

/-- With `early` a name that is taken is refused at once. -/
def Sink.ofArgs (args : List String) (flag : String := OptFacts.flag) (early : Bool := true) : IO (Option Sink) := do
  let file ← IO.ofExcept (outputOf args flag)
  if file.isEmpty then return none
  if early then refuseTaken file flag
  return some { file, text := ← IO.mkRef "", flag }

/-- Creates `file` with all of `text`, or fails and leaves no file of that name. The text goes to a new file beside it, which
gets the name only when it holds the text: a write error can come as late as the close, where Lean drops it, so the file is
read again after that. The system refuses a name that is taken by now (`renameIfNew`), so no output of this build and no
file of another program is replaced. A process that is killed can leave the file beside, never the name. -/
def create (file : System.FilePath) (text : String) : IO Unit := do
  let beside := (file.parent.getD ".") / s!".opt-facts-{← IO.Process.getPID}-{← IO.monoNanosNow}.tmp"
  IO.FS.withFile beside .writeNew fun _ => pure ()
  try
    IO.FS.withFile beside .write fun handle => do handle.putStr text; handle.flush
    unless (← IO.FS.readBinFile beside) == text.toUTF8 do throw <| IO.userError "the file does not hold what was written"
    IO.FS.renameIfNew beside file
  catch e =>
    try IO.FS.removeFile beside catch _ => pure ()
    throw e

/-- Creates the file, after all other outputs. An error is an error of the build. -/
def publish (sink? : Option Sink) : IO Unit := do
  let some sink := sink? | return
  try create sink.file (← sink.text.get)
  catch e => throw <| IO.userError s!"[lean-native] {sink.flag}: cannot create {sink.file}: {e}"

end LeanNative.Driver.OptFacts
