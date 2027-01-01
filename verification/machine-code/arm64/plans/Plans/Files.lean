import Plans.EmitUser
import Plans.GatherUser
import Plans.Name
import Entry.FilterProof
import Entry.Receipt
import Image.Object
import Lean.Data.Json

/-!
# The files for a linker, and the check of what it made

A name says which code is meant: `filter_mod3` is the entry of `../entry`, without additions, for a flat array; any other name is read by
`Spec.read` and means the plan of `planOf`, if there is one, with the additions for Lean objects in front. `object` makes an object file with these codes.
`checked` looks at the linked file. It does not look at the object file: it makes the bytes again from the name.

`answer_emit_correct`, `answer_total_correct` and `answer_joined_correct` start from an answer: it stands for the premises of
`emit_correct` and `mixed_correct` about the plan, its bytes and the linked file. What the loader, the caller and the processor have to do
is still assumed, and so is the equation between the user's function and the terms.
-/

namespace Entry

open Arm64 ArmLower
open Lean (Json toJson)

/-- What a caller of the plan for `s` has: two array objects, or one. -/
def Spec.moves : Spec → Moves
  | .emit .. => objectMoves
  | .total .. | .joined .. => wordMoves

namespace Files

/-- The plan with this name, and the additions in front of its entry. -/
def planFor (name : String) : Option (Moves × Plan) :=
  if name = filterPlan.name then some ([], filterPlan) else (Spec.read name).bind fun s => (planOf s).map (s.moves, ·)

/-- The bytes for a name, with the registers that the search has found. -/
structure Code where
  name : String
  moves : Moves
  plan : Plan
  base : Found
  sve : Found
  bytes : ByteArray

def codeFor (name : String) : Except String Code := do
  let some (moves, plan) := planFor name | throw s!"{name}: no plan"
  let some b := compileMoved moves plan | throw s!"{name}: does not compile"
  return { name, moves, plan, base := b.base, sve := b.sve, bytes := ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩ }

/-- The checker of the entry. -/
def Code.accept (c : Code) : List (BitVec 8) → Bool := checkMoved c.moves (check c.plan c.base c.sve)

/-- An object file for AArch64 with the codes for these names. -/
def object (names : List String) : Except String ByteArray := do
  if names.isEmpty then throw "no name"
  let codes ← names.mapM codeFor
  return Image.object .aarch64 (codes.map fun c => { name := c.name, bytes := c.bytes })

structure Answer where
  code : Code
  /-- In the linked file, without the load base. -/
  address : Nat
  calls : List Nat
  always : List String
  ifSet : List String

/-- The code for `name` in the linked file `file`; `callers` are the objects that call it, `allowed` the
functions that may. An error is the reason of the refusal. -/
def answer (file : ByteArray) (allowed callers : List ByteArray) (name : String) : Except String Answer :=
  match codeFor name with
  | .error e => .error e
  | .ok c =>
    let r := receipt name c.accept file c.bytes allowed callers
    match r.entry, r.image with
    | false, _ => .error s!"{name}: the checker of the entry refuses the bytes"
    | true, .error e => .error s!"{name}: {e}"
    | true, .ok (address, calls) => .ok { code := c, address, calls, always := r.always, ifSet := r.ifSet }

/-- All of them, or the first refusal. -/
def checked (file : ByteArray) (allowed callers : List ByteArray) (names : List String) : Except String (List Answer) :=
  if names.isEmpty then .error "no name" else names.mapM (answer file allowed callers)

def Answer.json (a : Answer) : Json :=
  Json.mkObj [("name", toJson a.code.name), ("sha256", toJson (Sha256.hex a.code.bytes)), ("size", toJson a.code.bytes.size),
    ("address", toJson a.address), ("calls", toJson a.calls), ("needs", toJson a.always), ("faster_with", toJson a.ifSet)]

/-! ## What an answer says -/

variable {file : ByteArray} {allowed callers : List ByteArray} {name : String} {a : Answer}

theorem codeFor_plan {c : Code} (h : codeFor name = .ok c) : planFor name = some (c.moves, c.plan) := by
  unfold codeFor at h
  cases hp : planFor name with
  | none => rw [hp] at h; cases h
  | some q =>
    rw [hp] at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h

/-- **An answer means that both checkers have accepted**: the one of the entry the bytes made for the plan of the name, and `Image.check` the
linked file with these bytes under this name; and that the file is for AArch64. -/
theorem answer_checked (h : answer file allowed callers name = .ok a) :
    planFor name = some (a.code.moves, a.code.plan) ∧
    checkMoved a.code.moves (check a.code.plan a.code.base a.code.sve) (Installed.bits a.code.bytes) = true ∧
    ∃ rep, Image.check file name.toUTF8 a.code.bytes allowed callers = .ok rep ∧ rep.view.machine = .aarch64 ∧
      a.address = rep.addr ∧ a.calls = rep.sites := by
  unfold answer at h
  split at h
  · cases h
  rename_i c hc
  dsimp only at h
  split at h
  · cases h
  · cases h
  rename_i address calls he hi
  cases h
  obtain ⟨h1, rep, h2, h3, h4⟩ := receipt_checked (name := name) (accept := c.accept) (file := file) (code := c.bytes) (allowed := allowed) (callers := callers)
    (by rw [Receipt.accepted, he, hi]; rfl)
  rw [hi] at h4
  cases h4
  exact ⟨codeFor_plan hc, h1, rep, h2, h3, rfl, rfl⟩

/-- `checked` has an answer for each name. -/
theorem checked_answers {names : List String} {as : List Answer} (h : checked file allowed callers names = .ok as) :
    names ≠ [] ∧ ∀ n ∈ names, ∃ a ∈ as, answer file allowed callers n = .ok a := by
  unfold checked at h
  split at h
  · cases h
  rename_i hn
  refine ⟨fun e => hn (by rw [e]; rfl), ?_⟩
  clear hn
  induction names generalizing as with
  | nil => intro n hn; cases hn
  | cons m names ih =>
    rw [List.mapM_cons] at h
    cases h1 : answer file allowed callers m with
    | error e => rw [h1] at h; cases h
    | ok a =>
      cases h2 : names.mapM (answer file allowed callers) with
      | error e => rw [h1, h2] at h; cases h
      | ok bs =>
        rw [h1, h2] at h
        cases h
        intro n hn
        rcases List.mem_cons.1 hn with rfl | hn
        · exact ⟨a, List.mem_cons_self, h1⟩
        · obtain ⟨b, hb, e⟩ := ih h2 n hn
          exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

theorem read_text {s : Spec} (h : Spec.read name = some s) : s.text = name := by
  have last {o : Option Spec} (h : (o.bind fun s => if s.text = name then some s else none) = some s) : s.text = name := by
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h, e⟩ := Option.ite_none_right_eq_some.1 h
    cases e
    exact h
  simp only [Spec.read, Option.bind_eq_bind] at h
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> exact last h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact last h
    · exact last h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      exact last h
    · exact last h
  · exact last h

/-- No term has the name of the entry of `../entry`. -/
theorem text_filter (s : Spec) : s.text ≠ filterPlan.name := by
  intro h
  replace h := congrArg (fun s : String => s.toList.head?) h
  cases s <;> simp [Spec.text, emitName, filterPlan, toString, String.toList_append] at h

theorem planFor_spec {s : Spec} {ms : Moves} {p : Plan} (hs : Spec.read name = some s) (h : planFor name = some (ms, p)) :
    ms = s.moves ∧ planOf s = some p := by
  unfold planFor at h
  split at h
  · rename_i e
    exact absurd ((read_text hs).trans e) (text_filter s)
  · rw [hs, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, e⟩ := h
    cases e
    exact ⟨rfl, hq⟩

/-! ## From an answer to the user's function

`hk` only gives the report of `Image.check` a name: by `answer_checked` there is one. -/

/-- **From an answer for `emit_...` to a filter or a map of a program** that equals `emit c g`: `emit_correct`, where the answer stands for the
premises about the plan, the bytes and the processor of the file. `site` is one of the calls in the answer. The result is an `ObjectAnswer`: the
array below 2^57 elements, status 0 and no array from there on. -/
theorem answer_emit_correct {prog : Array UInt32 → Array UInt32} {c : Term 32 .cond} {g : Term 32 .word}
    (e : ∀ xs, prog xs = emit c g xs) (hn : Spec.read name = some (.emit c g)) (h : answer file allowed callers name = .ok a)
    {rep : Image.Report} (hk : Image.check file name.toUTF8 a.code.bytes allowed callers = .ok rep) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (cpuProg : CpuProgram) {site : Nat} (hsite : site ∈ a.calls) {cpu : Cpu} {xs : Array UInt32}
    {s : Feas.St} (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : ObjectCall cpu xs s) :
    ∃ call : Bool, Reaches cpu cpuProg (ObjectAnswer xs (prog xs) s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  obtain ⟨hp, hc, rep', hk', hv, -, hs'⟩ := answer_checked h
  cases hk.symm.trans hk'
  obtain ⟨hms, hp⟩ := planFor_spec hn hp
  obtain ⟨cs, hp⟩ := planOf_emit hp
  rw [hms] at hc
  exact emit_correct e hp hc hk hv hl cpuProg (hs' ▸ hsite) hpc hm hs

/-- **The same for `total_...`**, a sum. The result is a `WordAnswer`: the value is in the low `w` bits of x0. -/
theorem answer_total_correct {α β : Type} {n w : Nat} [Word α n] [Word β w] {prog : Array α → β} {g : Term w .word} {i : Nat}
    (e : ∀ xs, prog xs = mixed .add g i xs) (hn : Spec.read name = some (.total n g i)) (h : answer file allowed callers name = .ok a)
    {rep : Image.Report} (hk : Image.check file name.toUTF8 a.code.bytes allowed callers = .ok rep) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (cpuProg : CpuProgram) {site : Nat} (hsite : site ∈ a.calls) {cpu : Cpu} {xs : Array α}
    {s : Feas.St} (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : WordCall cpu xs s) :
    ∃ call : Bool, Reaches cpu cpuProg (WordAnswer (prog xs) s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  obtain ⟨hp, hc, rep', hk', hv, -, hs'⟩ := answer_checked h
  cases hk.symm.trans hk'
  obtain ⟨hms, hp⟩ := planFor_spec hn hp
  obtain ⟨cs, hp⟩ := planOf_total hp
  rw [hms] at hc
  exact mixed_correct e hp hc hk hv hl cpuProg (hs' ▸ hsite) hpc hm hs

/-- **The same for `join_...`**, a minimum, a maximum or a fold of bits. The result is a `WordAnswer`: the value is in the low `w` bits
of x0. -/
theorem answer_joined_correct {α β : Type} {n w : Nat} [Word α n] [Word β w] {prog : Array α → β} {op : Join} {g : Term w .word}
    {i : Nat}
    (e : ∀ xs, prog xs = mixed (.join op) g i xs) (hn : Spec.read name = some (.joined n op g i)) (h : answer file allowed callers name = .ok a)
    {rep : Image.Report} (hk : Image.check file name.toUTF8 a.code.bytes allowed callers = .ok rep) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (cpuProg : CpuProgram) {site : Nat} (hsite : site ∈ a.calls) {cpu : Cpu} {xs : Array α}
    {s : Feas.St} (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : WordCall cpu xs s) :
    ∃ call : Bool, Reaches cpu cpuProg (WordAnswer (prog xs) s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  obtain ⟨hp, hc, rep', hk', hv, -, hs'⟩ := answer_checked h
  cases hk.symm.trans hk'
  obtain ⟨hms, hp⟩ := planFor_spec hn hp
  obtain ⟨cs, hp⟩ := planOf_joined hp
  rw [hms] at hc
  exact mixed_correct e hp hc hk hv hl cpuProg (hs' ▸ hsite) hpc hm hs

/-- The bytes of an answer for `filter_mod3` fit the task of `filterPlan`. So `call_correct` and `multiplesOf3_correct` hold for the file. -/
theorem answer_filter (h : answer file allowed callers filterPlan.name = .ok a) : Fits filterPlan.task (Installed.bits a.code.bytes) := by
  obtain ⟨hp, hc, -⟩ := answer_checked h
  unfold planFor at hp
  rw [ite_eq_left rfl] at hp
  obtain ⟨hm, hp⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hm, ← hp] at hc
  simp only [checkMoved, Bool.and_eq_true] at hc
  exact check_fits (r := filterRule) hc.1.2

end Files
end Entry
