import Entry.Call
import Entry.Sha256

/-!
# What a driver can record about an entry

`receipt` is a pure function of the plan, the hints, and the bytes of the files. A receipt is a record, not a proof; but if
its answers are both yes, then the hypotheses of `call_correct` about the files are true: see `receipt_checked`.
-/

namespace Entry

open X86 X86Lower

/-- The features of `table`, by name. -/
def featureName (f : Feature) : String := ["sse2", "cmov", "popcnt", "avx512f", "avx512dq", "avx512vl"].getD (table.idxOf f) "?"

structure Receipt where
  name : String
  /-- SHA-256 of the code of the entry, in hexadecimal digits. -/
  sha256 : String
  /-- In bytes. -/
  size : Nat
  /-- CPU features without whose bits the entry does not run. -/
  always : List String
  /-- CPU features that are used only if the feature word of the call has all their bits. -/
  ifSet : List String
  /-- Does the checker of the entry accept the bytes? -/
  entry : Bool
  /-- The answer of `Image.check` on the final file: the address of the entry and of its calls, without the load base; or the
  reason of the refusal. -/
  image : Except String (Nat × List Nat)

/-- The address, if the file is accepted. -/
def Receipt.address (r : Receipt) : Option Nat := r.image.toOption.map (·.1)

def Receipt.accepted (r : Receipt) : Bool := r.entry && r.image.toBool

/-- The file must also be one for x86-64. -/
def imageAnswer (file name code : ByteArray) (allowed callers : List ByteArray) : Except String (Nat × List Nat) :=
  match Image.check file name code allowed callers with
  | .ok r => if r.view.machine = .x86_64 then .ok (r.addr, r.sites) else .error "the file is not for x86-64"
  | .error e => .error e

/-- `file` is the linked program or library, `code` the bytes that `compile` made, `callers` the objects that call it,
`allowed` the functions that may. -/
def receipt (p : Plan) (f g : Found) (file code : ByteArray) (allowed callers : List ByteArray) : Receipt where
  name := p.name
  sha256 := Sha256.hex code
  size := code.size
  always := p.needs.map featureName
  ifSet := match p.fast with | some k => k.2.map featureName | none => []
  entry := check p f g (Installed.bits code)
  image := imageAnswer file p.name.toUTF8 code allowed callers

/-- An accepted receipt gives the hypotheses about the files. -/
theorem receipt_checked {p : Plan} {f g : Found} {file code : ByteArray} {allowed callers : List ByteArray} :
    (receipt p f g file code allowed callers).accepted = true →
    check p f g (Installed.bits code) = true ∧ ∃ rep, Image.check file p.name.toUTF8 code allowed callers = .ok rep ∧
      rep.view.machine = .x86_64 ∧ (receipt p f g file code allowed callers).image = .ok (rep.addr, rep.sites) := by
  intro h
  rw [Receipt.accepted, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 : (imageAnswer file p.name.toUTF8 code allowed callers).toBool = true := h.2
  show ∃ rep, _ ∧ _ ∧ imageAnswer file p.name.toUTF8 code allowed callers = _
  cases hk : Image.check file p.name.toUTF8 code allowed callers with
  | error e => rw [imageAnswer, hk] at h2; cases h2
  | ok rep =>
    refine ⟨rep, rfl, ?_⟩
    rw [imageAnswer, hk] at h2 ⊢
    by_cases hm : rep.view.machine = .x86_64
    · exact ⟨hm, by simp only [hm, ite_true]⟩
    · simp only [hm, ite_false] at h2; cases h2

end Entry
