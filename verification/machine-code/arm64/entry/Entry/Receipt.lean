import Entry.Call
import Entry.Rule
import Entry.Sha256

/-!
# What a driver can record about an entry

`receipt` is a pure function of a name, a checker of entries such as `check p f g`, and the bytes of the files. A receipt is a record, not a proof; but if
its answers are both yes and the checker is `check` of a rule, then the hypotheses of `call_correct` about the files are true: see `receipt_fits`.
`receipt_checked` holds for any checker and says only that it answered yes.
-/

namespace Entry

open Arm64 ArmLower

structure Receipt where
  name : String
  /-- SHA-256 of the code of the entry, in hexadecimal digits. -/
  sha256 : String
  /-- In bytes. -/
  size : Nat
  /-- CPU features that every call needs. -/
  always : List String
  /-- CPU features needed only if the feature word of the call has their bit. -/
  ifSet : List String
  /-- Does the checker of the entry accept the bytes? -/
  entry : Bool
  /-- The answer of `Image.check` on the final file: the address of the entry and of its calls, without the load base; or the
  reason of the refusal. -/
  image : Except String (Nat × List Nat)

/-- The address, if the file is accepted. -/
def Receipt.address (r : Receipt) : Option Nat := r.image.toOption.map (·.1)

def Receipt.accepted (r : Receipt) : Bool := r.entry && r.image.toBool

/-- The file must also be one for AArch64; if it is not, that is the reason, whatever else is wrong. -/
def imageAnswer (file name code : ByteArray) (allowed callers : List ByteArray) : Except String (Nat × List Nat) :=
  match Image.check file name code allowed callers with
  | .ok r => if r.view.machine = .aarch64 then .ok (r.addr, r.sites) else .error "the file is not for AArch64"
  | .error e => .error (if (Image.view file).toOption.any (·.machine ≠ .aarch64) then "the file is not for AArch64" else e)

/-- `file` is the linked program or library, `code` the bytes that `compile` made, `callers` the objects that call it,
`allowed` the functions that may. -/
def receipt (name : String) (accept : List (BitVec 8) → Bool) (file code : ByteArray) (allowed callers : List ByteArray) : Receipt where
  name := name
  sha256 := Sha256.hex code
  size := code.size
  always := ["asimd"]
  ifSet := if ((words (Installed.bits code)).getD []).any fun w => (decode w).any needsSve then ["sve"] else []
  entry := accept (Installed.bits code)
  image := imageAnswer file name.toUTF8 code allowed callers

/-- An accepted receipt: the given checker said yes, whatever it is worth, and `Image.check` accepts the file. -/
theorem receipt_checked {name : String} {accept : List (BitVec 8) → Bool} {file code : ByteArray} {allowed callers : List ByteArray}
    (h : (receipt name accept file code allowed callers).accepted = true) :
    accept (Installed.bits code) = true ∧ ∃ rep, Image.check file name.toUTF8 code allowed callers = .ok rep ∧
      rep.view.machine = .aarch64 ∧ (receipt name accept file code allowed callers).image = .ok (rep.addr, rep.sites) := by
  rw [Receipt.accepted, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 : (imageAnswer file name.toUTF8 code allowed callers).toBool = true := h.2
  show ∃ rep, _ ∧ _ ∧ imageAnswer file name.toUTF8 code allowed callers = _
  cases hk : Image.check file name.toUTF8 code allowed callers with
  | error e => rw [imageAnswer, hk] at h2; cases h2
  | ok rep =>
    refine ⟨rep, rfl, ?_⟩
    rw [imageAnswer, hk] at h2 ⊢
    by_cases hm : rep.view.machine = .aarch64
    · exact ⟨hm, by simp only [hm, ite_true]⟩
    · simp only [hm, ite_false] at h2; cases h2

/-- **An accepted receipt made with the checker of a rule gives the hypotheses of `call_correct` about the files.** -/
theorem receipt_fits {r : Rule} {f g : Found} {name : String} {file code : ByteArray} {allowed callers : List ByteArray}
    (h : (receipt name (check r.toPlan f g) file code allowed callers).accepted = true) :
    Fits r.toPlan.task (Installed.bits code) ∧ ∃ rep, Image.check file name.toUTF8 code allowed callers = .ok rep ∧
      rep.view.machine = .aarch64 ∧ (receipt name (check r.toPlan f g) file code allowed callers).image = .ok (rep.addr, rep.sites) :=
  (receipt_checked h).imp_left check_fits

end Entry
