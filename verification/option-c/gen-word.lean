import OptionC.Word
open Entry
run_cmd do
  let some b := cpuWordBytes | throwError "no"
  let k := b.foldr (fun x k => k <<< 8 ||| x.toNat) 0
  let some c := compile filterPlan | throwError "no"
  let main := s!"{c.bytes.length} 0x{String.ofList (Nat.toDigits 16 (c.bytes.foldr (fun x k => k <<< 8 ||| x.toNat) 0))}"
  let lits := s!"{b.length} 0x{String.ofList (Nat.toDigits 16 k)}"
  IO.FS.writeFile "OptionC/WordBytes.lean" s!"import OptionC.Word
import OptionC.User

/-! The bytes that make the feature word, and the theorem about them (written by `gen-word.lean`). -/

theorem word_bytes : OptionC.MakesWord {lits} := OptionC.makesWord (by decide +kernel)

/-- Both statements in one theorem, only to measure the two together. -/
theorem both : @OptionC.Computes {main} f ∧ @OptionC.MakesWord {lits} := And.intro f_bytes word_bytes
"
