/-! # Names of functions for the rare case (`LeanNative.IR.ColdName`)

A pass that moves code for the rare case into a function of its own gives it the name of the old function with
`coldMark` at the end. `LLVMAst.PP.ppFn` prints LLVM's `cold` for such a name, and the parser asks for it, so the syntax
tree needs no field for it. The attribute has no meaning for a run. It is a hint against putting the function back into its
only caller, and no promise. A symbol made from a Lean name has no `.`, so it never ends like this. -/

namespace LeanNative.IR

def coldMark : String := "._slow"

def isCold (name : String) : Bool := coldMark.toList.isSuffixOf name.toList

def coldName (name : String) : String := name ++ coldMark

theorem isCold_coldName (name : String) : isCold (coldName name) = true := by
  simp [isCold, coldName, List.isSuffixOf_iff_suffix]

theorem coldName_inj {a b : String} (h : coldName a = coldName b) : a = b := by
  have := congrArg String.toList h
  exact String.toList_injective (by simpa [coldName] using this)

end LeanNative.IR
