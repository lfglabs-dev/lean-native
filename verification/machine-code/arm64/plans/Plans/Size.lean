import Entry.Rule
import Rules.Kernel

/-! The limit of `Rules/Kernel.lean` for the plans of this CPU. -/

namespace Entry

/-- Whether the kernels of a plan are small enough. One has the term for one element and for two, and a new slot has it twice. -/
def Plan.fits (p : Plan) : Bool := kernelFits p.base && p.sve.all kernelFits

end Entry
