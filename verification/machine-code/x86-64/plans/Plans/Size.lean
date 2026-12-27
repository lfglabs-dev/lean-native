import Entry.Guard
import Rules.Kernel

/-! The limit of `Rules/Kernel.lean` for the plans of this CPU. -/

namespace Entry

/-- Whether the kernels of a plan are small enough. The fast one has a copy of the step for each block of a round. -/
def Plan.fits (p : Plan) : Bool := kernelFits p.base && p.fast.all fun k => kernelFits k.1

end Entry
