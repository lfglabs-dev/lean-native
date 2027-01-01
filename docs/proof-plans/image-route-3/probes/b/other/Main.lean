/-- The same name in another program. -/
def keep (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 5 == 0

def other (xs : Array UInt32) : Array UInt32 := xs
