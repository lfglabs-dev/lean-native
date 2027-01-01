/-- The function of the program. -/
def keep (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0

/-- Another function of the program. -/
def other (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0 && true
