def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw (IO.userError "no argument")
  return args.length.toUInt32
