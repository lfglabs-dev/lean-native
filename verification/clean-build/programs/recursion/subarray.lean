def str (s : List Char) (acc : String) : String := match s with | [] => acc | c :: cs => str cs (acc.push c.toUpper)
def main : IO Unit := IO.println (repr (str "abc".toList ""))
