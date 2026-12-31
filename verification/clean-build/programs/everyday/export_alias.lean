namespace A
def f := 3
end A
export A (f)
def main : IO Unit := IO.println f
