def main (args : List String) : IO Unit := do
  let [out] := args | throw <| IO.userError "usage: Gen.lean OUT"
  IO.FS.writeFile out "def Ffi.generated : Nat := 7\n"
