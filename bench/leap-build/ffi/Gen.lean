def main (args : List String) : IO Unit := do
  let [out] := args | throw <| IO.userError "usage: Gen.lean OUT"
  IO.FS.writeFile out "-- Written by Gen.lean (the `gen` target).\ndef Ffi.generated : Nat := 7\n"
