module

public section

theorem checkpointFixtureDup : 2 + 2 = 4 := rfl

/-! Two lanes build this module and `CompPoly.Data.Classes.LawfulBEq` at once: with `LEAP_TEST_LANE_BARRIER` set, each
marks its start in that directory and waits for the other's, so that one lane cannot build both. -/
#eval show IO Unit from do
  if let some dir ← IO.getEnv "LEAP_TEST_LANE_BARRIER" then
    IO.FS.writeFile (System.FilePath.mk dir / "a") ""
    repeat
      if (← (System.FilePath.mk dir / "b").pathExists) then break
      IO.sleep 50
