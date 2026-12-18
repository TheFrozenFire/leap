import Aeneas.ExportA

@[extern "leap_test_export_add_one"]
opaque linkedAddOne (n : Nat) : Nat

/-- info: 42 -/
#guard_msgs in
#eval linkedAddOne 41
