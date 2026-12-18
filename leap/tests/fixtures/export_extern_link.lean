/-! Dynamically added `@[extern]` IR declarations link against imported `@[export]` symbols
(here `lean_mk_io_user_error` exported by `Init.System.IOError`). -/

@[extern "lean_mk_io_user_error"]
def linkedMkUserError (s : String) : IO.Error :=
  IO.Error.userError s

/-- info: "hello from export" -/
#guard_msgs in
#eval toString (linkedMkUserError "hello from export")
