/-! Dynamically added `@[extern]` IR declarations link against imported `@[export]` symbols
(here `lean_mk_io_user_error` exported by `Init.System.IOError`). -/

@[extern "lean_mk_io_user_error"]
opaque linkedMkUserError (s : String) : IO.Error

/-- info: "hello from export" -/
#guard_msgs in
#eval toString (linkedMkUserError "hello from export")
