/-- `ffi_add` in `c/add.c`: one more than the sum, so that its result is the native code's, not a reduction's. -/
@[extern "ffi_add"]
opaque Ffi.add : UInt32 → UInt32 → UInt32
