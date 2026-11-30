/-- `ffi_add` in `c/add.c`: one more than the sum, so that its result is the native code's, not a reduction's. -/
@[extern "ffi_add"]
opaque Ffi.add : UInt32 → UInt32 → UInt32

/-- `ffi_digits` in `c/digits.cpp`: C++, linked with libc++. -/
@[extern "ffi_digits"]
opaque Ffi.digits : UInt32 → UInt32
