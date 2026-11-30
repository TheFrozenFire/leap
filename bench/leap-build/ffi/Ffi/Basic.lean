module

public section

/-- `ffi_add` in `c/add.c`: one more than the sum, so that its result is the native code's, not a reduction's. -/
@[extern "ffi_add"]
opaque Ffi.add : UInt32 → UInt32 → UInt32

/-- `ffi_digits` in `c/digits.cpp`: C++, linked with libc++. -/
@[extern "ffi_digits"]
opaque Ffi.digits : UInt32 → UInt32

/-- Called back by `ffi_twice` in `c/add.c`, as lean-cvc5's C++ makes its results with its `@[export]` constructors:
private, as lean-cvc5's are, with an unboxed scalar parameter. -/
@[export ffi_succ_u16]
private def Ffi.succU16 (x : UInt16) : Except String UInt16 := .ok (x + 1)

/-- Called back by `ffi_twice`: a type parameter, which the C caller passes as `lean_box(0)`. -/
@[export ffi_pair]
def Ffi.pair {α : Type} (a b : α) : α × α := (a, b)

/-- `ffi_twice` in `c/add.c`: `Ffi.succU16` of `x`, then of ten times its value, paired with `Ffi.pair`. -/
@[extern "ffi_twice"]
opaque Ffi.twice : UInt16 → Except String UInt16 × Except String UInt16
