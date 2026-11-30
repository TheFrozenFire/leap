#include <lean/lean.h>
#include <string>

// C++ with libc++'s `std::string`, built as lean-cvc5 builds its `ffi.cpp` (`-stdlib=libc++`).
extern "C" LEAN_EXPORT uint32_t ffi_digits(uint32_t n) { return std::to_string(n).size(); }
