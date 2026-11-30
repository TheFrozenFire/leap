import Ffi
import FfiDep

-- Elaboration calls the native code of a module of another library that Lake precompiles, linked with that
-- library's `moreLinkObjs` (the library's shared library, which an importer outside it loads).
#eval Ffi.add 2 3

#eval Ffi.digits 12345

-- C code calling back into the library's `@[export]` declarations.
#eval Ffi.twice 4

-- `Ffi.Generated` is the `gen` target's output, which the library `needs`.
#eval Ffi.generated

-- The dependency's library, whose `needs` is its own `gen`.
#eval FfiDep.value
