import Ffi

-- Elaboration calls the native code of a module of another library that Lake precompiles, linked with that
-- library's `moreLinkObjs` (the library's shared library, which an importer outside it loads).
#eval Ffi.add 2 3

#eval Ffi.digits 12345

-- `Ffi.Generated` is the `gen` target's output, which the library `needs`.
#eval Ffi.generated
