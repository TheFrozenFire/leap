import Lake
open Lake DSL System

package ffi

require «ffi-dep» from ".." / "ffi-dep"

/-- A generated source, as lean-cvc5's `cvc5Enums` makes its enumerations: `lean --run Gen.lean` writes it. -/
target gen pkg : Unit := do
  let out := pkg.dir / "Ffi" / "Generated.lean"
  proc { cmd := "lean", args := #["--run", (pkg.dir / "Gen.lean").toString, out.toString] }
  return pure ()

input_file add.c where
  path := "c" / "add.c"
  text := true

target add.o pkg : FilePath := do
  let src ← add.c.fetch
  buildO (pkg.buildDir / "c" / "add.o") src #["-I", (← getLeanIncludeDir).toString, "-fPIC"] (compiler := "cc")

input_file digits.cpp where
  path := "c" / "digits.cpp"
  text := true

target digits.o pkg : FilePath := do
  let src ← digits.cpp.fetch
  buildO (pkg.buildDir / "c" / "digits.o") src
    #["-std=c++17", "-stdlib=libc++", "-I", (← getLeanIncludeDir).toString, "-fPIC"] (compiler := "clang")

@[default_target]
lean_lib Ffi where
  precompileModules := true
  needs := #[gen]
  moreLinkObjs := #[add.o, digits.o]

@[default_target]
lean_lib FfiUse
