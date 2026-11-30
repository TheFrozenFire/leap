import Lake
open Lake DSL

package «ffi-dep»

/-- A target of the same name as the root package's `gen`, with another body: each package's targets are its own
lakefile's. -/
target gen pkg : Unit := do
  IO.FS.writeFile (pkg.dir / "gen.txt") "written by ffi-dep's gen\n"
  return pure ()

lean_lib FfiDep where
  needs := #[gen]
