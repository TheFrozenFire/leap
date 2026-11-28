import Lake
open Lake DSL

package root

require dep from ".." / "dep"

lean_lib Root

@[default_target]
lean_exe smoke where
  root := `Main
