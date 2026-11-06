import JS.Json
import JS.ToExpr

namespace JS

open Lean Elab Command

elab "frontend_path%" : term => do
  let file ← IO.FS.realPath (System.FilePath.mk (← getFileName))
  return toExpr (file.parent.getD ".").toString

private def translatorPath : System.FilePath :=
  System.FilePath.mk frontend_path% / ".." / ".." / "parse" / "ts2ast.ts"

/-- Imports a JavaScript or TypeScript module as a closed syntax definition named
`<stem>.module`. The source path is relative to the Lean file containing the command. -/
elab "import_js " path:str : command => withRef path do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let some stem := file.fileStem | throwError "not a file name: {file}"
  let out ← IO.Process.output { cmd := "node", args := #[translatorPath.toString, file.toString] }
  if out.exitCode != 0 then throwError "{out.stderr.trimAsciiEnd}"
  let json ← ofExcept (Json.parse out.stdout)
  let ast ← ofExcept (Module.ofJson json)
  let name := (← getCurrNamespace) ++ Name.mkSimple stem ++ `module
  liftCoreM <| addAndCompile <| Declaration.defnDecl {
    name, levelParams := [], type := mkConst ``Module, value := toExpr ast,
    hints := .abbrev, safety := .safe
  }

end JS
