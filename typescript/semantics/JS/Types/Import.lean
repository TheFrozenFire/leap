import JS.Import
import JS.Types.Json

namespace JS.Types

open Lean Elab Command

deriving instance Lean.ToExpr for Lit
deriving instance Lean.ToExpr for FieldMode
deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for TypedModule

private def typedTranslatorPath : System.FilePath :=
  System.FilePath.mk frontend_path% / ".." / ".." / ".." / "parse" / "ts2ast.ts"

/-- Imports a TypeScript module with its type annotations as a closed definition named
`<stem>.typedModule`, whose `module` is what `import_js` gives. The source path is relative to
the Lean file containing the command. -/
elab "import_typed_js " path:str : command => withRef path do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let some stem := file.fileStem | throwError "not a file name: {file}"
  let out ← IO.Process.output
    { cmd := "node", args := #[typedTranslatorPath.toString, "--typed", file.toString] }
  if out.exitCode != 0 then throwError "{out.stderr.trimAsciiEnd}"
  let json ← ofExcept (Json.parse out.stdout)
  let tm ← ofExcept (TypedModule.ofJson json)
  let name := (← getCurrNamespace) ++ Name.mkSimple stem ++ `typedModule
  liftCoreM <| addAndCompile <| Declaration.defnDecl {
    name, levelParams := [], type := mkConst ``TypedModule, value := toExpr tm,
    hints := .abbrev, safety := .safe
  }

end JS.Types
