import JS.Verify
import JS.Shallow

namespace JS
open Lean Elab Command

private def shallowGeneratorPath : System.FilePath :=
  System.FilePath.mk frontend_path% / ".." / ".." / ".." / "parse" / "shallow.ts"

/-- Generates the shallow models of a TypeScript module and their kernel-checked links to the
reference semantics. The path is relative to the Lean file. -/
elab "verify_shallow " path:str : command => withRef path do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let out ← IO.Process.output { cmd := "node", args := #[shallowGeneratorPath.toString, file.toString] }
  if out.exitCode != 0 then throwError "{out.stderr.trimAsciiEnd}"
  let header := "import JS.Shallow.Verify\n\n"
  unless out.stdout.startsWith header do throwError "invalid generated Lean header"
  let commands := (out.stdout.drop header.length).toString
  let stx ← ofExcept (Parser.runParserCategory (← Lean.getEnv) `command commands file.toString)
  withReader (fun ctx => { ctx with fileName := file.toString, fileMap := commands.toFileMap }) do
    elabCommand stx

end JS
