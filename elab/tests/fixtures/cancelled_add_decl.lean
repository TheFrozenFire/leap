module
public meta import Lean.CoreM
public section

open Lean

#eval show CoreM _ from do
  let env ← getEnv
  let envPromise ← IO.Promise.new
  let tk ← IO.CancelToken.new
  let t := Task.spawn fun _ =>
    let env := envPromise.result!.get
    let decl := .axiomDecl {
      name := `cancelledDeclaration
      levelParams := []
      type := mkConst `Nat
      isUnsafe := false
    }
    env.addDeclCore 1000 0 decl tk
  tk.set
  envPromise.resolve env
  assert! t.get matches .error .interrupted
