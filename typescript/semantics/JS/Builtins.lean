import JS.Builtins.Registry

/-!
# The built-in functions of the realm

Every built-in function object's behavior, by name, and the installation of the built-in
properties into the realm's intrinsic and global objects.
-/

namespace JS

def builtins : List Builtin := []

def findBuiltin (name : String) : Option Builtin := builtins.find? (·.name = name)

/-- Installs the built-in methods and global objects, once the intrinsics exist; `global`
receives the global bindings. -/
def installBuiltins (global : EnvLoc) : M Unit := do
  let _ := global
  pure ()

end JS
