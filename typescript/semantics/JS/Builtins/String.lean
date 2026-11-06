import JS.Builtins.Registry

namespace JS.Builtins.String

def builtins : List Builtin := []

/-- Installs these built-ins into the realm; `global` receives global bindings. -/
def install (global : EnvLoc) : M Unit := do
  let _ := global
  pure ()

end JS.Builtins.String
