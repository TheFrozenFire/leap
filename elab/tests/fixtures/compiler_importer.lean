module
import all CompPoly.Bivariate.Bytes
public meta import Lean.Elab.Command
public section

set_option compiler.postponeCompile false in
def compilerFixtureImporter (x : Nat) : Nat := compilerFixtureProducer x

/-- info: 24 -/
#guard_msgs in
#eval compilerFixtureImporter 8
