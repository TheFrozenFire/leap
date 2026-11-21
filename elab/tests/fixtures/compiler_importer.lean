module
public import CompPoly.Bivariate.Bytes
public meta import Lean.Compiler.LCNF.PhaseExt
public meta import Lean.Elab.Command
public section

open Lean

set_option compiler.postponeCompile false in
def compilerFixtureImporter (x : Nat) : Nat := compilerFixtureProducer x

run_meta do
  let env ← getEnv
  let some owner := env.getModuleIdxFor? `compilerFixtureProducer
    | throwError "missing producer module"
  unless (PersistentEnvExtension.getModuleEntries Compiler.LCNF.impureSigExt env owner).any
      (fun sig => sig.name == `compilerFixtureProducer) do
    throwError "the producer module did not publish its compiler signature"

/-- info: 24 -/
#guard_msgs in
#eval compilerFixtureImporter 8
