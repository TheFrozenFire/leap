import Lean

/-! The state of `verify_ts`'s contract obligations within a Lean file, and the simp set of its automation. -/

/-- The simp set of `ts_auto`: Number, Array, List and string lemmas over the shallow models' vocabulary, and each verified module's size theorems. -/
register_simp_attr ts_simp

namespace JS.Contract
open Lean Elab

/-- An obligation of a contract, or a generated theorem built from obligations, waiting for its dependencies. -/
structure Obligation where
  name : Name
  /-- The statement, closed over its `arity` leading binders. -/
  type : Expr
  arity : Nat
  /-- The TypeScript module, its position of the contract, and what the obligation states. -/
  file : String
  pos : String
  what : String
  deps : Array Name
  /-- The automatic proof, a tactic sequence run after introducing the binders. -/
  proof : TSyntax ``Lean.Parser.Tactic.tacticSeq
  /-- A generated theorem rather than a user obligation: a failed proof is an error, not a residual. -/
  generated : Bool
  scope : Command.Scope
  ref : Syntax
  /-- The automatic proof failed and the obligation waits for a user proof. -/
  residual : Bool := false
  deriving Inhabited

initialize obligations : EnvExtension (Array Obligation) ← registerEnvExtension (pure #[]) (asyncMode := .local)

/-- The `verify_ts` command whose generated commands are elaborating, for messages in the Lean file. -/
initialize verifyRef : EnvExtension Syntax ← registerEnvExtension (pure .missing) (asyncMode := .local)

end JS.Contract
