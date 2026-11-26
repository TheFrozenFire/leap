module
public meta import Lean.Elab.Command
public section

open Lean

/-! A `macro_rules` macro's declaration range starts at the `macro_rules` keyword, without the command's doc comment
and attributes, with or without `(kind := k)`, and for a single identifier alternative. -/

syntax (name := rangeKind) "rangeKind!" term : term
syntax (name := rangeNoKind) "rangeNoKind!" term : term
syntax (name := rangeIdent) "rangeIdent!" term : term

/-- A documented explicit-kind macro. -/
macro_rules (kind := rangeKind)
  | `(rangeKind! $x) => `($x)

/-- A documented macro without a kind. -/
macro_rules
  | `(rangeNoKind! $x) => `($x)

/-- A documented single identifier alternative. -/
macro_rules (kind := rangeIdent) | x => pure x

example : rangeKind! 1 = rangeNoKind! 1 := rfl
