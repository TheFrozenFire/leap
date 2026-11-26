import Lean.Elab.Declaration

/-! A command elaborator of declarations that elaborates a `def` as written, as `suppress_compilation`'s does once it
has made it `noncomputable`. -/

open Lean Elab Command

def elabDefAsWritten : CommandElab := fun stx => do
  match stx with
  | `($[$_doc?:docComment]? $(_attrs?)? $(_vis?)? $[noncomputable]? $(_unsafe?)? $(_recKind?)?
      def $_id $_sig:optDeclSig $_val:declVal) => elabDeclaration stx
  | _ => throwUnsupportedSyntax
