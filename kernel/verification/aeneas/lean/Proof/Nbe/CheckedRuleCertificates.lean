import Proof.Nbe.CheckedDeclarations
import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- An installed rule's exact syntax and an independently supplied generic full check establish its identity certificate in the structurally matching source world. -/
theorem checked_rule_of_installed_template {W names engine handle declaration np ni nm minors rules k parent rule}
    (matching : StructuralWorldMatches W names engine) (nodes : W.SyntaxStored)
    (declared : W.decl handle = some declaration)
    (kind : declaration.kind = .Recursor np ni nm minors rules k parent)
    (member : rule ∈ rules.val)
    (template : FullCheckTemplate W declaration.params rule.rhs) :
    Nonempty (CheckedRule W handle declaration rule) := by
  obtain ⟨raw, found, info⟩ := matching.declLookup declared
  obtain ⟨image, read⟩ := matching.installedDecl found
  have rawKind : raw.kind = .Recursor np ni nm minors rules k parent := info.kind.symm.trans kind
  obtain ⟨expression, body⟩ : ∃ expression, ExprReads engine.t engine.env noLocals rule.rhs expression := by
    cases read with
    | decl signature reading =>
      rw [rawKind] at reading
      cases reading with
      | recursor readings =>
        obtain ⟨rhs, _, reading⟩ := forall₂_mem_left readings member
        cases reading with
        | rule ctorName body => exact ⟨_, body⟩
  rw [matching.storage, matching.environment] at body
  obtain ⟨frame, type, parameters, check⟩ := template
  exact ⟨⟨W, ⟨names, engine, matching⟩, nodes, declaration, rule, rule.rhs, frame, 0,
    declared, ⟨np, ni, nm, minors, rules, k, parent, kind, member⟩, rfl, rfl,
    parameters, SourceBody.refl body, ⟨frame, type, parameters, check⟩,
    ⟨frame, type, parameters, check⟩, .same rfl⟩⟩

end Kernel.Proof.Nbe
