import Proof.Nbe.CheckedUniverseSupport

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Syntax evidence available when a fresh declaration becomes visible. Its type
uses only its formal universe parameters; it has no executable definition or rule. -/
structure ProvisionalDeclarationSyntax (W : World) (declaration : DeclInfo) : Prop where
  type : ∃ expression, ExprReads W.terms W.environment noLocals declaration.ty expression ∧
    Terms.UniverseSupported declaration.params expression
  nonDefinition : ∀ value hints, declaration.kind ≠ .Definition value hints
  emptyRules : ∀ np ni nm minors rules k parent,
    declaration.kind = .Recursor np ni nm minors rules k parent → rules.val = []

/-- A new rule-free recursor needs only its earlier type-syntax certificate. -/
theorem ProvisionalDeclarationSyntax.recursor {W declaration np ni nm minors rules k parent expression}
    (kind : declaration.kind = .Recursor np ni nm minors rules k parent)
    (empty : rules.val = [])
    (reading : ExprReads W.terms W.environment noLocals declaration.ty expression)
    (supported : Terms.UniverseSupported declaration.params expression) :
    ProvisionalDeclarationSyntax W declaration := by
  refine ⟨⟨expression, reading, supported⟩, ?_, ?_⟩
  · intro value hints impossible
    rw [kind] at impossible
    cases impossible
  · intro np' ni' nm' minors' rules' k' parent' actual
    rw [kind] at actual
    cases actual
    exact empty

/-- Provisional worlds retain the original declarations' source certificates and
admit fresh declarations only with earlier syntax evidence and no executable
bodies. Existing recursors retain their checked rules; only new rules are empty.
No later constructor-type or computation-rule check is used. -/
theorem provisional_declarationUniverseSupport {source target}
    (checked : CheckedDeclarations source)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (nodes : target.SyntaxStored)
    (levelRead : ∀ handle level,
      LevelReads target.environment.name_keys target.terms.u.levels handle level →
      target.level handle = some (fun assignment => level.eval assignment))
    (coverage : ∀ handle declaration, target.decl handle = some declaration →
      source.decl handle = some declaration ∨ ProvisionalDeclarationSyntax target declaration) :
    DeclarationUniverseSupport target where
  types handle declaration found := by
    rcases coverage handle declaration found with retained | fresh
    · obtain ⟨certificate⟩ := checked.types handle declaration retained
      exact (certificate.mono growth).universeSupport_of_levels levelRead nodes
    · obtain ⟨expression, reading, supported⟩ := fresh.type
      exact reading.universeSupport_of_syntax levelRead nodes supported
  definitions handle declaration value hints found kind _ := by
    rcases coverage handle declaration found with retained | fresh
    · obtain ⟨certificate⟩ := checked.definitions handle declaration value hints retained kind
      exact (certificate.toCheckedBody.mono growth).universeSupport_of_levels levelRead nodes
    · exact (fresh.nonDefinition value hints kind).elim
  rules handle declaration np ni nm minors rules k parent rule found kind member := by
    rcases coverage handle declaration found with retained | fresh
    · obtain ⟨certificate⟩ := checked.rules handle declaration np ni nm minors rules k parent rule retained kind member
      exact (certificate.body.mono growth).universeSupport_of_levels levelRead nodes
    · rw [fresh.emptyRules np ni nm minors rules k parent kind] at member
      cases member

end Kernel.Proof.Inductive
