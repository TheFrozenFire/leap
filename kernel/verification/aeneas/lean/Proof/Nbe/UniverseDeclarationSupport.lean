import Proof.Nbe.UniverseInstanceScope
import Proof.Nbe.UniverseSyntaxBT
import Proof.Nbe.DefinitionChecks
import Proof.Nbe.RecursorRuleTyping

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Installed syntax has no term-level locals, and each explicit universe leaf depends only on its declaration's formal parameters. The support is a syntax certificate, independent of rerunning inference after instantiation. -/
def UniverseTemplateSupport (W : World) (parameters : List ConLeche.Name) (term : U32) : Prop :=
  TermScoped W 0 term ∧ ∀ level, UniverseLeaf W term level →
    ∀ left right : Assign, (∀ parameter ∈ parameters, left parameter = right parameter) →
      level left = level right

/-- Universe and local support for the declaration syntax consumed by type materialization, delta unfolding and installed iota rules. Rule support belongs to the actual checked RHS that is installed. -/
structure DeclarationUniverseSupport (W : World) : Prop where
  types : ∀ handle declaration, W.decl handle = some declaration →
    UniverseTemplateSupport W declaration.params declaration.ty
  definitions : ∀ handle declaration value hints, W.decl handle = some declaration →
    declaration.kind = .Definition value hints → declaration.Safe →
    UniverseTemplateSupport W declaration.params value
  rules : ∀ handle declaration np ni nm minors rules k parent rule,
    W.decl handle = some declaration →
    declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
    UniverseTemplateSupport W declaration.params rule.rhs

/-- A recorded full source check supplies universe support; absence of term-level locals comes from the stored syntax reading. -/
theorem FullCheckTemplate.universeSupport {W parameters term}
    (checked : FullCheckTemplate W parameters term) (localFree : TermScoped W 0 term) :
    UniverseTemplateSupport W parameters term :=
  ⟨localFree, checked.universe_leaves⟩

/-- The retained current-world definition check supplies support without typing its reduced result. -/
theorem DefinitionBodiesChecked.universeSupport {W handle declaration value hints}
    (checked : DefinitionBodiesChecked W) (present : W.decl handle = some declaration)
    (kind : declaration.kind = .Definition value hints) (safe : declaration.Safe)
    (localFree : TermScoped W 0 value) : UniverseTemplateSupport W declaration.params value :=
  (checked.template present kind safe).universeSupport localFree

/-- An installed rule's actual RHS check supplies support without any instance-typing or reduction theorem. -/
theorem RecursorRulesTyped.universeSupport {W handle declaration np ni nm minors rules k parent rule}
    (checked : RecursorRulesTyped W) (present : W.decl handle = some declaration)
    (kind : declaration.kind = .Recursor np ni nm minors rules k parent) (member : rule ∈ rules.val)
    (localFree : TermScoped W 0 rule.rhs) : UniverseTemplateSupport W declaration.params rule.rhs :=
  (checked.template present kind member).universeSupport localFree

/-- A supported template instantiated at constant universes has constant leaves under its captured root substitution. The raw stored leaves need not themselves be constant. -/
theorem UniverseTemplateSupport.constant_under_root {W parameters term}
    (supported : UniverseTemplateSupport W parameters term) (levels : List Lvl)
    (arity : parameters.length = levels.length) (arguments : ∀ level ∈ levels, level.Constant)
    {level} (leaf : UniverseLeaf W term level) :
    (level.under (CEnv.root parameters levels)).Constant := by
  intro left right
  apply supported.2 level leaf
  intro parameter member
  obtain ⟨selected, included, equality⟩ := substOf_parameter_level parameters levels arity parameter member
  exact (equality left).trans ((arguments selected included left right).trans (equality right).symm)

/-- Constant declaration arguments establish closure support under the actual root substitution. -/
theorem UniverseTemplateSupport.under_root {W parameters term}
    (supported : UniverseTemplateSupport W parameters term) (levels : List Lvl)
    (arity : parameters.length = levels.length) (arguments : ∀ level ∈ levels, level.Constant) :
    UniverseUnder W (CEnv.root parameters levels) term :=
  fun _ leaf => supported.constant_under_root levels arity arguments leaf

end Kernel.Proof.Nbe
