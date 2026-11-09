import Proof.Nbe.CheckedDeclarations

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Source-body agreement preserves closure through universe instantiation and normalization, even when source and target declarations differ. -/
theorem SourceBody.closed {target parameters term source sourceParameters representative}
    (body : SourceBody target parameters term source sourceParameters representative)
    (targetNodes : target.SyntaxStored) (sourceNodes : source.SyntaxStored)
    (closed : TermClosed source representative) : TermClosed target term := by
  obtain ⟨_, expression, targetRead, ⟨actual, sourceRead, agreement⟩, _⟩ := body
  have sourceBound := (sourceRead.closed_iff sourceNodes).mp closed
  have sameBound := agreement.bvarBound
  rw [instantiateLevelParams_bvarBound] at sameBound
  exact (targetRead.closed_iff targetNodes).mpr (sameBound.symm.trans sourceBound)

/-- A checked body's retained full source check and syntax reading exclude every loose term index in its installed body. -/
theorem CheckedBody.closed {target parameters term}
    (certificate : CheckedBody target parameters term) (nodes : target.SyntaxStored) :
    TermClosed target term :=
  certificate.reading.closed nodes certificate.sourceNodes certificate.checked.closed

/-- A checked rule's actual representative certifies closure of the final right-hand side. -/
theorem CheckedRule.closed {target handle declaration rule}
    (certificate : CheckedRule target handle declaration rule) (nodes : target.SyntaxStored) :
    TermClosed target rule.rhs := certificate.body.closed nodes

/-- Declaration-type checks, definition-value checks and rule checks establish the index-free syntax required by capture completeness. -/
theorem CheckedDeclarations.worldComplete {W} (checked : CheckedDeclarations W)
    (nodes : W.SyntaxStored) : WorldComplete W where
  value handle declaration value hints found kind := by
    obtain ⟨certificate⟩ := checked.definitions handle declaration value hints found kind
    exact certificate.toCheckedBody.closed nodes
  ty handle declaration found := by
    obtain ⟨certificate⟩ := checked.types handle declaration found
    exact certificate.closed nodes
  rhs handle declaration np ni nm minors rules k parent rule found kind member := by
    obtain ⟨certificate⟩ := checked.rules handle declaration np ni nm minors rules k parent rule found kind member
    exact certificate.closed nodes

/-- Every final matching world satisfies SEM3's declaration-syntax premise for completeness preservation. -/
theorem WorldMatches.worldComplete {W names engine} (matching : WorldMatches W names engine) :
    WorldComplete W := matching.checkedDeclarations.worldComplete matching.syntaxStored

end Kernel.Proof.Nbe
