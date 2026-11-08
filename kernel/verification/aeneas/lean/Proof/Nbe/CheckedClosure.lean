import Proof.Nbe.CheckedDeclarations
import Proof.Nbe.ProvenanceClosure

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A lambda's stored full-check template supplies SEM3's closure certificate in its source frame, for every actual evaluation and designation map. The certificate bound is the size of the stored check. -/
theorem FullCheckTemplate.closureCert {W parameters term domain body}
    (template : FullCheckTemplate W parameters term) (node : W.node term = some (.Lam domain body)) :
    ∃ frame bound, frame.params = parameters ∧
      ∀ arg result evaluationSize,
        DerivesS W frame (.eval (.mk id []) term result) evaluationSize →
        ClosureCert W frame arg result bound := by
  obtain ⟨frame, type, params, checked⟩ := template
  obtain ⟨bound, sized⟩ := checked.sized
  exact ⟨frame, bound, params, fun _ _ _ evaluated => closureCert_of_lamFull (fun i c h => by simp [CEnv.cell, CEnv.cells] at h) sized evaluated node⟩

/-- A checked body's closure certificate is interpreted in its retained source world and source frame. -/
theorem CheckedBody.closureCert {W parameters term}
    (certificate : CheckedBody W parameters term) {domain body}
    (node : certificate.source.node certificate.representative = some (.Lam domain body)) :
    ∃ frame bound, frame.params = certificate.sourceParameters ∧
      ∀ arg result evaluationSize,
        DerivesS certificate.source frame (.eval (.mk id []) certificate.representative result) evaluationSize →
        ClosureCert certificate.source frame arg result bound :=
  certificate.checked.closureCert node

/-- Safe definitions expose their source-world full check and, for a lambda representative, its source closure certificate. The representative's universe instance is retained explicitly in the body certificate. -/
theorem CheckedDeclarations.definition_closureCert {W}
    (checked : CheckedDeclarations W) {handle declaration value hints}
    (found : W.decl handle = some declaration) (safe : declaration.Safe)
    (kind : declaration.kind = .Definition value hints) :
    ∃ certificate : CheckedBody W declaration.params value, ∀ domain body,
      certificate.source.node certificate.representative = some (.Lam domain body) →
      ∃ frame bound, frame.params = certificate.sourceParameters ∧
        ∀ arg result evaluationSize,
          DerivesS certificate.source frame (.eval (.mk id []) certificate.representative result) evaluationSize →
          ClosureCert certificate.source frame arg result bound := by
  obtain ⟨certificate⟩ := checked.definitions handle declaration value hints found safe kind
  exact ⟨certificate, fun _ _ node => certificate.closureCert node⟩

/-- Installed rules expose their retained source world, generated rule and bounded comparison; their checked representative supplies its closure certificate in that source world. -/
theorem CheckedDeclarations.rule_closureCert {W}
    (checked : CheckedDeclarations W) {handle declaration np ni nm minors rules k parent rule}
    (found : W.decl handle = some declaration)
    (kind : declaration.kind = .Recursor np ni nm minors rules k parent) (member : rule ∈ rules.val) :
    ∃ certificate : CheckedRule W handle declaration rule, ∀ domain body,
      certificate.source.node certificate.representative = some (.Lam domain body) →
      ∃ frame bound, frame.params = certificate.sourceDeclaration.params ∧
        ∀ arg result evaluationSize,
          DerivesS certificate.source frame (.eval (.mk id []) certificate.representative result) evaluationSize →
          ClosureCert certificate.source frame arg result bound := by
  obtain ⟨certificate⟩ := checked.rules handle declaration np ni nm minors rules k parent rule found kind member
  exact ⟨certificate, fun _ _ node => certificate.body.closureCert node⟩

/-- A recorded positive rule comparison supplies SEM3's join edge at its recorded combined size. The source and supplied codes need the certification predicate required by the semantic join interpreter. -/
theorem rule_comparison_join {W frame arg cert generated supplied generatedCode suppliedCode generatedSize suppliedSize comparisonSize}
    (_generated : DerivesS W frame (.eval (.mk id []) generated generatedCode) generatedSize)
    (_supplied : DerivesS W frame (.eval (.mk id []) supplied suppliedCode) suppliedSize)
    (comparison : DerivesS W frame (.conv suppliedCode generatedCode) comparisonSize)
    (generatedCertified : cert generatedCode) (suppliedCertified : cert suppliedCode) :
    PiJoinB W frame arg cert generatedCode suppliedCode
      (generatedSize + suppliedSize + comparisonSize) :=
  .symm (.conv suppliedCertified generatedCertified comparison (by omega))

end Kernel.Proof.Nbe
