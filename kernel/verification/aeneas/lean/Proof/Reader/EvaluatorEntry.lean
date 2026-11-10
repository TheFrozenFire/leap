import Proof.Reader.Initialization
import Proof.Nbe.TermMetadataBE

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader

open Spec Nbe

noncomputable section

/-- The source-level interpretation is forced by the world's sound and complete arena readings. -/
theorem worldLevelConstruction {W names engine}
    (world : StructuralWorldMatches W names engine) :
    NeedsBE.WorldLevelConstruction W engine := by
  funext id
  unfold NeedsBE.sourceLevels
  split
  · next existsReading =>
    obtain ⟨node, occupied, _⟩ := Levels.levelReads_node existsReading.choose_spec
    obtain ⟨value, reading, level⟩ := world.levelsComplete id node occupied
    rw [reading.functional existsReading.choose_spec] at level
    exact level
  · next absent =>
    cases level : W.level id with
    | none => rfl
    | some value =>
      obtain ⟨source, reading, _⟩ := world.levels id value level
      exact (absent ⟨source, world.nameKeys ▸ reading⟩).elim

/-- Every parsed expression-table handle is closed in the evaluator world at checker entry. -/
theorem readerTermsScoped {W G Δ names engine input tables parsed}
    (invariant : Inv W G Δ names engine)
    (terms : engine.t = input.t) (environment : engine.env = input.env)
    (readings : RecordTablesRead input tables)
    (parsedHandles : ∀ handle ∈ parsed, ∃ index, IndexResolves input.exprs index handle) :
    NeedsBE.ReaderTermsScoped W parsed := by
  intro handle member
  obtain ⟨index, resolved⟩ := parsedHandles handle member
  obtain ⟨source, value, _, reading, _⟩ := readings.exprCoverage index handle resolved
  rw [← terms, ← environment] at reading
  exact invariant.noFree_of_noLocals reading

/-- The evaluator's entry invariant contains the stored-local and memo prefix certificates. -/
theorem entryPrefixSpec {W G Δ names engine} (invariant : Inv W G Δ names engine) :
    NeedsBE.EntryPrefixSpec W names engine := invariant.prefixes

end

end Kernel.Proof.Reader
