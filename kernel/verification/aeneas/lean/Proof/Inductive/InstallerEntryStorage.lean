import Proof.Inductive.CheckerDefaultInitialization
import Proof.Inductive.ExportLevelInvariant
import Proof.Native.TermsFrame
import Proof.Nbe.CheckedDeclarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Metadata-erased storage retains every expression node and universe level. -/
def withoutMetadata (terms : term.Terms) : term.Terms :=
  {terms with scope := {terms.scope with «meta» :=
    { base := alloc.sync.Arc.new {values := alloc.vec.Vec.new _, flat := none, len := 0#usize},
      tail := alloc.vec.Vec.new _, «private» := false }}}

/-- The logical world with the same syntax and declarations in metadata-erased storage. -/
def worldWithoutMetadata (W : World) : World :=
  {W with terms := withoutMetadata W.terms}

/-- Erasing metadata does not affect expression or universe readings. -/
theorem withoutMetadata_reading (terms : term.Terms) (environment : env.Environment) :
    ReadingExtends terms (withoutMetadata terms) environment environment :=
  ⟨.refl _, .refl _, .refl _⟩

/-- Metadata is independent of the logical world's reduction and typing relations. -/
theorem worldWithoutMetadata_extends (W : World) : WorldExtends W (worldWithoutMetadata W) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl, fun _ h => h⟩

/-- Installed declaration matching imposes no invariant on the metadata arena. -/
theorem worldMatches_withoutMetadata {W names engine}
    (matching : WorldMatches W names engine) :
    WorldMatches (worldWithoutMetadata W) names {engine with t := withoutMetadata engine.t} := by
  have growth := withoutMetadata_reading W.terms W.environment
  have storage : withoutMetadata engine.t = (worldWithoutMetadata W).terms := by
    rw [matching.storage]; rfl
  have structural : StructuralWorldMatches (worldWithoutMetadata W) names
      {engine with t := withoutMetadata engine.t} := by
    refine ⟨matching.nameKeys, ?_, matching.levels, matching.decls, ?_, matching.known,
      matching.natOp, ?_, matching.levelsComplete, matching.natConstructors,
      storage, matching.environment, matching.constructorFields,
      matching.declarationUniverses.congr rfl rfl rfl⟩
    · intro view handle node created read
      cases Result.ok_injective created
      apply matching.terms _ handle node rfl
      simpa only [nbe.View.node, term.Terms.Insts.CoreOpsDerefDerefStorage.deref,
        withoutMetadata, bind_ok] using read
    · obtain ⟨image, invariant⟩ := matching.installer
      exact ⟨image, installer_terms_mono invariant (withoutMetadata_reading _ _)
        invariant.lookup.nodeStorage invariant.lookup.levelStorage⟩
    · intro handle authorized
      exact matching.authorized handle (Native.nativeTermsFrame engine.t (withoutMetadata engine.t) engine.env handle
        ⟨matching.installer.choose, matching.installer.choose_spec.reading⟩
        matching.installer.choose_spec.lookup.nodeStorage matching.installer.choose_spec.lookup.nodeStorage
        matching.installer.choose_spec.lookup.levelStorage matching.installer.choose_spec.lookup.levelStorage
        (List.prefix_refl _) (List.prefix_refl _) authorized)
  refine ⟨structural, matching.checkedDeclarations.replay growth rfl
    (worldWithoutMetadata_extends W), ?_, matching.constructorFieldLevels.replay growth rfl⟩
  exact matching.syntaxStored

/-- A nonempty node arena without metadata cannot initialize the evaluator invariant. -/
theorem withoutMetadata_not_termViewWF {W : World} {engine : nbe.Engine}
    (occupied : arenaData engine.t.scope.nodes ≠ []) :
    ¬ TermViewWF W {engine with t := withoutMetadata engine.t} := by
  rintro ⟨assignment, wellformed, _⟩
  have lengths := wellformed.lengths
  simp only [withoutMetadata, arenaData, baseData, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.vec.Vec.new, List.nil_append] at lengths
  exact occupied (List.length_eq_zero_iff.mp lengths)

/-- Matching installed declarations alone does not supply the term-store premise of
`checker_new_default_inv`, even when all declaration certificates are retained. -/
theorem matching_without_initialization {W names engine}
    (matching : WorldMatches W names engine)
    (occupied : arenaData engine.t.scope.nodes ≠ []) :
    WorldMatches (worldWithoutMetadata W) names {engine with t := withoutMetadata engine.t} ∧
      ∀ G frame, ¬ Inv (worldWithoutMetadata W) G frame names
        {engine with t := withoutMetadata engine.t} := by
  refine ⟨worldMatches_withoutMetadata matching, ?_⟩
  intro G frame invariant
  exact withoutMetadata_not_termViewWF occupied invariant.termStore

/-- Any initialized checker requires whole-arena syntax and metadata correctness
and the source node bound, independently of installed declaration matching. -/
theorem checker_new_storage_required {terms environment store params checker W G frame names}
    (created : check.Checker.new terms environment store params = ok checker)
    (invariant : Inv W G frame names checker.en) :
    ∃ assignment, Terms.TermsWF terms environment assignment ∧
      (arenaData terms.scope.nodes).length ≤ U32.max := by
  obtain ⟨assignment, wellformed, _, _, _, bound⟩ := invariant.termStore
  obtain ⟨termsEq, environmentEq, _⟩ := checker_new_shape created
  exact ⟨assignment, by simpa only [termsEq, environmentEq] using wellformed,
    by simpa only [termsEq] using bound⟩

/-- A successful checker creation cannot repair a missing input metadata arena. -/
theorem checker_new_withoutMetadata_no_inv
    {terms environment store params checker W G frame names}
    (occupied : arenaData terms.scope.nodes ≠ [])
    (created : check.Checker.new (withoutMetadata terms) environment store params = ok checker) :
    ¬ Inv W G frame names checker.en := by
  intro invariant
  obtain ⟨assignment, wellformed, _⟩ := checker_new_storage_required created invariant
  have lengths := wellformed.lengths
  simp only [withoutMetadata, arenaData, baseData, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.vec.Vec.new, List.nil_append] at lengths
  exact occupied (List.length_eq_zero_iff.mp lengths)

end Kernel.Proof.Inductive
