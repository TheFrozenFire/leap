import Proof.Nbe.DeclarationComposition
import Proof.Inductive.InstallerDeclarationCertificates
import Proof.Inductive.DeclarationInitialization
import Proof.Inductive.DeclarationJobReadings

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe
open Inductive

/-- Public inductive installation followed by generated declaration jobs yields a complete checked arena history. Checker creation supplies the invariant, issuance bounds and known lookup; the installer supplies every installed package certificate. Declaration records, optional bodies and arena representation are input-path facts. -/
theorem installedDeclarationsCheckedHistory
    {before installed : parse.Input} {value source target sourceNames names}
    {sourceStore sourceParams sourceChecker store params first after parameters batches jobs}
    (sourceCreated : check.Checker.new before.t before.env sourceStore sourceParams = ok sourceChecker)
    (empty : env.Environment.new = ok before.env)
    (sourceRepresentation : StructuralWorldMatches source sourceNames sourceChecker.en)
    (sourceStored : source.SyntaxStored)
    (accepted : inductive.add before value = ok (.Ok (), installed))
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new installed.t installed.env store params = ok first)
    (representation : StructuralWorldMatches target names first.en)
    (stored : target.SyntaxStored)
    (ambient : AmbientLocals [])
    (arena : Terms.StoreInvariant installed.t installed.env ambient.assignment)
    (bound : (arenaData installed.t.scope.nodes).length ≤ U32.max)
    (universes : List.Forall₂ (CNameReads installed.env) params.val parameters)
    (installations : ArenaInstallations sourceChecker.en batches first.en)
    (worldGrowth : WorldExtends source target)
    (typeSources : ∀ trace : InstallerTrace before installed, Inductive.Needs.InstallerTypeSources trace target)
    (constructorSources : ∀ trace : InstallerTrace before installed,
      Inductive.Needs.InstallerConstructorSources trace target)
    (fieldLevels : ∀ trace : InstallerTrace before installed, Inductive.Needs.InstallerFieldLevels trace target)
    (ruleSources : ∀ trace : InstallerTrace before installed, Inductive.Needs.InstallerRuleSources trace target)
    (stringExposure : Inductive.Needs.CoreStringExposure names)
    (cacheOrientation : Inductive.Needs.CoreCacheOrientation names)
    (projectionHead : Inductive.Needs.CoreProjectionHead names)
    (checks : DeclarationCheckingSequence first jobs after)
    (jobsInstalled : ∀ job ∈ jobs, job.declaration ∈ batches.declarations)
    (bodies : ∀ job ∈ jobs, ∀ body, job.value = some body →
      ∃ expression, ExprReads installed.t installed.env noLocals body expression) :
    ∃ state : ConstructorState names first, state.world = target ∧
      ∃ final : ConstructorState names after, CheckingJobExtension state final ∧
        CheckerPhaseBounds final.ghost after.en.s ∧
        List.Forall (fun job => job.Checked final.world) jobs ∧
        ArenaHistorySnapshot batches after.en.t after.en.env ∧
        WorldMatches final.world names after.en := by
  have sourceShape := checker_new_shape sourceCreated
  have finalShape := checker_new_shape created
  have initialEmpty : env.Environment.new = ok sourceChecker.en.env := by
    rw [sourceShape.2.1]
    exact empty
  have initialMatching := worldMatches_environment_new initialEmpty sourceRepresentation sourceStored
  have initialHistory := ArenaHistorySnapshot.environment_new sourceChecker.en.t initialEmpty
  have entryConstructorClosure : Inductive.Needs.InstallerEntryConstructorClosure before.env := by
    intro handle raw np ni ctors recursive all found
    rw [environment_new_declarations empty] at found
    cases Result.ok_injective found
  obtain ⟨state, worldEq, bounds, known⟩ := declarationCheckingInitialState default created representation
    stored ambient arena bound universes
  have syntaxGrowth : ReadingExtends source.terms target.terms source.environment target.environment := by
    rw [← sourceRepresentation.storage, ← representation.storage,
      ← sourceRepresentation.environment, ← representation.environment]
    exact installations.growth
  have finalInvariant : Inv target state.ghost state.frame names first.en := by
    simpa only [worldEq] using state.invariant
  have installer := add_worldMatches_and_core accepted initialMatching
    entryConstructorClosure sourceCreated finalInvariant ⟨finalShape.1, finalShape.2.1⟩
    syntaxGrowth worldGrowth typeSources constructorSources fieldLevels ruleSources
    stringExposure cacheOrientation projectionHead
  have historyReads : ArenaHistorySnapshot batches first.en.t first.en.env := by
    simpa only [List.nil_append] using installations.historySnapshot initialHistory
  have readings : ∀ job ∈ jobs, job.Reads first.en.t first.en.env :=
    historyReads.jobReadings jobsInstalled (by
      intro job member body present
      simpa only [finalShape.1, finalShape.2.1] using bodies job member body present)
  have installer' : InstallerConclusion state.world names first.en := by
    simpa only [worldEq] using installer
  obtain ⟨final, extension, finalBounds, checked, finalHistory, matching⟩ :=
    installations.checkedAfterJobs (fun world => coreSpec world names installer.core) checks state bounds
      known readings initialMatching initialHistory (by simpa only [worldEq] using worldGrowth)
      (fun final extension _ raw _ => installer'.checkedPackages final extension raw)
  exact ⟨state, worldEq, final, extension, finalBounds, checked,
    by simpa only [List.nil_append] using finalHistory, matching⟩

end Kernel.Proof.Nbe
