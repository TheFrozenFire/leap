import Proof.Nbe.CoreSpec
import Proof.Inductive.DeclarationCheckingSequence

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- Generated declaration jobs preserve their full invariant and return exact type/body certificates under the evaluator's remaining named obligations. -/
theorem declarationCheckingSequence {names before after jobs}
    (obligations : CoreObligations names)
    (run : Inductive.DeclarationCheckingSequence before jobs after)
    (state : Inductive.ConstructorState names before)
    (bounds : Inductive.CheckerPhaseBounds state.ghost before.en.s)
    (known : nbe.Known.new before.en.env = .ok state.world.known)
    (readings : ∀ job ∈ jobs, job.Reads before.en.t before.en.env) :
    ∃ target : Inductive.ConstructorState names after, Inductive.CheckingJobExtension state target ∧
      Inductive.CheckerPhaseBounds target.ghost after.en.s ∧
      List.Forall (fun job => job.Checked target.world) jobs :=
  run.refines (fun world => coreSpec world names obligations) state bounds known readings

/-- Successful generated declaration jobs complete an installed arena history under the evaluator's named obligations and the installer's initialization and package-certificate handoffs. -/
theorem declarationsCheckedHistory {names sourceNames before installed after batches jobs history source}
    (obligations : CoreObligations names)
    (installations : Inductive.ArenaInstallations before batches installed.en)
    (checks : Inductive.DeclarationCheckingSequence installed jobs after)
    (state : Inductive.ConstructorState names installed)
    (bounds : Inductive.CheckerPhaseBounds state.ghost installed.en.s)
    (known : nbe.Known.new installed.en.env = .ok state.world.known)
    (readings : ∀ job ∈ jobs, job.Reads installed.en.t installed.en.env)
    (initialMatching : WorldMatches source sourceNames before)
    (initialHistory : Inductive.ArenaHistorySnapshot history before.t before.env)
    (worldExtension : WorldExtends source state.world)
    (ordinaryJobs : ∀ raw ∈ batches.declarations, Inductive.OrdinaryDeclaration raw →
      ∃ job ∈ jobs, job.declaration = raw ∧
        ∀ value hints, raw.kind = .Definition value hints → job.value = some value)
    (checkedPackages : ∀ target : Inductive.ConstructorState names after,
      Inductive.CheckingJobExtension state target → ∀ raw ∈ batches.declarations,
      ¬ Inductive.OrdinaryDeclaration raw → Inductive.InstalledDeclarationCertificates target.world raw) :
    ∃ target : Inductive.ConstructorState names after, Inductive.CheckingJobExtension state target ∧
      Inductive.CheckerPhaseBounds target.ghost after.en.s ∧
      List.Forall (fun job => job.Checked target.world) jobs ∧
      Inductive.ArenaHistorySnapshot (history ++ batches) after.en.t after.en.env ∧
      WorldMatches target.world names after.en := by
  apply installations.checkedAfterJobs (fun world => coreSpec world names obligations) checks state bounds known
    readings initialMatching initialHistory worldExtension
  intro target extension checked raw member
  by_cases ordinary : Inductive.OrdinaryDeclaration raw
  · obtain ⟨job, queued, equal, body⟩ := ordinaryJobs raw member ordinary
    have certificate := (List.forall_iff_forall_mem.mp checked) job queued
    have installedRaw : Spec.lookupDecl after.en.env job.declaration.name = .ok (some job.declaration) := by
      rw [equal, extension.environment]
      exact installations.effect.present raw member
    simpa only [equal] using
      Inductive.DeclarationCheckingJob.installedCertificates certificate target.invariant.world installedRaw
        (equal.symm ▸ ordinary) (by intro value hints kind; exact body value hints (equal ▸ kind))
  · exact checkedPackages target extension raw member ordinary

end Kernel.Proof.Nbe
