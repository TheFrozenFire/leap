import Proof.Inductive.DeclarationCheckingSequence

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- A stored declaration supplies its checking parameters and type; the optional body handed to the checker retains its own source reading. -/
theorem DeclarationCheckingJob.reads_of_declaration {terms environment declaration} {job : DeclarationCheckingJob}
    (reading : DeclReads terms environment job.declaration declaration)
    (bodies : ∀ body, job.value = some body → ∃ expression, ExprReads terms environment noLocals body expression) :
    job.Reads terms environment := by
  cases reading with
  | decl signature kind => exact ⟨_, signature.params, ⟨_, signature.type⟩, bodies⟩

/-- Complete installed history supplies the signature readings for every declaration handed to a checking job. The optional body's handle is an input-path association. -/
theorem ArenaHistorySnapshot.jobReadings {history terms environment} {jobs : List DeclarationCheckingJob}
    (snapshot : ArenaHistorySnapshot history terms environment)
    (installed : ∀ job ∈ jobs, job.declaration ∈ history.declarations)
    (bodies : ∀ job ∈ jobs, ∀ body, job.value = some body →
      ∃ expression, ExprReads terms environment noLocals body expression) :
    ∀ job ∈ jobs, job.Reads terms environment := by
  intro job member
  obtain ⟨record, _, reading⟩ := forall₂_mem_left snapshot.readings (installed job member)
  exact job.reads_of_declaration reading.1 (bodies job member)

/-- An installed definition supplies the reading of its stored body when that exact handle is handed to the checker. -/
theorem DeclarationCheckingJob.definition_body_reads {terms environment declaration body hints} {job : DeclarationCheckingJob}
    (reading : DeclReads terms environment job.declaration declaration)
    (kind : job.declaration.kind = .Definition body hints) :
    ∃ expression, ExprReads terms environment noLocals body expression := by
  cases reading with
  | decl signature storedKind =>
    rw [kind] at storedKind
    cases storedKind with
    | definition bodyRead => exact ⟨_, bodyRead⟩

end Kernel.Proof.Inductive
